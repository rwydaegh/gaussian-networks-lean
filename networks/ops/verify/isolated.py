"""Run a local pinned checker on an untrusted export with Landlock and seccomp.

This optional transport check is Linux x86-64 specific. The clean source build
and replay of a locally generated export do not require this helper.
"""
import ctypes as C
import errno
import os
from pathlib import Path
import platform
import resource
import shutil
import sys


def checked(result):
    if result < 0:
        raise OSError(C.get_errno(), "sandbox setup")
    return result


def main():
    if platform.system() != "Linux" or platform.machine() != "x86_64":
        raise RuntimeError("The restricted checker requires Linux x86-64")
    cmd, mode, proof = sys.argv[1:]
    if (cmd, mode) not in {("lean4lean", "--import"), ("leanchecker-paranoid", "--from-export")}:
        raise ValueError("Invalid checker")
    binary = Path(shutil.which(cmd)).resolve(strict=True)
    proof = Path(proof).resolve(strict=True)
    libc = C.CDLL(None, use_errno=True)
    sec = C.CDLL("libseccomp.so.2")
    sec.seccomp_init.restype = C.c_void_p
    sec.seccomp_rule_add.argtypes = [C.c_void_p, C.c_uint32, C.c_int, C.c_uint]
    sec.seccomp_load.argtypes = [C.c_void_p]
    checked(libc.prctl(38, 1, 0, 0, 0))  # PR_SET_NO_NEW_PRIVS
    abi = checked(libc.syscall(444, 0, 0, 1))  # landlock_create_ruleset ABI
    if abi < 3:
        raise RuntimeError("Need Landlock ABI >= 3")
    rules = C.c_uint64((1 << 15) - 1)  # all filesystem rights up to TRUNCATE
    fd = checked(libc.syscall(444, C.byref(rules), C.sizeof(rules), 0))

    class PathRule(C.Structure):
        _pack_ = 1
        _fields_ = [("access", C.c_uint64), ("parent", C.c_int)]

    def allow(path, access):
        p = os.open(path, os.O_PATH | os.O_CLOEXEC)
        try:
            checked(libc.syscall(445, fd, 1, C.byref(PathRule(access, p)), 0))
        finally:
            os.close(p)
    # Execute just this checker and its ELF loader. No writable directories.
    allow(binary, 5)
    allow(proof, 4)
    allow("/lib/x86_64-linux-gnu", 4)
    allow("/lib64/ld-linux-x86-64.so.2", 5)
    allow("/etc/ld.so.cache", 4)
    allow("/dev/urandom", 4)
    checked(libc.syscall(446, fd, 0))
    os.close(fd)
    ctx = sec.seccomp_init(0x7fff0000)  # SCMP_ACT_ALLOW
    if not ctx:
        raise RuntimeError("Cannot create seccomp filter")
    for syscall in ("socket", "socketpair", "ptrace", "process_vm_readv", "process_vm_writev",
                    "pidfd_getfd", "io_uring_setup", "kill", "tkill", "mount", "unshare",
                    "keyctl", "add_key", "request_key", "bpf", "perf_event_open"):
        nr = checked(sec.seccomp_syscall_resolve_name(syscall.encode()))
        checked(sec.seccomp_rule_add(ctx, 0x50000 | errno.EPERM, nr, 0))
    checked(sec.seccomp_load(ctx))
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
    resource.setrlimit(resource.RLIMIT_FSIZE, (64*2**20, 64*2**20))
    resource.setrlimit(resource.RLIMIT_CPU, (7200, 7200))
    os.execve(binary, [str(binary), mode, str(proof)], {"LEAN_NUM_THREADS": "1", "LC_ALL": "C"})


if __name__ == "__main__":
    main()
