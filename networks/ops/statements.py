"""Publish selected printed theorem types from a verified Networks inventory."""
from pathlib import Path
import json
from hashlib import sha256
import re
base=Path(__file__).resolve().parents[1]
snap=base/'receipts/wave2/snapshot'
status=json.loads((snap/'status.json').read_text())
summary=json.loads((snap/'summary.json').read_text())
rebuild=json.loads((snap/'rebuild.json').read_text())
raw=(snap/'inventory.txt').read_bytes()
assert rebuild['inventory_sha256']==sha256(raw).hexdigest()
assert status['remote_replay']=='passed' and status['matched_source_tree_at_publication'] and not status['subset']
assert status['export_sha256']==summary['sha256']==rebuild['export_sha256']
expected={'propext','Quot.sound','Classical.choice'}
assert set(summary['axioms'])==expected
records={}
for line in raw.decode().splitlines():
    if not line.startswith('NETWORKS '): continue
    rec=json.loads(line[len('NETWORKS '):])
    if 'kind' not in rec: continue
    assert set(rec['axioms'])<=expected
    if rec['partial'] or rec['unsafe']: continue
    records[tuple(rec['parts'])]=rec
assert len(records)==summary['roots']
assert sum(r['kind']=='thm' for r in records.values())==sum(r['theorems'] for r in status['modules'].values())
groups={
    'Operational transfer for the signed network': ['Combined.transfer','Combined.fixed_pair','Graph.fixed_pair'],
    'Computability results independent of the network construction': ['quarterSum_degree','leftCE_degree_iff'],
    'Positive gains and the capacity range under explicit inputs': ['Exact.exact_transfer','Range.nominal_range','Paper.halting_instance','Paper.capacity_range_iff','Paper.degree_classification','Paper.range_and_degrees'],
    'Direct networks and conditional approximation reductions': ['GapCore.yes_capacity_eq','GapCore.no_capacity_le','GapCore.no_direct_linear_eligible_tables','GapDecision.no_gain_scale_approximation','GapDecision.no_saturation_decider'],
    'Matrix bounds used for the upper estimate': ['CutUpper.cut_bits_le_independent_add','CutUpper.noise_doubling_penalty'],
    'Earlier vector channel reductions': ['Vector.support_information','Vector.oneBit_iff']
}
parts=['# Selected theorem statements', 'These are the types printed by Lean in the [declaration inventory](receipts/wave2/snapshot/inventory.txt). Each entry links to the source. The listed axioms include transitive dependencies. The hypotheses displayed in the types are additional mathematical inputs. See [the scope of the proofs](PAPER.md) for what remains to be constructed.', 'Export SHA256 `'+summary['sha256']+'`']
for group,names in groups.items():
    parts.append('## '+group)
    for name in names:
        r=records[tuple(('Networks.'+name).split('.'))]
        assert r['kind']=='thm' and r['statement'].strip()
        module='lean/'+r['module'].replace('.','/')+'.lean'
        file=base/module
        lines=file.read_text().splitlines()
        hits=[i+1 for i,l in enumerate(lines) if re.search(r'\btheorem\s+'+re.escape(name.split('.')[-1])+r'\b',l)]
        assert len(hits)==1,(name,hits)
        href=module+'#L'+str(hits[0])
        parts.extend(['### ['+r['name']+']('+href+')','Axioms used  '+', '.join('`'+ax+'`' for ax in sorted(r['axioms'])), '```text\n'+r['statement']+'\n```'])
(base/'STATEMENTS.md').write_text('\n\n'.join(parts)+'\n')
print(f"{sum(map(len,groups.values()))} declarations indexed. {len(records)} logical roots checked.")
