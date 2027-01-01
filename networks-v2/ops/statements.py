"""Publish selected printed theorem types from a verified Networks inventory."""
from pathlib import Path
import json
from hashlib import sha256
import re
base=Path(__file__).resolve().parents[1]
snap=base/'receipts/v2/snapshot'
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
groups={'Theorem 1 and the scalar corollary': ['Manuscript.main', 'Manuscript.capacity_range',
                                        'Manuscript.fixed_graph',
                                        'Manuscript.relay_values',
                                        'Manuscript.relay_degrees',
                                        'Manuscript.halting_capacity',
                                        'Manuscript.scalar_range',
                                        'Manuscript.scalar_values',
                                        'Manuscript.scalar_degrees'],
 'Theorem 2': ['Manuscript.approximation',
               'Manuscript.optimal_error',
               'Manuscript.cut_set_obstructions',
               'Manuscript.upper'],
 'Approximation and cut-set results': ['CutEffective.estimateFor_correct',
                                       'FullRelayChannel.gaussian_noisy_achievable',
                                       'GapSelected.formula_lower',
                                       'GapSelected.approximation_both_powers_of_heat',
                                       'Manuscript.approximation_of_heat'],
 'Operator tests and the matrix construction': ['Seed.finite_lists',
                                                'MatrixCompile.printable',
                                                'MatrixSample.clocks',
                                                'MatrixSample.rank_body',
                                                'MatrixSample.grid_of_printable',
                                                'MatrixSample.grid',
                                                'Manuscript.matrix_instance'],
 'Power constraints and effective lower bounds': ['FullRelayChannel.averageAchievable_iff',
                                                  'Enum.uniform_enumeration',
                                                  'Enum.network_enumeration',
                                                  'Enum.network_lower_cut',
                                                  'ICSum.uniform_enumeration',
                                                  'ICSum.enumeration',
                                                   'ScalarIC.region_eq_averageRegion',
                                                   'ScalarIC.mem_region_iff_sequential',
                                                   'ScalarIC.mem_averageRegion_iff_sequential',
                                                  'Manuscript.FixedTopology.printers',
                                                  'ICSum.fixed_users_limits'],
 'No uniform inverse': ['ICSum.no_inverse', 'NoUniform.no_bound',
                        'NoUniform.no_uniform_network',
                        'NoUniform.no_uniform_average_network',
                        'NoUniform.no_uniform_network_nats',
                        'NoUniform.no_uniform_average_network_nats'],
 'Positive gains and the optional branch': ['Exact.exact_proposition',
                                            'Exact.exact_joint',
                                            'Exact.unchanged_off_branch',
                                            'Exact.relay_inputs',
                                            'Range.priced_range'],
 'Finite games and graph reduction': ['Game.effective',
                                      'Packing.effective_graph',
                                      'Dove.affine',
                                      'MatrixBody.System.packedBody_of_realizes',
                                      'Price.priced_grid'],
 'Gaussian bounds': ['Heat.comparison', 'Heat.comparison_with_reserve',
                     'Heat.comparison_of_local',
                     'FullRelayChannel.capacities_bits_le_size_gain',
                     'FullRelayChannel.capacities_bits_le_cutSet',
                     'FullRelayChannel.capacities_bits_le_independent'],
 'Computability': ['quarterSum_degree', 'leftCE_degree_iff', 'NoUniform.prints_iff'],
 'Earlier signed transfer': ['Combined.transfer']}
parts=['# Selected theorem statements', 'These are the types printed by Lean in the [declaration inventory](receipts/v2/snapshot/inventory.txt). Each entry links to the source. The listed axioms include transitive dependencies. The first two groups state the conclusions. Further groups include intermediate results whose hypotheses are discharged in the final proofs. See [the scope of the proofs](PAPER.md) for the meaning of the hypotheses.', 'Export SHA256 `'+summary['sha256']+'`']
for group,names in groups.items():
    parts.append('## '+group)
    for name in names:
        r=records[tuple(('Networks.'+name).split('.'))]
        assert r['kind']=='thm' and r['statement'].strip()
        module='lean/'+r['module'].replace('.','/')+'.lean'
        file=base/module
        lines=file.read_text().splitlines()
        hits=[i+1 for i,l in enumerate(lines) if re.search(r'\btheorem\s+(?:[\w]+\.)*'+re.escape(name.split('.')[-1])+r'\b',l)]
        if len(hits)>1:
            # In EnumRatesCompose the two channels use the same local theorem name.
            scope=name.rsplit('.',1)[0]
            hits=[i for i in hits if next((l for l in reversed(lines[:i-1])
                   if l.startswith(('namespace ', 'end '))), '') in
                   ('namespace '+scope, 'namespace Networks.'+scope)]
        assert len(hits)==1,(name,hits)
        href=module+'#L'+str(hits[0])
        parts.extend(['### ['+r['name']+']('+href+')','Axioms used  '+', '.join('`'+ax+'`' for ax in sorted(r['axioms'])), '```text\n'+r['statement']+'\n```'])
(base/'STATEMENTS.md').write_text('\n\n'.join(parts)+'\n')
print(f"{sum(map(len,groups.values()))} declarations indexed. {len(records)} logical roots checked.")
