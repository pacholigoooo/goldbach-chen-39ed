"""Independently rebuild the fixed-power conclusions with the ordinary Fourier proof."""

import os
from pathlib import Path
import subprocess


portable = Path(__file__).resolve().parent
audit = portable.parent
tools_dir = audit.parent
workspace = tools_dir.parent
work = Path(os.environ.get('GOLDBACH_LEAN', workspace / 'goldbach-two-sol-1130' / 'lean')).resolve()
out = audit / 'ordinary39'
out.mkdir(exist_ok=True)
explicit_name = 'QuantRowsToJoint39ExplicitFourier'
explicit_source = out / (explicit_name + '.lean')
ordinary = (portable / 'Chen39SourceFourier.lean').read_text(encoding='utf-8')
assert ordinary.count('Chen39SourceFourier') == 2
explicit_source.write_text(ordinary.replace('Chen39SourceFourier', explicit_name), encoding='utf-8')
review = out / 'Review39Ordinary.lean'
review.write_text('''import QuantRowsToJoint39Squarefree
import QuantRowsToJoint39OmegaFinal
import Chen39PowerPositive
import Chen39RightProjectionUpper
import Chen39FiveAdjustedWeight

#check ChenSquareSample.SieveFourier.remove_presieved_logprime_explicit39
#print axioms QuantRowsToJoint39ExplicitFourier.ranked_physical_blocks
#print axioms QuantRowsToJoint39Final.fixed_power_joint_count
#print axioms Chen39PowerPositive.almost_all_bounded_factors
#print axioms QuantRowsToJoint39Squarefree.fixed_power_joint_squarefree_count
#print axioms QuantRowsToJoint39OmegaFinal.original_rank_log_joint_count
#print axioms Chen39RightProjectionUpper.right_supply_order
#print axioms Chen39FiveAdjustedWeight.true_lower
#print axioms Chen39FiveAdjustedWeight.positive_mass_witness
''', encoding='utf-8')
sources = [explicit_source]
for name in ('Assembly', 'DebitBudget', 'Final', 'Squarefree', 'RelativeCount', 'Omega', 'OmegaFinal',
             'OmegaLarge', 'OmegaSquarefree'):
    sources.append(tools_dir / ('QuantRowsToJoint39' + name + '.lean'))
for name in ('PowerPositive', 'RightProjection', 'RightProjectionUpper', 'FiveAdjustedWeight',
             'HardModelObstruction', 'AdjustedConvolution'):
    sources.append(workspace / 'goldbach-chen-39ed' / ('Chen39' + name + '.lean'))
sources.append(review)
sources.append(out / 'Review39Window.lean')
env = os.environ.copy()
env['LEAN_PATH'] = os.pathsep.join(filter(None, [str(out), str(audit), env.get('LEAN_PATH', '')]))
with (out / 'build.log').open('w', encoding='utf-8') as log:
    for source in sources:
        label = f'Checking {source.name}'
        print(label, flush=True)
        log.write(label + '\n')
        log.flush()
        subprocess.run(['lake', 'env', 'lean', '-DautoImplicit=false', '-DwarningAsError=true',
                        '-R', str(source.parent), '-o', str(out / (source.stem + '.olean')),
                        str(source)], cwd=work, env=env, stdout=log,
                       stderr=subprocess.STDOUT, check=True)
    log.write('All ordinary-chain checks passed.\n')
print('All ordinary-chain checks passed.', flush=True)
