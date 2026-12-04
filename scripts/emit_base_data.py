"""Byte transcription of the frozen certificate into Lean data.

No search, optimizer, or mathematical result is run here. All certificate
assertions must be checked in Lean; the input SHA only binds the source.
"""
from pathlib import Path
import hashlib
import itertools

own = Path(__file__).resolve().parent
src = own.parent / 'certificates' / 'g1_finite_base_v1.cert'
raw = src.read_bytes()
assert hashlib.sha256(raw).hexdigest() == '34446688ebd04f315c6e0a69e424216bd369f1e9a01fed05d8452e3bc33d80a5'
lines = raw.decode('ascii').splitlines()
assert lines[0] == 'G1_BASE_V1 256 55296 65'
out = own.parent / 'G1' / 'BaseData'
out.mkdir(exist_ok=True)
cases = own.parent / 'G1' / 'BaseCases'
cases.mkdir(exist_ok=True)
boards = []
def tree(values):
    if len(values) == 1:
        return '(.leaf ' + values[0] + ')'
    return '(.branch ' + tree(values[0::2]) + ' ' + tree(values[1::2]) + ')'
i = 1
while i < len(lines):
    fields = lines[i].split()
    if fields[0] == 'END':
        break
    assert fields[0] == 'BOARD'
    n, width, bound = map(int, fields[1:])
    rows, heights, values = [], [], []
    i += 1
    for col in range(width):
        fields = lines[i].split()
        assert fields[0] == 'P' and int(fields[1]) == col
        size = int(fields[2])
        assert size == len(fields[3:]) and size & (size-1) == 0
        heights.append(size.bit_length()-1)
        rows.append('#[' + ','.join(fields[3:]) + ']')
        values.append(fields[3:])
        i += 1
    assert lines[i].startswith('COVER ')
    i += 1
    body = '\n'.join([
        'import G1.NumericMasks',
        'namespace Erdos168G1.BaseData',
        f'def h{n} : ℕ → ℕ\n' + ''.join(f'  | {a} => {h}\n' for a,h in enumerate(heights)) + '  | _ => 0',
        '\n'.join(f'def tree{n}_{a} : PotentialTree {heights[a]} := {tree(vs)}'
                    for a,vs in enumerate(values)),
        f'def numPotential{n} : ℕ → ℕ → ℕ\n' +
          ''.join(f'  | {a}, s => tree{n}_{a}.evalNum s\n' for a in range(width)) + '  | _, _ => 0',
        f'def potential{n} (a : ℕ) (s : ColumnMask (h{n} a)) : ℕ :=\n' +
          f'  numPotential{n} a (encodeMask s)',
        'end Erdos168G1.BaseData',
        '',
    ])
    (out / f'N{n}.lean').write_text(body)
    step_lines = []
    for a in range(width-1):
        step_lines.append(f'''private theorem step{n}_{a} : ∀ s : ColumnMask (h{n} {a}),
    ∀ t : ColumnMask (h{n} {a+1}), ColumnLegal s t →
      potential{n} {a+1} t ≤ potential{n} {a} s + maskCost t := by
  simp only [potential{n},numPotential{n},h{n},PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step{n}_{a}
''')
    proof = f'''import G1.BaseData.N{n}
import G1.MaskCheck
import G1.TreeCertificate
namespace Erdos168G1.BaseCases
open BaseData
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
private theorem initial{n} : ∀ s : ColumnMask (h{n} 0),
    potential{n} 0 s ≤ maskCost s := by
  simp only [potential{n},numPotential{n},h{n},PotentialTree.evalNum_eq,decode_encode]
  apply tree_initial_sound
  decide +kernel
#check initial{n}
{''.join(step_lines)}
private theorem steps{n} : ∀ a : Fin {width-1}, ∀ s : ColumnMask (h{n} a.val),
    ∀ t : ColumnMask (h{n} (a.val+1)), ColumnLegal s t →
      potential{n} (a.val+1) t ≤ potential{n} a.val s + maskCost t := by
  intro a
  fin_cases a
{''.join(f'  · exact step{n}_{a}\n' for a in range(width-1))}
private theorem terminal{n} : ∀ s : ColumnMask (h{n} {width-1}),
    {bound} ≤ potential{n} {width-1} s := by
  simp only [potential{n},numPotential{n},h{n},PotentialTree.evalNum_eq,decode_encode]
  apply tree_terminal_sound
  decide +kernel
theorem g1_{n} : G1At {n} := by
  have hh : ∀ a : Fin {width}, h{n} a.val = colSize {n} a.val := by decide
  have hg : g {n} = {bound} := by decide
  have cert : ColumnLowerCertificate {width} h{n} {bound} :=
    {{ potential := potential{n}
      initial := initial{n}
      step := by
        intro a ha s t hl
        exact steps{n} ⟨a,by omega⟩ s t hl
      terminal := terminal{n} }}
  apply certificate_g1 (height := h{n}) (w := {width}) (by decide) hh
  simpa only [hg] using cert
#print axioms g1_{n}
end Erdos168G1.BaseCases
'''
    (cases / f'N{n}.lean').write_text(proof)
    boards.append((n,width,bound))
assert len(boards) == 65
(out / 'TRANSCRIPTION.tsv').write_text('cutoff\twidth\tclaimed_bound\n' +
    ''.join(f'{n}\t{w}\t{b}\n' for n,w,b in boards))
print(f'Transcribed {len(boards)} tables. No certificate assertion was accepted or proved.')

ns = [n for n,_,_ in boards]
aggregate = '\n'.join(f'import G1.BaseCases.N{n}' for n in ns)
aggregate += '\nimport G1.Thresholds\nnamespace Erdos168G1\nopen BaseCases\n'
aggregate += 'set_option maxRecDepth 4096\nset_option maxHeartbeats 2000000\n'
aggregate += 'def baseThresholds : List ℕ := [' + ','.join(map(str,ns)) + ']\n'
aggregate += 'theorem base_seeds : ∀ n ∈ baseThresholds, G1At n := by\n  intro n hn\n'
aggregate += '  simp only [baseThresholds,List.mem_cons,List.not_mem_nil,or_false] at hn\n'
aggregate += '  rcases hn with ' + ' | '.join('rfl' for _ in ns) + '\n'
aggregate += ''.join(f'  · exact g1_{n}\n' for n in ns)
aggregate += 'theorem base_gaps : FlatGaps baseThresholds := by\n  simp only [baseThresholds,FlatGaps]\n  repeat\' apply And.intro\n  all_goals decide +kernel\n'
aggregate += '''theorem finite_base (n : ℕ) (hl : 256≤n) (hh : n≤55296) : G1At n := by
  apply fill_threshold_gaps 256 ''' + '[' + ','.join(map(str,ns[1:])) + '''] base_seeds base_gaps n hl
  exact hh
#print axioms finite_base
end Erdos168G1
'''
(own.parent / 'G1' / 'FiniteBase.lean').write_text(aggregate)
