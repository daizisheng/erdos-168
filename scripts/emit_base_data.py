"""Byte transcription of the frozen certificate into Lean data.

No search, optimizer, or mathematical result is run here. All certificate
assertions must be checked in Lean; the input SHA only binds the source.
"""
from pathlib import Path
import hashlib

own = Path(__file__).resolve().parent
src = own.parent / 'certificates' / 'g1_finite_base_v1.cert'
raw = src.read_bytes()
assert hashlib.sha256(raw).hexdigest() == '34446688ebd04f315c6e0a69e424216bd369f1e9a01fed05d8452e3bc33d80a5'
lines = raw.decode('ascii').splitlines()
assert lines[0] == 'G1_BASE_V1 256 55296 65'
out = own.parent / 'G1' / 'Base'
out.mkdir(exist_ok=True)
# The 65 boards are written into five files (contiguous ranges of cutoffs, of roughly equal
# checking time), so that the Mathlib import is paid five times rather than 130 times.
PART_ENDS = [4096, 12288, 23328, 39366, 55296]
parts = [[] for _ in PART_ENDS]
boards = []
i = 1
while i < len(lines):
    fields = lines[i].split()
    if fields[0] == 'END':
        break
    assert fields[0] == 'BOARD'
    n, width, bound = map(int, fields[1:])
    heights, values = [], []
    i += 1
    for col in range(width):
        fields = lines[i].split()
        assert fields[0] == 'P' and int(fields[1]) == col
        size = int(fields[2])
        assert size == len(fields[3:]) and size & (size-1) == 0
        heights.append(size.bit_length()-1)
        values.append(fields[3:])
        i += 1
    assert lines[i].startswith('COVER ')
    i += 1
    body = '\n'.join([
        'namespace Erdos168G1.BaseData',
        f'def h{n} : ℕ → ℕ\n' + ''.join(f'  | {a} => {h}\n' for a,h in enumerate(heights)) + '  | _ => 0',
        '\n'.join(f'def tree{n}_{a} : PotentialTree {heights[a]} :=\n  potential_tree% {heights[a]} "{",".join(vs)}"'
                    for a,vs in enumerate(values)),
        f'def trees{n} : (a : ℕ) → PotentialTree (h{n} a)\n' +
          ''.join(f'  | {a} => tree{n}_{a}\n' for a in range(width)) + f'  | _+{width} => .leaf 0',
        'end Erdos168G1.BaseData',
        '',
    ])
    steps = ''.join(f'      | {a}, _ => tree_step_sound tree{n}_{a} tree{n}_{a+1} (by decide +kernel) (by decide +kernel)\n'
                    for a in range(width-1))
    proof = f'''namespace Erdos168G1.BaseCases
open BaseData
theorem g1_{n} : G1At {n} := by
  have hh : ∀ a : Fin {width}, h{n} a.val = colSize {n} a.val := fun a =>
    (colSize_eq_of_bounds ((by decide +kernel : ∀ a : Fin {width},
      {n} / 2^a.val < 3^(h{n} a.val) ∧ (h{n} a.val = 0 ∨ 3^(h{n} a.val-1) ≤ {n} / 2^a.val)) a)).symm
  have hg : g {n} = {bound} := by decide +kernel
  have cert : ColumnLowerCertificate {width} h{n} {bound} :=
    {{ potential := fun a s => (trees{n} a).eval s
      initial := tree_initial_sound tree{n}_0 (by decide +kernel)
      step := fun a ha => (match a, ha with
{steps}      | _+{width-1}, ha => absurd ha (by omega))
      terminal := tree_terminal_sound tree{n}_{width-1} (by decide +kernel) }}
  apply certificate_g1 (height := h{n}) (w := {width}) (by decide +kernel) hh
  simpa only [hg] using cert
end Erdos168G1.BaseCases
'''
    k = next(j for j,e in enumerate(PART_ENDS) if n <= e)
    parts[k].append(f'-- ===== cutoff {n} =====\n' + body + proof)
    boards.append((n,width,bound))
assert len(boards) == 65
for k, chunks in enumerate(parts):
    header = ('import G1.Certificates\n'
              'set_option maxRecDepth 4096\n'
              'set_option maxHeartbeats 2000000\n'
              '-- The linters only inspect tactic style; these files are generated.\n'
              'set_option linter.all false\n\n')
    (out / f'Part{k+1}.lean').write_text(header + '\n'.join(chunks))
print(f'Transcribed {len(boards)} tables. No certificate assertion was accepted or proved.')

ns = [n for n,_,_ in boards]
aggregate = '\n'.join(f'import G1.Base.Part{k+1}' for k in range(len(PART_ENDS)))
aggregate += '\nimport G1.Staircase\nnamespace Erdos168G1\nopen BaseCases\n'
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
