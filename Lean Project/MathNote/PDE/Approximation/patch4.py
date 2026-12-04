import os
p = 'OrthogonalAffine.lean'
s = open(p, encoding='utf-8').read()
a = """    intro x y
    rw [dist_eq_norm, dist_eq_norm]
    have hsub : Q.symm (x - x\u2080) - Q.symm (y - x\u2080) = Q.symm ((x - x\u2080) - (y - x\u2080)) := by
      rw [map_sub]
    rw [hsub, Q.symm.norm_map]
    congr 1
    abel"""
b = """    intro x y
    rw [dist_eq_norm, dist_eq_norm]
    have h1 : Q.symm (x - x\u2080) - Q.symm (y - x\u2080) = Q.symm (x - y) := by
      rw [\u2190 map_sub]
      congr 1
      abel
    rw [h1, Q.symm.norm_map]"""
assert s.count(a) == 1
s = s.replace(a, b)
open(p + '.tmpnew', 'w', encoding='utf-8').write(s)
os.replace(p + '.tmpnew', p)
print('patched')
