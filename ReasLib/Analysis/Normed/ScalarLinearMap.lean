/-
Copyright (c) 2026 Wanli Ma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wanli Ma
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic
public import Mathlib.Tactic.FieldSimp

/-!
# Continuous linear endomorphisms of the scalar field

A continuous linear endomorphism `L` of a nontrivially normed field acts
by multiplication by `L 1`. If `L 1` is nonzero, the map is bijective with
inverse given by division by `L 1`.

## References

* Terence Tao, *Analysis II*, Section 6.8.
-/

@[expose] public section

/-- A continuous linear endomorphism of the scalar field is bijective if its value at one
is nonzero. -/
lemma ContinuousLinearMap.bijective_of_apply_one_ne_zero
    {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    (L : 𝕜 →L[𝕜] 𝕜) (hL : L 1 ≠ 0) : Function.Bijective L := by
  constructor
  · intro x y hxy
    have hlin : L (x - y) = (x - y) * L 1 := by
      simpa [smul_eq_mul] using (L.map_smulₛₗ (x - y) 1)
    have hzero : L (x - y) = 0 := by
      simpa [map_sub, hxy]
    have hmul : (x - y) * L 1 = 0 := by
      simpa [hlin] using hzero
    have hxyeq : x - y = 0 := (mul_eq_zero.mp hmul).resolve_right hL
    exact sub_eq_zero.mp hxyeq
  · intro y
    refine ⟨y / L 1, ?_⟩
    have hlin : L (y / L 1) = (y / L 1) * L 1 := by
      simpa [smul_eq_mul] using (L.map_smulₛₗ (y / L 1) 1)
    calc
      L (y / L 1) = (y / L 1) * L 1 := hlin
      _ = y := by
        field_simp [hL]

end
