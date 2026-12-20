/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Yifan Bai, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Basic.Real.Basic

/-!
# Fiberwise addition of convex sets

Given two convex subsets of a product of real vector spaces, the set obtained
by taking the Minkowski sum of their fibers over each first coordinate is
convex. The same holds for the fiberwise sum over the second coordinate.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 3.
-/

public section

open scoped Pointwise

section
variable {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F]

private lemma smul_add_smul_add_eq {a b : ℝ} (z1 z1' z2 z2' : F) :
    (a • z1 + b • z1') + (a • z2 + b • z2') =
      a • (z1 + z2) + b • (z1' + z2') := by
  simp only [smul_add, add_add_add_comm]

/-- Adding the second coordinates of two convex sets while requiring their first coordinates to agree produces a convex set. -/
theorem Convex.fiberwise_add {C1 C2 : Set (E × F)}
    (hC1 : Convex Real C1) (hC2 : Convex Real C2) :
    Convex Real
      {x : E × F |
        ∃ z1 z2 : F,
          (x.1, z1) ∈ C1 ∧ (x.1, z2) ∈ C2 ∧ z1 + z2 = x.2} := by
  intro x hx y hy a b ha hb hab
  rcases hx with ⟨z1, z2, hx1, hx2, hxsum⟩
  rcases hy with ⟨z1', z2', hy1, hy2, hysum⟩
  refine ⟨a • z1 + b • z1', a • z2 + b • z2', ?_, ?_, ?_⟩
  · have hcombo : a • (x.1, z1) + b • (y.1, z1') ∈ C1 :=
      hC1 hx1 hy1 ha hb hab
    simpa using hcombo
  · have hcombo : a • (x.1, z2) + b • (y.1, z2') ∈ C2 :=
      hC2 hx2 hy2 ha hb hab
    simpa using hcombo
  · calc
      (a • z1 + b • z1') + (a • z2 + b • z2') =
          a • (z1 + z2) + b • (z1' + z2') :=
        smul_add_smul_add_eq (z1 := z1) (z1' := z1') (z2 := z2) (z2' := z2')
      _ = a • x.2 + b • y.2 := by
        simp [hxsum, hysum]
      _ = (a • x + b • y).2 := by
        simp

/-- Adding the first coordinates of two convex sets while requiring their second coordinates to agree produces a convex set. -/
theorem Convex.fiberwise_add_left {C1 C2 : Set (E × F)}
    (hC1 : Convex Real C1) (hC2 : Convex Real C2) :
    Convex Real
      {x : E × F |
        ∃ y1 y2 : E,
          (y1, x.2) ∈ C1 ∧ (y2, x.2) ∈ C2 ∧ y1 + y2 = x.1} := by
  intro x hx y hy a b ha hb hab
  rcases hx with ⟨y1, y2, hx1, hx2, hxsum⟩
  rcases hy with ⟨y1', y2', hy1, hy2, hysum⟩
  refine ⟨a • y1 + b • y1', a • y2 + b • y2', ?_, ?_, ?_⟩
  · have hcombo : a • (y1, x.2) + b • (y1', y.2) ∈ C1 :=
      hC1 hx1 hy1 ha hb hab
    simpa using hcombo
  · have hcombo : a • (y2, x.2) + b • (y2', y.2) ∈ C2 :=
      hC2 hx2 hy2 ha hb hab
    simpa using hcombo
  · calc
      (a • y1 + b • y1') + (a • y2 + b • y2') =
          a • (y1 + y2) + b • (y1' + y2') :=
        smul_add_smul_add_eq (z1 := y1) (z1' := y1') (z2 := y2) (z2' := y2')
      _ = a • x.1 + b • y.1 := by
        simp [hxsum, hysum]
      _ = (a • x + b • y).1 := by
        simp

end
