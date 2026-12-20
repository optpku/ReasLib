/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.RecessionCone.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Recession cones of linear inequality sets

For a nonempty intersection of halfspaces, its recession directions satisfy
the homogeneous versions of the defining inequalities. The module treats
inner-product lower bounds and upper bounds given by linear functionals.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 8.
-/

public section

open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Inner product with a translated point splits into a sum. -/
private lemma inner_add_smul_eq (x y b : E) (t : ℝ) :
    ⟪x + t • y, b⟫ = ⟪x, b⟫ + t * ⟪y, b⟫ := by
  simp [inner_add_left, real_inner_smul_left]

/-- If a linear function is bounded below on `t ≥ 0`, its slope is nonnegative. -/
private lemma nonneg_of_forall_add_smul_ge {a b c : ℝ} (h : ∀ t ≥ 0, a + t * b ≥ c) : 0 ≤ b := by
  by_contra hb
  have hb' : b < 0 := lt_of_not_ge hb
  have h0 : a ≥ c := by
    have h0' := h 0 (by linarith)
    simpa using h0'
  set t : ℝ := (a - c) / (-b) + 1
  have hbpos : 0 < -b := by linarith
  have ht_nonneg : 0 ≤ t := by
    have hdiff : 0 ≤ a - c := by linarith
    have hdiv : 0 ≤ (a - c) / (-b) := div_nonneg hdiff (le_of_lt hbpos)
    have hsum : 0 ≤ (a - c) / (-b) + 1 := by linarith
    simpa [t] using hsum
  have hineq : a + t * b ≥ c := h t ht_nonneg
  have hbne : b ≠ 0 := ne_of_lt hb'
  have hdiv : b / (-b) = -1 := by
    calc
      b / (-b) = -(b / b) := by simp [div_neg_eq_neg_div]
      _ = -1 := by simp [hbne]
  have hval : a + t * b = c + b := by
    have :
        a + ((a - c) / (-b) + 1) * b = c + b := by
      calc
        a + ((a - c) / (-b) + 1) * b
            = a + (a - c) / (-b) * b + b := by ring
        _ = a + (a - c) * b / (-b) + b := by
              simpa using (div_mul_eq_mul_div (a - c) (-b) b)
        _ = a + (a - c) * (b / (-b)) + b := by
              simpa using (mul_div_assoc (a - c) b (-b))
        _ = a + (a - c) * (-1) + b := by simp [hdiv]
        _ = c + b := by ring
    simpa [t] using this
  have hcontr : c + b ≥ c := by simpa [hval] using hineq
  have hb_nonneg : 0 ≤ b := by linarith
  exact (not_le_of_gt hb') hb_nonneg

/-- Vectors in the recession cone of a nonempty intersection of half-spaces have
nonnegative inner products with the defining normals. -/
private lemma recessionCone_subset_inner_ge_zero {ι : Type*} (I : Set ι)
    (b : ι → E) (β : ι → Real)
    (hC :
      ({x : E | ∀ i, i ∈ I → ⟪x, b i⟫ ≥ β i} : Set _).Nonempty)
    {y : E}
    (hy :
      y ∈ Set.rayRecessionCone ℝ
        ({x : E | ∀ i, i ∈ I → ⟪x, b i⟫ ≥ β i} : Set _)) :
    ∀ i, i ∈ I → ⟪y, b i⟫ ≥ 0 := by
  rcases hC with ⟨x0, hx0⟩
  intro i hi
  have hineq : ∀ t ≥ 0, ⟪x0, b i⟫ + t * ⟪y, b i⟫ ≥ β i := by
    intro t ht
    have hxmem :
        x0 + t • y ∈
          ({x : E | ∀ i, i ∈ I → ⟪x, b i⟫ ≥ β i} : Set _) :=
      Set.mem_rayRecessionCone_iff.mp hy hx0 t ht
    have hbi : ⟪x0 + t • y, b i⟫ ≥ β i := hxmem i hi
    simpa [inner_add_smul_eq] using hbi
  exact nonneg_of_forall_add_smul_ge hineq

/-- The recession cone of a nonempty set defined by the halfspace inequalities
`⟪x, b i⟫ ≥ β i` for `i ∈ I` is defined by the homogeneous inequalities
`⟪y, b i⟫ ≥ 0` for the same indices. -/
theorem recessionCone_eq_inner_ge_zero {ι : Type*} (I : Set ι)
    (b : ι → E) (β : ι → Real)
    (hC :
      ({x : E | ∀ i, i ∈ I → ⟪x, b i⟫ ≥ β i} : Set _).Nonempty) :
    Set.rayRecessionCone ℝ
        ({x : E | ∀ i, i ∈ I → ⟪x, b i⟫ ≥ β i} : Set _) =
      {y : E | ∀ i, i ∈ I → ⟪y, b i⟫ ≥ 0} := by
  ext y
  constructor
  · intro hy
    exact recessionCone_subset_inner_ge_zero (I := I) (b := b) (β := β) hC hy
  · intro hy
    rw [Set.mem_rayRecessionCone_iff]
    intro x hx t ht i hi
    have hx_i : ⟪x, b i⟫ ≥ β i := hx i hi
    have hy_i : ⟪y, b i⟫ ≥ 0 := hy i hi
    have hsum : ⟪x, b i⟫ + t * ⟪y, b i⟫ ≥ β i := by
      have hnonneg : 0 ≤ t * ⟪y, b i⟫ := mul_nonneg ht hy_i
      linarith
    simpa [inner_add_smul_eq] using hsum

/-- The recession cone of a nonempty set defined by indexed linear upper bounds consists of the
directions on which every defining linear functional is nonpositive. -/
theorem Set.rayRecessionCone_eq_of_linear_le
    {F : Type*} [AddCommGroup F] [Module ℝ F] {ι : Type*}
    (ℓ : ι → F →ₗ[ℝ] ℝ) (b : ι → ℝ) (hC : {x : F | ∀ i, ℓ i x ≤ b i}.Nonempty) :
    Set.rayRecessionCone ℝ {x : F | ∀ i, ℓ i x ≤ b i} = {y : F | ∀ i, ℓ i y ≤ 0} := by
  obtain ⟨x₀, hx₀⟩ := hC
  ext y
  constructor
  · intro hy i
    have hs : 0 ≤ -(ℓ i y) := by
      apply nonneg_of_forall_add_smul_ge (a := -(ℓ i x₀)) (c := -(b i))
      intro t ht
      have hstep := Set.mem_rayRecessionCone_iff.mp hy hx₀ t ht
      have hi : ℓ i (x₀ + t • y) ≤ b i := hstep i
      rw [map_add, map_smul, smul_eq_mul] at hi
      linarith only [hi]
    exact neg_nonneg.mp hs
  · intro hy
    refine Set.mem_rayRecessionCone_iff.mpr fun x hx t ht i => ?_
    rw [map_add, map_smul, smul_eq_mul]
    exact add_le_of_le_of_nonpos (hx i) (mul_nonpos_of_nonneg_of_nonpos ht (hy i))
