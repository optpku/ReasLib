/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Matrix.QuadraticAffine
public import Mathlib.Analysis.Convex.Function
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Convexity of quadratic-affine functions

For a symmetric real matrix `Q`, the function
`x ↦ (1 / 2) * xᵀQx + aᵀx + α` is convex exactly when `Q` is positive
semidefinite. Convexity forces the quadratic form to be nonnegative by testing
the midpoint of `x` and `-x`. Positive semidefiniteness also implies convexity
of the set defined by the corresponding quadratic inequality.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 4.
-/

public section

open Matrix

/-- Convexity of the quadratic function forces its quadratic form to be nonnegative. -/
lemma dotProduct_mulVec_nonneg_of_convexOn_quadratic {n : Nat}
    {Q : Matrix (Fin n) (Fin n) ℝ} {a : Fin n → ℝ} {α : ℝ}
    (hconv : ConvexOn ℝ (Set.univ) (fun x : Fin n → ℝ =>
      (1 / 2 : ℝ) * dotProduct x (Q.mulVec x) + dotProduct x a + α)) :
    ∀ x, 0 ≤ dotProduct x (Q.mulVec x) := by
  intro x
  have hmid : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • (-x) = 0 := by
    rw [smul_neg, add_neg_cancel]
  have hineq := hconv.2 (Set.mem_univ x) (Set.mem_univ (-x))
    (by norm_num : 0 ≤ (1 / 2 : ℝ)) (by norm_num : 0 ≤ (1 / 2 : ℝ))
    (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  simp only [hmid, mulVec_zero, zero_dotProduct, mul_zero, zero_add, mulVec_neg,
    neg_dotProduct, dotProduct_neg, neg_neg, smul_eq_mul] at hineq
  linarith

/-- Positive semidefinite quadratic form yields convexity of the quadratic function. -/
lemma posSemidef_implies_convexity_quadratic {n : Nat}
    {Q : Matrix (Fin n) (Fin n) ℝ} {a : Fin n → ℝ} {α : ℝ}
    (hpos : Matrix.PosSemidef Q) :
    ConvexOn ℝ (Set.univ) (fun x : Fin n → ℝ =>
      (1 / 2 : ℝ) * dotProduct x (Q.mulVec x) + dotProduct x a + α) := by
  let q : (Fin n → ℝ) → ℝ := fun x => dotProduct x (Q.mulVec x)
  have hnonneg (x : Fin n → ℝ) : 0 ≤ q x := by
    simpa only [q, star_trivial] using hpos.dotProduct_mulVec_nonneg x
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ t u ht hu htu
  let s : Fin n → ℝ := t • x + u • y
  have hcross : dotProduct x (Q.mulVec y) + dotProduct y (Q.mulVec x) =
      q x + q y - q (x - y) := by
    have hsub := Matrix.dotProduct_mulVec_sub_self (Q := Q) x y
    change q (x - y) = q x + q y - _ at hsub
    linarith
  have hq : q s = t * q x + u * q y - t * u * q (x - y) := by
    have hexpand := Matrix.dotProduct_mulVec_combo (Q := Q) x y t u
    change q s = t ^ 2 * q x + u ^ 2 * q y + t * u * _ at hexpand
    rw [hexpand, hcross]
    have ht' : t ^ 2 + t * u = t := by linear_combination t * htu
    have hu' : u ^ 2 + t * u = u := by linear_combination u * htu
    calc
      _ = (t ^ 2 + t * u) * q x + (u ^ 2 + t * u) * q y - t * u * q (x - y) := by ring
      _ = _ := by rw [ht', hu']
  have hlin : dotProduct s a = t * dotProduct x a + u * dotProduct y a := by
    simp only [s, add_dotProduct, smul_dotProduct, smul_eq_mul]
  change (1 / 2 : ℝ) * q s + dotProduct s a + α ≤
    t * ((1 / 2 : ℝ) * q x + dotProduct x a + α) +
      u * ((1 / 2 : ℝ) * q y + dotProduct y a + α)
  rw [hq, hlin]
  have hsub := mul_nonneg (mul_nonneg ht hu) (hnonneg (x - y))
  have hconst : t * α + u * α = α := by rw [← add_mul, htu, one_mul]
  linarith

/-- For a symmetric real matrix `Q`, the quadratic-affine function
`x ↦ (1 / 2) ⟪x, Q x⟫ + ⟪x, a⟫ + α` is convex on the whole coordinate space
if and only if `Q` is positive semidefinite. -/
lemma convexOn_quadratic_iff_posSemidef {n : Nat}
    {Q : Matrix (Fin n) (Fin n) ℝ} {a : Fin n → ℝ} {α : ℝ}
    (hQ : Matrix.IsSymm Q) :
    ConvexOn ℝ (Set.univ) (fun x : Fin n → ℝ =>
      ((1 / 2 : ℝ) * dotProduct x (Q.mulVec x) + dotProduct x a + α)) ↔
      Matrix.PosSemidef Q := by
  refine ⟨fun hconv => ?_, posSemidef_implies_convexity_quadratic⟩
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (Matrix.isHermitian_iff_isSymm.mpr hQ)
    (fun x => ?_)
  simpa only [star_trivial] using dotProduct_mulVec_nonneg_of_convexOn_quadratic hconv x

/-- The zero sublevel of the quadratic-affine function
`x ↦ (1 / 2) ⟪x, Q x⟫ + ⟪x, a⟫ + α` is convex when `Q` is positive semidefinite.
Such sublevels include solid ellipsoids, paraboloids, and the unit ball. -/
lemma convex_quadratic_inequality_set {n : Nat}
    {Q : Matrix (Fin n) (Fin n) ℝ} {a : Fin n → ℝ} {α : ℝ}
    (hQ : Matrix.PosSemidef Q) :
    Convex ℝ {x : Fin n → ℝ |
      ((1 / 2 : ℝ) * dotProduct x (Q.mulVec x) + dotProduct x a + α) ≤ 0} := by
  have hf := posSemidef_implies_convexity_quadratic (Q := Q) (a := a) (α := α) hQ
  simpa using hf.convex_le (0 : ℝ)
