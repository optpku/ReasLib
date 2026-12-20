/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Data.List.TFAE
public import ReasLib.Analysis.InnerProductSpace.FirmlyNonexpansive
public import ReasLib.Analysis.Normed.Nonexpansive
import Mathlib.Analysis.InnerProductSpace.Continuous
import ReasLib.Analysis.InnerProductSpace.NormSquare
import ReasLib.Analysis.InnerProductSpace.Quadratic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.TFAE

/-!
# Quasinonexpansive maps and their fixed points

Firm quasinonexpansiveness on a subset of a real inner product space admits
several equivalent inner-product inequalities at fixed points and is equivalent
to quasinonexpansiveness of the reflected map. For quasinonexpansive maps,
fixed-point sets are convex on convex domains and can be expressed by
intersecting half-spaces with the domain. They are closed and convex when
the domain is closed and convex.

A finite average with positive weights summing to one has exactly the common
fixed points of its component maps when they are quasinonexpansive and have
a common fixed point.

## References

* Heinz H. Bauschke and Patrick L. Combettes, *Convex Analysis and Monotone
  Operator Theory in Hilbert Spaces* (2017), Chapter 4.
-/

@[expose] public section

namespace SubtypeQuasinonexpansiveness

open scoped InnerProductSpace

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {D : Set E}

/-- For each input `x` and fixed point `y` of `T` in `D`, the squared norm of
`T x - y` is bounded by its inner product with `x - y`. -/
def ImageNormSqLeInner (T : D → E) : Prop :=
  ∀ x y : D, T y = (y : E) →
    ‖T x - (y : E)‖ ^ 2 ≤ ⟪(x : E) - (y : E), T x - (y : E)⟫_ℝ

/-- For each input `x` and fixed point `y` of `T` in `D`, the inner product of
`y - T x` with the residual `x - T x` is nonpositive. -/
def ResidualInnerNonpos (T : D → E) : Prop :=
  ∀ x y : D, T y = (y : E) →
    ⟪(y : E) - T x, (x : E) - T x⟫_ℝ ≤ 0

/-- For each input `x` and fixed point `y` of `T` in `D`, the squared norm of
the displacement `T x - x` is bounded by its inner product with `y - x`. -/
def DisplacementNormSqLeInner (T : D → E) : Prop :=
  ∀ x y : D, T y = (y : E) →
    ‖T x - (x : E)‖ ^ 2 ≤ ⟪(y : E) - (x : E), T x - (x : E)⟫_ℝ

/-- The reflected map `2T - Id` has the same fixed points as `T` on `D`. -/
lemma reflectedMap_fixed_iff (T : D → E) {y : D} :
    reflectedMap D T y = (y : E) ↔ T y = (y : E) := by
  unfold reflectedMap
  constructor
  · intro hy
    have hzero : (2 : ℝ) • (T y - (y : E)) = 0 := by
      calc
        (2 : ℝ) • (T y - (y : E)) = (2 : ℝ) • T y - (2 : ℝ) • (y : E) := by
          rw [smul_sub]
        _ = ((2 : ℝ) • T y - (y : E)) - (y : E) := by
          simp [two_smul, sub_eq_add_neg, add_assoc]
        _ = 0 := by rw [hy, sub_self]
    rcases smul_eq_zero.mp hzero with htwo | hsub
    · norm_num at htwo
    · exact sub_eq_zero.mp hsub
  · intro hy
    simp [hy, two_smul]

/-- Firm quasinonexpansiveness is equivalent to the image norm bound at every
fixed point, by expanding `x - y = (x - T x) + (T x - y)`. -/
lemma firmly_iff_image
    (T : D → E) :
    IsFirmlyQuasinonexpansiveOn T ↔ ImageNormSqLeInner T := by
  constructor
  · intro hFirm x y hy
    let a : E := (x : E) - T x
    let b : E := T x - (y : E)
    have hdecomp : a + b = (x : E) - (y : E) := by
      -- Write the input difference as the sum of the residual and image difference.
      simp [a, b, sub_eq_add_neg, add_assoc, add_left_comm, add_comm]
    have hnorm :
        ‖(x : E) - (y : E)‖ ^ 2 = ‖a‖ ^ 2 + 2 * ⟪a, b⟫_ℝ + ‖b‖ ^ 2 := by
      -- Expanding the squared norm isolates the cross term `⟪a, b⟫_ℝ`.
      simpa [hdecomp] using norm_add_sq_real a b
    have hinner : ⟪(x : E) - (y : E), b⟫_ℝ = ⟪a, b⟫_ℝ + ‖b‖ ^ 2 := by
      -- The image inner product is the cross term plus `‖b‖^2`.
      calc
        ⟪(x : E) - (y : E), b⟫_ℝ = ⟪a + b, b⟫_ℝ := by rw [hdecomp]
        _ = ⟪a, b⟫_ℝ + ⟪b, b⟫_ℝ := by rw [inner_add_left]
        _ = ⟪a, b⟫_ℝ + ‖b‖ ^ 2 := by rw [real_inner_self_eq_norm_sq]
    have hFirm' : ‖b‖ ^ 2 + ‖a‖ ^ 2 ≤ ‖(x : E) - (y : E)‖ ^ 2 := by
      simpa [a, b, add_comm, add_left_comm, add_assoc] using hFirm x y hy
    -- The quadratic expansion shows that the missing slack is exactly `2 * ⟪a, b⟫_ℝ`.
    nlinarith [hFirm', hnorm, hinner]
  · intro hTx x y hy
    let a : E := (x : E) - T x
    let b : E := T x - (y : E)
    have hdecomp : a + b = (x : E) - (y : E) := by
      -- Write the input difference as the sum of the residual and image difference.
      simp [a, b, sub_eq_add_neg, add_assoc, add_left_comm, add_comm]
    have hnorm :
        ‖(x : E) - (y : E)‖ ^ 2 = ‖a‖ ^ 2 + 2 * ⟪a, b⟫_ℝ + ‖b‖ ^ 2 := by
      -- Expanding the squared norm isolates the same cross term as above.
      simpa [hdecomp] using norm_add_sq_real a b
    have hinner : ⟪(x : E) - (y : E), b⟫_ℝ = ⟪a, b⟫_ℝ + ‖b‖ ^ 2 := by
      -- The image inner product is the cross term plus the squared image norm.
      calc
        ⟪(x : E) - (y : E), b⟫_ℝ = ⟪a + b, b⟫_ℝ := by rw [hdecomp]
        _ = ⟪a, b⟫_ℝ + ⟪b, b⟫_ℝ := by rw [inner_add_left]
        _ = ⟪a, b⟫_ℝ + ‖b‖ ^ 2 := by rw [real_inner_self_eq_norm_sq]
    have hTx' : ‖b‖ ^ 2 ≤ ⟪(x : E) - (y : E), b⟫_ℝ := by
      simpa [b] using hTx x y hy
    -- Reversing the expansion recovers the firm quasinonexpansive inequality.
    nlinarith [hTx', hnorm, hinner]

/-- The image norm bound is equivalent to nonpositivity of the residual inner
product at every fixed point. The two inequalities use opposite signs of the same cross term. -/
lemma image_iff_residual
    (T : D → E) :
    ImageNormSqLeInner T ↔ ResidualInnerNonpos T := by
  constructor
  · intro hTx x y hy
    let a : E := (x : E) - T x
    let b : E := T x - (y : E)
    have hdecomp : a + b = (x : E) - (y : E) := by
      -- Write the input difference as the sum of the residual and image difference.
      simp [a, b, sub_eq_add_neg, add_assoc, add_left_comm, add_comm]
    have hinner : ⟪(x : E) - (y : E), b⟫_ℝ = ⟪a, b⟫_ℝ + ‖b‖ ^ 2 := by
      -- The image bound differs from `0 ≤ ⟪a, b⟫_ℝ` only by the `‖b‖^2` term.
      calc
        ⟪(x : E) - (y : E), b⟫_ℝ = ⟪a + b, b⟫_ℝ := by rw [hdecomp]
        _ = ⟪a, b⟫_ℝ + ⟪b, b⟫_ℝ := by rw [inner_add_left]
        _ = ⟪a, b⟫_ℝ + ‖b‖ ^ 2 := by rw [real_inner_self_eq_norm_sq]
    have hsign : ⟪(y : E) - T x, (x : E) - T x⟫_ℝ = -⟪a, b⟫_ℝ := by
      -- The residual condition is the nonpositivity of the same cross term with the opposite sign.
      calc
        ⟪(y : E) - T x, (x : E) - T x⟫_ℝ = ⟪-b, a⟫_ℝ := by simp [a, b]
        _ = -⟪b, a⟫_ℝ := by rw [inner_neg_left]
        _ = -⟪a, b⟫_ℝ := by rw [real_inner_comm]
    have hTx' : ‖b‖ ^ 2 ≤ ⟪(x : E) - (y : E), b⟫_ℝ := by
      simpa [b] using hTx x y hy
    -- Both clauses reduce to the sign of `⟪a, b⟫_ℝ`.
    nlinarith [hTx', hinner, hsign]
  · intro hInner x y hy
    let a : E := (x : E) - T x
    let b : E := T x - (y : E)
    have hdecomp : a + b = (x : E) - (y : E) := by
      -- Use the same decomposition as in the forward direction.
      simp [a, b, sub_eq_add_neg, add_assoc, add_left_comm, add_comm]
    have hinner : ⟪(x : E) - (y : E), b⟫_ℝ = ⟪a, b⟫_ℝ + ‖b‖ ^ 2 := by
      -- The image bound still differs from `0 ≤ ⟪a, b⟫_ℝ` only by `‖b‖^2`.
      calc
        ⟪(x : E) - (y : E), b⟫_ℝ = ⟪a + b, b⟫_ℝ := by rw [hdecomp]
        _ = ⟪a, b⟫_ℝ + ⟪b, b⟫_ℝ := by rw [inner_add_left]
        _ = ⟪a, b⟫_ℝ + ‖b‖ ^ 2 := by rw [real_inner_self_eq_norm_sq]
    have hsign : ⟪(y : E) - T x, (x : E) - T x⟫_ℝ = -⟪a, b⟫_ℝ := by
      -- The residual condition is the same scalar inequality with the sign flipped.
      calc
        ⟪(y : E) - T x, (x : E) - T x⟫_ℝ = ⟪-b, a⟫_ℝ := by simp [a, b]
        _ = -⟪b, a⟫_ℝ := by rw [inner_neg_left]
        _ = -⟪a, b⟫_ℝ := by rw [real_inner_comm]
    have hInner' : ⟪(y : E) - T x, (x : E) - T x⟫_ℝ ≤ 0 := by
      simpa using hInner x y hy
    -- Reversing the sign change recovers the image bound.
    nlinarith [hInner', hinner, hsign]

/-- The residual inner product condition is equivalent to the squared
displacement bound, by expanding `y - T x = (y - x) + (x - T x)`. -/
lemma residual_iff_displacement
    (T : D → E) :
    ResidualInnerNonpos T ↔
      DisplacementNormSqLeInner T := by
  constructor
  · intro hInner x y hy
    let a : E := (x : E) - T x
    have hsplit : (y : E) - T x = ((y : E) - (x : E)) + a := by
      -- Decompose the difference using the residual.
      dsimp [a]
      abel_nf
    have hrewrite :
        ⟪(y : E) - T x, (x : E) - T x⟫_ℝ =
          ⟪(y : E) - (x : E), a⟫_ℝ + ‖a‖ ^ 2 := by
      -- Expanding the residual condition isolates the displacement norm term.
      calc
        ⟪(y : E) - T x, (x : E) - T x⟫_ℝ = ⟪((y : E) - (x : E)) + a, a⟫_ℝ := by
          rw [hsplit]
        _ = ⟪(y : E) - (x : E), a⟫_ℝ + ⟪a, a⟫_ℝ := by rw [inner_add_left]
        _ = ⟪(y : E) - (x : E), a⟫_ℝ + ‖a‖ ^ 2 := by rw [real_inner_self_eq_norm_sq]
    have hsign : ⟪(y : E) - (x : E), T x - (x : E)⟫_ℝ = -⟪(y : E) - (x : E), a⟫_ℝ := by
      -- The displacement bound uses `T x - x`, which is the negative of `a`.
      calc
        ⟪(y : E) - (x : E), T x - (x : E)⟫_ℝ = ⟪(y : E) - (x : E), -a⟫_ℝ := by
          simp [a]
        _ = -⟪(y : E) - (x : E), a⟫_ℝ := by rw [inner_neg_right]
    have hInner' : ⟪(y : E) - T x, (x : E) - T x⟫_ℝ ≤ 0 := by
      simpa using hInner x y hy
    have ha : ‖a‖ ^ 2 ≤ ⟪(y : E) - (x : E), T x - (x : E)⟫_ℝ := by
      -- Rearrange the expanded residual condition to bound the squared norm of `a`.
      nlinarith [hInner', hrewrite, hsign]
    simpa [a, norm_sub_rev] using ha
  · intro hDisp x y hy
    let a : E := (x : E) - T x
    have hsplit : (y : E) - T x = ((y : E) - (x : E)) + a := by
      -- Use the same decomposition as in the forward direction.
      dsimp [a]
      abel_nf
    have hrewrite :
        ⟪(y : E) - T x, (x : E) - T x⟫_ℝ =
          ⟪(y : E) - (x : E), a⟫_ℝ + ‖a‖ ^ 2 := by
      -- Expanding the residual condition isolates the same displacement norm term.
      calc
        ⟪(y : E) - T x, (x : E) - T x⟫_ℝ = ⟪((y : E) - (x : E)) + a, a⟫_ℝ := by
          rw [hsplit]
        _ = ⟪(y : E) - (x : E), a⟫_ℝ + ⟪a, a⟫_ℝ := by rw [inner_add_left]
        _ = ⟪(y : E) - (x : E), a⟫_ℝ + ‖a‖ ^ 2 := by rw [real_inner_self_eq_norm_sq]
    have hsign : ⟪(y : E) - (x : E), T x - (x : E)⟫_ℝ = -⟪(y : E) - (x : E), a⟫_ℝ := by
      -- Express the displacement inner product using the negative of `a`.
      calc
        ⟪(y : E) - (x : E), T x - (x : E)⟫_ℝ = ⟪(y : E) - (x : E), -a⟫_ℝ := by
          simp [a]
        _ = -⟪(y : E) - (x : E), a⟫_ℝ := by rw [inner_neg_right]
    have ha : ‖a‖ ^ 2 ≤ ⟪(y : E) - (x : E), T x - (x : E)⟫_ℝ := by
      simpa [a, norm_sub_rev] using hDisp x y hy
    -- Reversing the rearrangement recovers the residual condition.
    nlinarith [ha, hrewrite, hsign]

/-- The reflected map is quasinonexpansive exactly when the image norm bound
holds at every fixed point. Centering the reflection at a fixed point gives
`2 • (T x - y) - (x - y)`, whose squared norm gives the bound. -/
lemma reflection_iff_image
    (T : D → E) :
    IsQuasinonexpansiveOn (reflectedMap D T) ↔
      ImageNormSqLeInner T := by
  constructor
  · intro hRef x y hy
    let u : E := (x : E) - (y : E)
    let v : E := T x - (y : E)
    have hyRef : reflectedMap D T y = (y : E) :=
      (reflectedMap_fixed_iff T).2 hy
    have hreflect : reflectedMap D T x - (y : E) = (2 : ℝ) • v - u := by
      -- Center the reflected map at the fixed point `y`.
      simp only [reflectedMap, u, v, two_smul]
      abel_nf
    have hnorm : ‖(2 : ℝ) • v - u‖ ≤ ‖u‖ := by
      rw [← hreflect]
      exact hRef x y hyRef
    have hsq : ‖(2 : ℝ) • v - u‖ ^ 2 ≤ ‖u‖ ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2 hnorm
    have hgap :
        ‖u‖ ^ 2 - ‖(2 : ℝ) • v - u‖ ^ 2 = 4 * (⟪u, v⟫_ℝ - ‖v‖ ^ 2) := by
      -- The reflected norm gap is exactly four times the slack in the image bound.
      simpa using
        InnerProductSpace.norm_sq_sub_norm_sq_reflection_eq_four_mul_inner_sub_norm_sq u v
    have huv : ‖v‖ ^ 2 ≤ ⟪u, v⟫_ℝ := by
      -- The nonexpansive estimate is exactly nonnegativity of the reflected norm gap.
      nlinarith [hsq, hgap]
    simpa [u, v] using huv
  · intro hTx x y hy
    let u : E := (x : E) - (y : E)
    let v : E := T x - (y : E)
    have hyT : T y = (y : E) :=
      (reflectedMap_fixed_iff T).1 hy
    have hreflect : reflectedMap D T x - (y : E) = (2 : ℝ) • v - u := by
      -- Center the reflected map at the same fixed point `y`.
      simp only [reflectedMap, u, v, two_smul]
      abel_nf
    have huv : ‖v‖ ^ 2 ≤ ⟪u, v⟫_ℝ := by
      simpa [u, v] using hTx x y hyT
    have hgap :
        ‖u‖ ^ 2 - ‖(2 : ℝ) • v - u‖ ^ 2 = 4 * (⟪u, v⟫_ℝ - ‖v‖ ^ 2) := by
      -- The same reflected norm identity converts the image bound back into the norm gap.
      simpa using
        InnerProductSpace.norm_sq_sub_norm_sq_reflection_eq_four_mul_inner_sub_norm_sq u v
    have hsq : ‖(2 : ℝ) • v - u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
      -- The image bound makes the reflected norm gap nonnegative.
      nlinarith [huv, hgap]
    have hnorm : ‖(2 : ℝ) • v - u‖ ≤ ‖u‖ :=
      (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq
    change ‖reflectedMap D T x - (y : E)‖ ≤ ‖u‖
    rw [hreflect]
    exact hnorm

/-- For a map `T : D → E` into a real inner product space, firm quasinonexpansiveness,
quasinonexpansiveness of the reflected map `2T - Id`, and the three fixed-point inequalities for
the image norm, residual inner product, and displacement are equivalent. -/
theorem firmly_tfae (T : D → E) :
    [ IsFirmlyQuasinonexpansiveOn T,
      IsQuasinonexpansiveOn (reflectedMap D T),
      ImageNormSqLeInner T,
      ResidualInnerNonpos T,
      DisplacementNormSqLeInner T ].TFAE := by
  tfae_have 1 ↔ 3 := by
    -- Expand `x - y = (x - T x) + (T x - y)` to obtain the image bound.
    exact firmly_iff_image T
  tfae_have 3 ↔ 4 := by
    -- Negate the cross term to obtain the residual condition.
    exact image_iff_residual T
  tfae_have 4 ↔ 5 := by
    -- Expand `y - T x = (y - x) + (x - T x)` to isolate the squared displacement.
    exact residual_iff_displacement T
  tfae_have 2 ↔ 3 := by
    -- The reflection norm identity gives the image bound.
    exact reflection_iff_image T
  tfae_finish

end SubtypeQuasinonexpansiveness

section

universe u

open Set

/-- The restricted fixed points of an ambient self-map are exactly its fixed points in `D`. -/
private lemma image_fixedPointsWithin_restrict_eq_fixedPointSetOn
    {H : Type u} {D : Set H} {T : H → H} :
    Subtype.val '' fixedPointsWithin (fun x : D ↦ T x) = fixedPointSetOn D T := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact mem_fixedPointSetOn_iff.mpr ⟨y.2, mem_fixedPointsWithin_iff _ |>.mp hy⟩
  · intro hx
    rcases mem_fixedPointSetOn_iff.mp hx with ⟨hxD, hfix⟩
    exact ⟨⟨x, hxD⟩, mem_fixedPointsWithin_iff _ |>.mpr hfix, rfl⟩

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Subtracting a line-map point from `u` gives the corresponding affine combination
of the endpoint residuals. -/
private lemma sub_lineMap_eq_affine_combination_sub (u x y : H) (α : ℝ) :
    u - AffineMap.lineMap x y α = α • (u - y) + (1 - α) • (u - x) := by
  -- Rewrite the difference as a difference of two line maps with the same parameter.
  calc
    u - AffineMap.lineMap x y α = AffineMap.lineMap u u α - AffineMap.lineMap x y α := by
      rw [AffineMap.lineMap_same_apply]
    _ = AffineMap.lineMap (u - x) (u - y) α := by
      simpa using AffineMap.lineMap_vsub_lineMap u u x y α
    _ = α • (u - y) + (1 - α) • (u - x) := by
      -- The vector-valued line map is the usual affine combination of its endpoints.
      simpa [add_comm, add_left_comm, add_assoc] using
        (AffineMap.lineMap_apply_module (u - x) (u - y) α)

/-- The squared residual to a line-map point plus the weighted squared distance
between the endpoints equals the affine combination of the squared endpoint residuals. -/
private lemma norm_sq_sub_lineMap_add_weighted_norm_sub_sq (u x y : H) (α : ℝ) :
    ‖u - AffineMap.lineMap x y α‖ ^ 2 + α * (1 - α) * ‖x - y‖ ^ 2 =
      α * ‖u - y‖ ^ 2 + (1 - α) * ‖u - x‖ ^ 2 := by
  have hxy : (u - y) - (u - x) = x - y := by
    abel_nf
  have hres :=
    InnerProductSpace.norm_sq_affine_combination (u - y) (u - x) α
  rw [hxy] at hres
  rw [sub_lineMap_eq_affine_combination_sub]
  simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using hres

/-- For a quasinonexpansive map on a convex domain, the squared residual at a point of
the segment joining two fixed points is nonpositive. -/
private lemma lineMap_residual_sq_le_zero_of_isQuasinonexpansiveOn
    {D : Set H} (hD_convex : Convex ℝ D) {T : D → H}
    (hT : IsQuasinonexpansiveOn T) {x y : D}
    (hx : x ∈ fixedPointsWithin T) (hy : y ∈ fixedPointsWithin T)
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    let z : D := ⟨AffineMap.lineMap (x : H) y α, hD_convex.lineMap_mem x.2 y.2 hα⟩
    ‖T z - z‖ ^ 2 ≤ 0 := by
  let z : D := ⟨AffineMap.lineMap (x : H) y α, hD_convex.lineMap_mem x.2 y.2 hα⟩
  change ‖T z - z‖ ^ 2 ≤ 0
  have hxfix : T x = (x : H) := mem_fixedPointsWithin_iff T |>.mp hx
  have hyfix : T y = (y : H) := mem_fixedPointsWithin_iff T |>.mp hy
  have hTx_sq : ‖T z - x‖ ^ 2 ≤ ‖(z : H) - x‖ ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2 (hT z x hxfix)
  have hTy_sq : ‖T z - y‖ ^ 2 ≤ ‖(z : H) - y‖ ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2 (hT z y hyfix)
  have hcompare :
      ‖T z - z‖ ^ 2 + α * (1 - α) * ‖(x : H) - y‖ ^ 2 ≤
        α * ‖(z : H) - y‖ ^ 2 + (1 - α) * ‖(z : H) - x‖ ^ 2 := by
    rw [show ‖T z - z‖ ^ 2 + α * (1 - α) * ‖(x : H) - y‖ ^ 2 =
        α * ‖T z - y‖ ^ 2 + (1 - α) * ‖T z - x‖ ^ 2 by
        simpa [z] using norm_sq_sub_lineMap_add_weighted_norm_sub_sq (T z) (x : H) y α]
    exact add_le_add
      (mul_le_mul_of_nonneg_left hTy_sq hα.1)
      (mul_le_mul_of_nonneg_left hTx_sq (sub_nonneg.mpr hα.2))
  have hzero :
      α * ‖(z : H) - y‖ ^ 2 + (1 - α) * ‖(z : H) - x‖ ^ 2 =
        α * (1 - α) * ‖(x : H) - y‖ ^ 2 := by
    have hz_eq := norm_sq_sub_lineMap_add_weighted_norm_sub_sq (z : H) (x : H) y α
    simpa [z] using hz_eq.symm
  rw [hzero] at hcompare
  exact le_of_add_le_add_right (by simpa only [zero_add] using hcompare)

/-- Every point of the segment joining two fixed points of a quasinonexpansive map
on a convex domain is also fixed. -/
private lemma lineMap_mem_fixedPointsWithin_of_isQuasinonexpansiveOn
    {D : Set H} (hD_convex : Convex ℝ D) {T : D → H}
    (hT : IsQuasinonexpansiveOn T) {x y : D}
    (hx : x ∈ fixedPointsWithin T) (hy : y ∈ fixedPointsWithin T)
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    (⟨AffineMap.lineMap (x : H) y α, hD_convex.lineMap_mem x.2 y.2 hα⟩ : D) ∈
      fixedPointsWithin T := by
  let z : D := ⟨AffineMap.lineMap (x : H) y α, hD_convex.lineMap_mem x.2 y.2 hα⟩
  have hsq : ‖T z - z‖ ^ 2 ≤ 0 := by
    simpa [z] using
      lineMap_residual_sq_le_zero_of_isQuasinonexpansiveOn hD_convex hT hx hy hα
  have hsq_eq : ‖T z - z‖ ^ 2 = 0 := le_antisymm hsq (sq_nonneg _)
  have hnorm_eq : ‖T z - z‖ = 0 := sq_eq_zero_iff.mp hsq_eq
  exact mem_fixedPointsWithin_iff T |>.mpr <| sub_eq_zero.mp (norm_eq_zero.mp hnorm_eq)

/-- The ambient image of the fixed-point set of a quasinonexpansive map `T : D → H` on a
convex domain `D` in a real inner product space is convex. At each point of a segment
between fixed points, the endpoint distance bounds and the squared-norm identity for
affine combinations force the residual to vanish. -/
theorem IsQuasinonexpansiveOn.convex_image_fixedPointsWithin
    {D : Set H} (hD_convex : Convex ℝ D) {T : D → H}
    (hT : IsQuasinonexpansiveOn T) :
    Convex ℝ (Subtype.val '' fixedPointsWithin T : Set H) := by
  rw [convex_iff_add_mem]
  intro x hx y hy a b ha hb hab
  rcases hx with ⟨x', hx', rfl⟩
  rcases hy with ⟨y', hy', rfl⟩
  have hb_one : b ≤ (1 : ℝ) := by
    linarith
  let z : D := ⟨AffineMap.lineMap (x' : H) y' b, hD_convex.lineMap_mem x'.2 y'.2 ⟨hb, hb_one⟩⟩
  have hz : z ∈ fixedPointsWithin T := by
    simpa [z] using
      lineMap_mem_fixedPointsWithin_of_isQuasinonexpansiveOn hD_convex hT hx' hy' ⟨hb, hb_one⟩
  refine ⟨z, hz, ?_⟩
  have ha_eq : a = 1 - b := by
    linarith
  rw [ha_eq]
  simp [z, AffineMap.lineMap_apply_module, add_comm]

/-- If `D` is a nonempty convex subset of a real inner product space and `T`
is quasinonexpansive on `D`, then the fixed points of `T` in `D` form a convex set. -/
theorem QuasinonexpansiveOn.convex_fixedPointSetOn
    {D : Set H} (hD : D.Nonempty) (hD_convex : Convex ℝ D) {T : H → H}
    (hT : QuasinonexpansiveOn D T) :
    Convex ℝ (fixedPointSetOn D T) := by
  clear hD
  have hRestricted : IsQuasinonexpansiveOn (fun x : D ↦ T x) := hT
  rw [← image_fixedPointsWithin_restrict_eq_fixedPointSetOn]
  exact IsQuasinonexpansiveOn.convex_image_fixedPointsWithin hD_convex hRestricted

open scoped InnerProductSpace

variable {D : Set H} {T : H → H}

/-- A residual half-space inequality is equivalent to a comparison of squared distances. -/
private lemma inner_sub_image_le_half_residual_sq_iff_norm_image_sub_sq_le (x y z : H) :
    ⟪z - y, x - y⟫_ℝ ≤ (1 / 2 : ℝ) * ‖y - x‖ ^ 2 ↔ ‖y - z‖ ^ 2 ≤ ‖x - z‖ ^ 2 := by
  let a : H := y - z
  let b : H := x - z
  have hxy : x - y = b - a := by
    simp [a, b, sub_eq_add_neg, add_assoc, add_left_comm, add_comm]
  have hyx : y - x = a - b := by
    simp [a, b, sub_eq_add_neg, add_assoc, add_left_comm, add_comm]
  -- Rewrite the displayed inequality in terms of the canonical residual vectors `a` and `b`.
  have hinner :
      ⟪z - y, x - y⟫_ℝ = ‖a‖ ^ 2 - ⟪a, b⟫_ℝ := by
    rw [show z - y = -a by simp [a], hxy, inner_neg_left, inner_sub_right,
      real_inner_self_eq_norm_sq]
    ring
  have hnorm :
      ‖y - x‖ ^ 2 = ‖a‖ ^ 2 - 2 * ⟪a, b⟫_ℝ + ‖b‖ ^ 2 := by
    rw [hyx]
    simpa using norm_sub_sq_real a b
  have hyz : ‖y - z‖ ^ 2 = ‖a‖ ^ 2 := by
    simp [a]
  have hxz : ‖x - z‖ ^ 2 = ‖b‖ ^ 2 := by
    simp [b]
  constructor <;> intro h
  · -- After the quadratic expansions, the half-space inequality rearranges to the norm bound.
    nlinarith [h, hinner, hnorm, hyz, hxz]
  · -- The converse direction is the same real-algebra calculation in reverse.
    nlinarith [h, hinner, hnorm, hyz, hxz]

/-- Intersecting a residual half-space with a closed domain `D` gives a closed set. -/
private lemma halfspace_section_isClosed (hD_closed : IsClosed D) (x : H) :
    IsClosed
      {y : H | y ∈ D ∧ ⟪y - T x, x - T x⟫_ℝ ≤ (1 / 2 : ℝ) * ‖T x - x‖ ^ 2} := by
  -- The defining scalar functional is continuous, so its sublevel set is closed.
  have hcont : Continuous fun y : H ↦ ⟪y - T x, x - T x⟫_ℝ := by
    exact (continuous_id.sub continuous_const).inner continuous_const
  simpa [ofPred_and] using
    hD_closed.inter (isClosed_le hcont continuous_const)

-- Proof sketch: for `y ∈ D ∩ Function.fixedPoints T`, use quasinonexpansiveness and expand
-- `‖x - y‖^2 - ‖T x - y‖^2` to obtain the half-space inequality for every `x ∈ D`; conversely,
-- if `y` lies in every such half-space, substitute `x = y` and use `y ∈ D` to force `T y = y`.
/-- If `D` is nonempty and `T` is quasinonexpansive on `D`, then the fixed
point set of `T` in `D` is the intersection, over `x ∈ D`, of the half-spaces
`{y ∈ D | ⟪y - T x, x - T x⟫_ℝ ≤ (1 / 2) ‖T x - x‖^2}`. -/
theorem QuasinonexpansiveOn.fixedPointSetOn_eq_iInter_halfspaces
    (hD : D.Nonempty) (hT : QuasinonexpansiveOn D T) :
    fixedPointSetOn D T =
      ⋂ x ∈ D, {y : H | y ∈ D ∧ ⟪y - T x, x - T x⟫_ℝ ≤ (1 / 2 : ℝ) * ‖T x - x‖ ^ 2} := by
  rw [quasinonexpansiveOn_iff] at hT
  ext y
  constructor
  · intro hy
    rcases mem_fixedPointSetOn_iff.mp hy with ⟨hyD, _⟩
    refine Set.mem_iInter.2 fun x ↦ Set.mem_iInter.2 fun hx ↦ ?_
    refine ⟨hyD, ?_⟩
    -- Square the quasinonexpansive estimate and rewrite it via the quadratic helper.
    have hsq : ‖T x - y‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
      have hle : ‖T x - y‖ ≤ ‖x - y‖ := hT x hx y hy
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2 hle
    exact
      (inner_sub_image_le_half_residual_sq_iff_norm_image_sub_sq_le x (T x) y).2 hsq
  · intro hy
    rcases hD with ⟨x0, hx0⟩
    have hyD : y ∈ D := by
      exact (Set.mem_iInter.1 (Set.mem_iInter.1 hy x0) hx0).1
    have hySection :
        ⟪y - T y, y - T y⟫_ℝ ≤ (1 / 2 : ℝ) * ‖T y - y‖ ^ 2 := by
      exact (Set.mem_iInter.1 (Set.mem_iInter.1 hy y) hyD).2
    -- Evaluating the section condition at `x = y` forces the residual norm to vanish.
    have hsq : ‖T y - y‖ ^ 2 ≤ ‖y - y‖ ^ 2 := by
      exact
        (inner_sub_image_le_half_residual_sq_iff_norm_image_sub_sq_le y (T y) y).1 hySection
    have hsq' : ‖T y - y‖ ^ 2 ≤ 0 := by
      simpa using hsq
    have hzero : ‖T y - y‖ = 0 := by
      nlinarith [sq_nonneg ‖T y - y‖, hsq']
    have hfix : T y = y := by
      exact sub_eq_zero.mp (norm_eq_zero.mp hzero)
    exact mem_fixedPointSetOn_iff.mpr ⟨hyD, hfix⟩

/-- The map `x ↦ 2 • T x - x` and `T` have the same fixed points in `D`. -/
private lemma fixedPointSetOn_reflected_eq (D : Set H) (T : H → H) :
    fixedPointSetOn D (fun x ↦ (2 : ℝ) • T x - x) = fixedPointSetOn D T := by
  ext y
  simp only [mem_fixedPointSetOn_iff]
  exact and_congr_right fun hyD ↦
    SubtypeQuasinonexpansiveness.reflectedMap_fixed_iff (fun x : D ↦ T x)
      (y := ⟨y, hyD⟩)

/-- If `T` is firmly quasinonexpansive on `D`, its reflection `x ↦ 2 • T x - x` is
quasinonexpansive on `D`. -/
private lemma reflected_map_quasinonexpansiveOn (D : Set H) (T : H → H)
    (hT : FirmlyQuasinonexpansiveOn D T) :
    QuasinonexpansiveOn D (fun x ↦ (2 : ℝ) • T x - x) := by
  exact (SubtypeQuasinonexpansiveness.reflection_iff_image (fun x : D ↦ T x)).mpr
    ((SubtypeQuasinonexpansiveness.firmly_iff_image (fun x : D ↦ T x)).mp hT)

/-- The residual half-space inequality for the reflection of `T` at `x` is equivalent to
nonpositivity of `⟪y - T x, x - T x⟫_ℝ`. -/
private lemma reflected_halfspace_iff_inner_nonpos (T : H → H) (x y : H) :
    ⟪y - ((2 : ℝ) • T x - x), x - ((2 : ℝ) • T x - x)⟫_ℝ
        ≤ (1 / 2 : ℝ) * ‖((2 : ℝ) • T x - x) - x‖ ^ 2 ↔
      ⟪y - T x, x - T x⟫_ℝ ≤ 0 := by
  let z : H := x - T x
  have hxR : x - ((2 : ℝ) • T x - x) = (2 : ℝ) • z := by
    simp only [z, two_smul]
    abel
  have hyR : y - ((2 : ℝ) • T x - x) = (y - T x) + z := by
    simp only [z, two_smul]
    abel
  have hRx : ((2 : ℝ) • T x - x) - x = (-2 : ℝ) • z := by
    simp only [z, neg_smul, two_smul]
    abel
  rw [hyR, hxR, hRx]
  simp only [inner_add_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
  rw [norm_smul]
  simp only [Real.norm_eq_abs, abs_neg, abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)]
  ring_nf
  constructor
  · intro h
    nlinarith [sq_nonneg ‖z‖]
  · intro h
    nlinarith [sq_nonneg ‖z‖]

/-- If `D` is a nonempty subset of a real inner product space and `T` is firmly
quasinonexpansive on `D`, then the fixed points of `T` in `D` are exactly the intersection
of the half-spaces `{y ∈ D | ⟪y - T x, x - T x⟫_ℝ ≤ 0}` over all `x ∈ D`. -/
theorem FirmlyQuasinonexpansiveOn.fixedPointSetOn_eq_iInter_halfspaces
    (hD : D.Nonempty) (hT : FirmlyQuasinonexpansiveOn D T) :
    fixedPointSetOn D T =
      ⋂ x ∈ D, {y : H | y ∈ D ∧ ⟪y - T x, x - T x⟫_ℝ ≤ 0} := by
  let R : H → H := fun x ↦ (2 : ℝ) • T x - x
  have hRqne : QuasinonexpansiveOn D R := by
    simpa [R] using reflected_map_quasinonexpansiveOn D T hT
  have hR :
      fixedPointSetOn D R =
        ⋂ x ∈ D, {y : H | y ∈ D ∧ ⟪y - R x, x - R x⟫_ℝ ≤ (1 / 2 : ℝ) * ‖R x - x‖ ^ 2} := by
    exact QuasinonexpansiveOn.fixedPointSetOn_eq_iInter_halfspaces hD hRqne
  have hHalf :
      (⋂ x ∈ D, {y : H | y ∈ D ∧ ⟪y - R x, x - R x⟫_ℝ ≤ (1 / 2 : ℝ) * ‖R x - x‖ ^ 2}) =
        ⋂ x ∈ D, {y : H | y ∈ D ∧ ⟪y - T x, x - T x⟫_ℝ ≤ 0} := by
    ext y
    simp only [mem_iInter, mem_ofPred_eq]
    constructor
    · intro hy x hx
      exact ⟨(hy x hx).1, (reflected_halfspace_iff_inner_nonpos T x y).mp (hy x hx).2⟩
    · intro hy x hx
      exact ⟨(hy x hx).1, (reflected_halfspace_iff_inner_nonpos T x y).mpr (hy x hx).2⟩
  calc
    fixedPointSetOn D T = fixedPointSetOn D R := (fixedPointSetOn_reflected_eq D T).symm
    _ = ⋂ x ∈ D, {y : H | y ∈ D ∧ ⟪y - R x, x - R x⟫_ℝ ≤ (1 / 2 : ℝ) * ‖R x - x‖ ^ 2} := hR
    _ = ⋂ x ∈ D, {y : H | y ∈ D ∧ ⟪y - T x, x - T x⟫_ℝ ≤ 0} := hHalf


-- Proof sketch: rewrite `fixedPointSetOn D T` as the residual half-space intersection. Each half-space is cut out by a continuous affine functional,
-- and intersections of closed sets remain closed.
/-- If `T` is quasinonexpansive on a closed convex set `D`, then its fixed
point set in `D` is closed and convex. -/
theorem QuasinonexpansiveOn.isClosed_and_convex_fixedPointSetOn
    (hT : QuasinonexpansiveOn D T)
    (hD_closed : IsClosed D) (hD_convex : Convex ℝ D) :
    IsClosed (fixedPointSetOn D T) ∧ Convex ℝ (fixedPointSetOn D T) := by
  constructor
  · by_cases hDn : D.Nonempty
    · rw [QuasinonexpansiveOn.fixedPointSetOn_eq_iInter_halfspaces hDn hT]
      exact isClosed_iInter fun x ↦
        isClosed_iInter fun hx ↦ halfspace_section_isClosed hD_closed x
    · have hD_empty : D = ∅ := Set.not_nonempty_iff_eq_empty.mp hDn
      simp [hD_empty, fixedPointSetOn]
  · by_cases hDn : D.Nonempty
    · exact QuasinonexpansiveOn.convex_fixedPointSetOn hDn hD_convex hT
    · have hD_empty : D = ∅ := Set.not_nonempty_iff_eq_empty.mp hDn
      simpa [hD_empty, fixedPointSetOn] using (convex_empty : Convex ℝ (∅ : Set H))

/-- If `T` is 1-Lipschitz on a nonempty closed convex subset `D` of a real inner product
space, then its fixed point set in `D` is closed and convex. -/
theorem LipschitzOnWith.isClosed_and_convex_fixedPointSetOn
    {D : Set H} (_hD_nonempty : D.Nonempty) (hD_closed : IsClosed D) (hD_convex : Convex ℝ D)
    {T : H → H} (hT : LipschitzOnWith 1 T D) :
    IsClosed (fixedPointSetOn D T) ∧ Convex ℝ (fixedPointSetOn D T) :=
  QuasinonexpansiveOn.isClosed_and_convex_fixedPointSetOn
    hT.quasinonexpansiveOn hD_closed hD_convex

end

section

open scoped BigOperators InnerProductSpace

universe u v

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {D : Set H} {I : Type v} [Fintype I]

/-- For a quasinonexpansive map `S` and a fixed point `y`, twice the inner product of
the residual `S x - x` with `x - y` is bounded above by the negative squared residual norm. -/
private lemma quasinonexpansive_residual_inner_nonpos {S : D → H} (hS : IsQuasinonexpansiveOn S)
    (x y : D) (hy : S y = (y : H)) :
    2 * ⟪S x - (x : H), (x : H) - (y : H)⟫_ℝ ≤ - ‖S x - (x : H)‖ ^ 2 := by
  -- First square the quasinonexpansive estimate relative to the fixed point `y`.
  have hsq : ‖S x - (y : H)‖ ^ 2 ≤ ‖(x : H) - y‖ ^ 2 := by
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2 (hS x y hy)
  -- Then expand the residual square and isolate the inner-product term.
  have hexpand :
      ‖S x - (x : H)‖ ^ 2 =
        ‖S x - (y : H)‖ ^ 2 - 2 * ⟪S x - (y : H), (x : H) - (y : H)⟫_ℝ +
          ‖(x : H) - y‖ ^ 2 := by
    rw [← norm_sub_sq_real]
    congr 2
    abel
  have hinner :
      ⟪S x - (y : H), (x : H) - (y : H)⟫_ℝ =
        ⟪S x - (x : H), (x : H) - (y : H)⟫_ℝ + ‖(x : H) - y‖ ^ 2 := by
    calc
      ⟪S x - (y : H), (x : H) - (y : H)⟫_ℝ =
          ⟪(S x - (x : H)) + ((x : H) - (y : H)), (x : H) - (y : H)⟫_ℝ := by
            congr 1
            abel
      _ = ⟪S x - (x : H), (x : H) - (y : H)⟫_ℝ +
            ⟪(x : H) - (y : H), (x : H) - (y : H)⟫_ℝ := by
            rw [inner_add_left]
      _ = ⟪S x - (x : H), (x : H) - (y : H)⟫_ℝ + ‖(x : H) - y‖ ^ 2 := by
            rw [real_inner_self_eq_norm_sq]
  nlinarith [hsq, hexpand, hinner]

/-- At a fixed point `x` of a finite weighted average with weights summing to one,
the weighted sum of the residual vectors `T i x - x` is zero. -/
private lemma weighted_residual_eq_zero_of_mem_fixedPointsWithin (ω : I → ℝ) (T : I → D → H)
    (hω_sum : ∑ i, ω i = 1) {x : D}
    (hx : x ∈ fixedPointsWithin (fun z : D ↦ ∑ i, ω i • T i z)) :
    ∑ i, ω i • (T i x - (x : H)) = 0 := by
  classical
  -- Rewrite the fixed-point equation of the average into the corresponding residual identity.
  have hfix : (∑ i, ω i • T i x) = (x : H) := (mem_fixedPointsWithin_iff _).mp hx
  calc
    ∑ i, ω i • (T i x - (x : H)) = (∑ i, ω i • T i x) - (∑ i, ω i) • (x : H) := by
      calc
        ∑ i, ω i • (T i x - (x : H)) = ∑ i, (ω i • T i x - ω i • (x : H)) := by
          refine Finset.sum_congr rfl ?_
          intro i hi
          rw [smul_sub]
        _ = (∑ i, ω i • T i x) - ∑ i, ω i • (x : H) := by
          rw [Finset.sum_sub_distrib]
        _ = (∑ i, ω i • T i x) - (∑ i, ω i) • (x : H) := by
          rw [Finset.sum_smul]
    _ = (x : H) - (1 : ℝ) • (x : H) := by
      rw [hfix, hω_sum]
    _ = 0 := by
      simp

-- Proof sketch: the inclusion from right to left is immediate since every common fixed point is
-- fixed by the weighted average when the weights sum to `1`. For the reverse inclusion, choose a
-- common fixed point `y`, apply quasinonexpansiveness of each `T i` relative to `y`, expand the
-- polarization identity for `T i x - x` against `x - y`, sum with the positive weights `ω i`, and
-- use `∑ i, ω i = 1` to force each residual `T i x - x` to vanish.
/-- The fixed points in `D` of the finite weighted average
`x ↦ ∑ i, ω i • T i x` of quasinonexpansive maps are exactly the common fixed points of the
family, provided the weights are positive, sum to `1`, and the family has a common fixed point. -/
theorem fixedPointsWithin_weightedAverage_eq_iInter
    (ω : I → ℝ) (T : I → D → H) (hT : ∀ i, IsQuasinonexpansiveOn (T i))
    (hFix : (⋂ i, fixedPointsWithin (T i)).Nonempty) (hω_pos : ∀ i, 0 < ω i)
    (hω_sum : ∑ i, ω i = 1) :
    fixedPointsWithin (fun x : D ↦ ∑ i, ω i • T i x) = ⋂ i, fixedPointsWithin (T i) := by
  classical
  ext x
  constructor
  · intro hx
    rcases hFix with ⟨y, hy⟩
    have hyi : ∀ i, T i y = (y : H) := by
      intro i
      exact (mem_fixedPointsWithin_iff _).mp ((Set.mem_iInter.mp hy) i)
    -- A fixed point of the average makes the weighted residual sum vanish.
    have hres0 : ∑ i, ω i • (T i x - (x : H)) = 0 :=
      weighted_residual_eq_zero_of_mem_fixedPointsWithin ω T hω_sum hx
    have hsum_inner_eq_zero :
        ∑ i, ω i * ⟪T i x - (x : H), (x : H) - (y : H)⟫_ℝ = 0 := by
      have hinner0 :
          ⟪∑ i, ω i • (T i x - (x : H)), (x : H) - (y : H)⟫_ℝ = 0 := by
        rw [hres0, inner_zero_left]
      rw [sum_inner] at hinner0
      simpa [real_inner_smul_left] using hinner0
    -- Sum the pointwise residual inequalities against the positive weights.
    have hsum_sq_nonpos : ∑ i, ω i * ‖T i x - (x : H)‖ ^ 2 ≤ 0 := by
      have hpointwise :
          ∀ i, 2 * (ω i * ⟪T i x - (x : H), (x : H) - (y : H)⟫_ℝ) ≤
            -(ω i * ‖T i x - (x : H)‖ ^ 2) := by
        intro i
        have hi := quasinonexpansive_residual_inner_nonpos (hT i) x y (hyi i)
        simpa only [mul_neg, mul_left_comm (ω i) 2] using
          mul_le_mul_of_nonneg_left hi (hω_pos i).le
      have hsum_le :
          ∑ i, 2 * (ω i * ⟪T i x - (x : H), (x : H) - (y : H)⟫_ℝ) ≤
            ∑ i, -(ω i * ‖T i x - (x : H)‖ ^ 2) := by
        exact Finset.sum_le_sum fun i hi ↦ hpointwise i
      have hleft_zero :
          ∑ i, 2 * (ω i * ⟪T i x - (x : H), (x : H) - (y : H)⟫_ℝ) = 0 := by
        rw [← Finset.mul_sum, hsum_inner_eq_zero]
        ring
      have hright :
          ∑ i, -(ω i * ‖T i x - (x : H)‖ ^ 2) = - ∑ i, ω i * ‖T i x - (x : H)‖ ^ 2 := by
        rw [Finset.sum_neg_distrib]
      rw [hright] at hsum_le
      nlinarith [hsum_le, hleft_zero]
    -- Nonnegativity forces each weighted square to vanish, hence every residual is zero.
    have hsum_sq_nonneg : 0 ≤ ∑ i, ω i * ‖T i x - (x : H)‖ ^ 2 := by
      exact Finset.sum_nonneg fun i hi ↦ mul_nonneg (hω_pos i).le (sq_nonneg _)
    have hsum_sq_eq_zero : ∑ i, ω i * ‖T i x - (x : H)‖ ^ 2 = 0 := by
      linarith
    rw [Set.mem_iInter]
    intro i
    rw [mem_fixedPointsWithin_iff]
    have hterm_zero : ω i * ‖T i x - (x : H)‖ ^ 2 = 0 := by
      exact (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ)
        (fun j _ ↦ mul_nonneg (hω_pos j).le (sq_nonneg ‖T j x - (x : H)‖))).1
        hsum_sq_eq_zero i (Finset.mem_univ i)
    have hnorm_sq_zero : ‖T i x - (x : H)‖ ^ 2 = 0 := by
      exact (mul_eq_zero.mp hterm_zero).resolve_left (ne_of_gt (hω_pos i))
    have hnorm_zero : ‖T i x - (x : H)‖ = 0 := sq_eq_zero_iff.mp hnorm_sq_zero
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm_zero)
  · intro hx
    -- Every common fixed point is fixed by the weighted average because the weights sum to `1`.
    rw [Set.mem_iInter] at hx
    rw [mem_fixedPointsWithin_iff]
    calc
      ∑ i, ω i • T i x = ∑ i, ω i • (x : H) := by
        refine Finset.sum_congr rfl ?_
        intro i hi
        exact congrArg (fun z : H ↦ ω i • z) ((mem_fixedPointsWithin_iff _).mp (hx i))
      _ = (∑ i, ω i) • (x : H) := by
        rw [Finset.sum_smul]
      _ = (x : H) := by
        simp [hω_sum]

end
