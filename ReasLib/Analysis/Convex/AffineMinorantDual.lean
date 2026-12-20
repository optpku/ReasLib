/-
Project repository: https://github.com/optpku/ReasLib
-/

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import ReasLib.Analysis.Calculus.Gradient.Quadratic
public import ReasLib.Analysis.Calculus.Gradient.Comp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Dual objective of finite affine minorants

A finite family of affine minorants is given by row vectors, base points, and values at the
base points. Euclidean weights determine a weighted affine function. Adding half the squared
norm gives a minimand whose infimum is a real-valued quadratic in the weights.
-/

public section

noncomputable section

open scoped BigOperators InnerProduct

namespace AffineMinorantDual

universe u v

variable {ι : Type v} [Fintype ι]
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The offset vector `b` with coordinates `bⱼ = ⟪gⱼ, xⱼ⟫ - fⱼ`. -/
@[expose] def offset (g points : ι → E) (f : ι → ℝ) : EuclideanSpace ℝ ι :=
  (EuclideanSpace.equiv ι ℝ).symm fun j ↦ inner ℝ (g j) (points j) - f j

/-- The synthesis operator `Aᵀ : EuclideanSpace ℝ ι →L[ℝ] E` with
`Aᵀ u = ∑ⱼ uⱼ gⱼ`. -/
@[expose] def synthesisMap (g : ι → E) : EuclideanSpace ℝ ι →L[ℝ] E :=
  ∑ j : ι, (EuclideanSpace.proj j).smulRight (g j)

/-- The row operator `A` is the Hilbert adjoint of the synthesis operator `Aᵀ`. -/
@[expose] def rowMap (g : ι → E) : E →L[ℝ] EuclideanSpace ℝ ι :=
  (synthesisMap g)†

omit [Fintype ι] [FiniteDimensional ℝ E] in
/-- Each coordinate of the offset is the row inner product at its base point minus its value. -/
theorem offset_apply (g points : ι → E) (f : ι → ℝ) (j : ι) :
    offset g points f j = inner ℝ (g j) (points j) - f j := rfl

omit [FiniteDimensional ℝ E] in
/-- The synthesis operator sends the weight vector to the weighted sum of the row vectors. -/
theorem synthesisMap_apply (g : ι → E) (u : EuclideanSpace ℝ ι) :
    synthesisMap g u = ∑ j : ι, u j • g j := by
  simp [synthesisMap]

/-- Each coordinate of the row operator is the inner product with its corresponding row. -/
theorem rowMap_apply (g : ι → E) (x : E) (j : ι) :
    rowMap g x j = inner ℝ (g j) x := by
  classical
  have hsingle : synthesisMap g (EuclideanSpace.single j (1 : ℝ)) = g j := by
    rw [synthesisMap_apply]
    simp [PiLp.single_apply, ite_smul]
  have h := (synthesisMap g).adjoint_inner_right (EuclideanSpace.single j 1) x
  simpa [rowMap, EuclideanSpace.inner_single_left, hsingle] using h

/-- The quadratic affine minimand
`x ↦ ∑ⱼ uⱼ (fⱼ + ⟪gⱼ, x - xⱼ⟫) + (1 / 2) ‖x‖²`. -/
@[expose] def minimand
    (g points : ι → E) (f : ι → ℝ) (u : EuclideanSpace ℝ ι) : E → ℝ :=
  fun x ↦
    (∑ j : ι, u j * (f j + inner ℝ (g j) (x - points j))) +
      (1 / 2 : ℝ) * ‖x‖ ^ (2 : ℕ)

/-- The dual objective `φ(u)` is the infimum over all `x : E` of the weighted affine
minorants plus half the squared norm of `x`. -/
@[expose] def objective (g points : ι → E) (f : ι → ℝ) : EuclideanSpace ℝ ι → ℝ :=
  fun u ↦ sInf (Set.range (minimand g points f u))

omit [FiniteDimensional ℝ E] in
/-- The minimand is half the squared norm plus the linear term `⟪Aᵀ u, x⟫ - ⟪b, u⟫`. -/
private lemma minimand_eq_inner_sub_offset
    (g points : ι → E) (f : ι → ℝ) (u : EuclideanSpace ℝ ι) (x : E) :
    minimand g points f u x =
      inner ℝ (synthesisMap g u) x -
        inner ℝ (offset g points f) u +
          (1 / 2 : ℝ) * ‖x‖ ^ (2 : ℕ) := by
  have hsum_row :
      (∑ j : ι, u j * inner ℝ (g j) x) = inner ℝ (synthesisMap g u) x := by
    -- The `x`-dependent sum is exactly the inner product with `Aᵀ u`.
    calc
      (∑ j : ι, u j * inner ℝ (g j) x) = ∑ j : ι, inner ℝ (u j • g j) x := by
        refine Finset.sum_congr rfl ?_
        intro j _
        simp [real_inner_smul_left]
      _ = inner ℝ (∑ j : ι, u j • g j) x := by
        simpa using
          (sum_inner (s := Finset.univ) (f := fun j : ι ↦ u j • g j) (x := x)).symm
      _ = inner ℝ (synthesisMap g u) x := by
        rw [synthesisMap_apply]
  have hoffset :
      (∑ j : ι, u j * (inner ℝ (g j) (points j) - f j)) =
        inner ℝ (offset g points f) u := by
    -- The constant part is the Euclidean inner product `⟪b, u⟫`.
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl ?_
    intro j _
    rw [offset_apply]
    change u j * (inner ℝ (g j) (points j) - f j) =
      u j * star (inner ℝ (g j) (points j) - f j)
    simp
  have hterm :
      ∀ j : ι,
        u j * (f j + inner ℝ (g j) (x - points j)) =
          u j * inner ℝ (g j) x - u j * (inner ℝ (g j) (points j) - f j) := by
    intro j
    -- Each coordinate is an elementary linear expansion of `⟪gⱼ, x - xⱼ⟫`.
    rw [inner_sub_right]
    ring
  -- Expand the finite sum, then substitute the operator identities for the linear and constant
  -- parts.
  calc
    minimand g points f u x
        = (∑ j : ι,
            (u j * inner ℝ (g j) x - u j * (inner ℝ (g j) (points j) - f j))) +
            (1 / 2 : ℝ) * ‖x‖ ^ (2 : ℕ) := by
          simp [minimand, hterm]
    _ = ((∑ j : ι, u j * inner ℝ (g j) x) -
          (∑ j : ι, u j * (inner ℝ (g j) (points j) - f j))) +
          (1 / 2 : ℝ) * ‖x‖ ^ (2 : ℕ) := by
          rw [Finset.sum_sub_distrib]
    _ = inner ℝ (synthesisMap g u) x -
          inner ℝ (offset g points f) u +
            (1 / 2 : ℝ) * ‖x‖ ^ (2 : ℕ) := by
          rw [hsum_row, hoffset]

omit [FiniteDimensional ℝ E] in
/-- Completing the square expresses the minimand as a constant plus half the squared norm of
`x + Aᵀ u`. -/
private lemma minimand_eq_completed_square
    (g points : ι → E) (f : ι → ℝ) (u : EuclideanSpace ℝ ι) (x : E) :
    minimand g points f u x =
      (-inner ℝ (offset g points f) u -
        (1 / 2 : ℝ) * ‖synthesisMap g u‖ ^ (2 : ℕ)) +
          (1 / 2 : ℝ) * ‖x + synthesisMap g u‖ ^ (2 : ℕ) := by
  have hsquare :
      inner ℝ (synthesisMap g u) x -
          inner ℝ (offset g points f) u +
            (1 / 2 : ℝ) * ‖x‖ ^ (2 : ℕ) =
        (-inner ℝ (offset g points f) u -
          (1 / 2 : ℝ) * ‖synthesisMap g u‖ ^ (2 : ℕ)) +
            (1 / 2 : ℝ) * ‖x + synthesisMap g u‖ ^ (2 : ℕ) := by
    -- The cross term in `‖x + Aᵀ u‖²` is exactly `2 ⟪Aᵀ u, x⟫`.
    rw [norm_add_sq_real, real_inner_comm x (synthesisMap g u)]
    ring
  -- After the operator rewrite, the square completion is a scalar identity.
  rw [minimand_eq_inner_sub_offset]
  exact hsquare

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- A translated half squared norm plus a constant has infimum equal to that constant, attained
at the negative of the translation vector. -/
private lemma iInf_const_add_half_norm_sq_eq
    (c : ℝ) (a : E) :
    (⨅ x : E, c + (1 / 2 : ℝ) * ‖x + a‖ ^ (2 : ℕ)) = c := by
  rw [← sInf_range]
  apply le_antisymm
  · -- The witness `x = -a` makes the translated norm vanish.
    refine csInf_le ?_ ?_
    · refine ⟨c, ?_⟩
      intro y hy
      rcases hy with ⟨x, rfl⟩
      have hnonneg : 0 ≤ (1 / 2 : ℝ) * ‖x + a‖ ^ (2 : ℕ) := by
        positivity
      linarith
    · refine ⟨(-a : E), ?_⟩
      simp
  · -- Every translated quadratic term is nonnegative, so the whole family stays above `c`.
    refine le_csInf ?_ ?_
    · exact ⟨c, ⟨(-a : E), by simp⟩⟩
    · intro y hy
      rcases hy with ⟨x, rfl⟩
      have hnonneg : 0 ≤ (1 / 2 : ℝ) * ‖x + a‖ ^ (2 : ℕ) := by
        positivity
      linarith

omit [FiniteDimensional ℝ E] in
/-- The linear functional `u ↦ -⟪b, u⟫` has gradient `-b`. -/
private lemma hasGradientAt_neg_inner_offset
    (g points : ι → E) (f : ι → ℝ) (u : EuclideanSpace ℝ ι) :
    HasGradientAt
      (fun v : EuclideanSpace ℝ ι ↦ -inner ℝ (offset g points f) v)
      (-offset g points f)
      u := by
  rw [hasGradientAt_iff_hasFDerivAt]
  -- The linear functional is already represented by the Riesz map.
  have hfun :
      (fun v : EuclideanSpace ℝ ι ↦ -inner ℝ (offset g points f) v) =
        ⇑(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι) (-offset g points f)) := by
    funext v
    rw [InnerProductSpace.toDual_apply_apply, inner_neg_left]
  rw [hfun]
  exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι) (-offset g points f)).hasFDerivAt

/-- The negative half squared norm of `Aᵀ u` has gradient `-A(Aᵀ u)`. -/
private lemma hasGradientAt_neg_half_norm_sq_comp_synthesisMap
    (g : ι → E) (u : EuclideanSpace ℝ ι) :
    HasGradientAt
      (fun v : EuclideanSpace ℝ ι ↦ -(1 / 2 : ℝ) * ‖synthesisMap g v‖ ^ (2 : ℕ))
      (-rowMap g (synthesisMap g u))
      u := by
  have h := (hasGradientAt_negative_half_norm_sq (synthesisMap g u)).comp_hasFDerivAt
    ((synthesisMap g).hasFDerivAt (x := u))
  change HasGradientAt
    (fun v ↦ -(‖synthesisMap g v‖ ^ (2 : ℕ) / 2))
    (rowMap g (-synthesisMap g u)) u at h
  have hscale :
      (fun v : EuclideanSpace ℝ ι ↦ -(‖synthesisMap g v‖ ^ (2 : ℕ) / 2)) =
        fun v ↦ -(1 / 2 : ℝ) * ‖synthesisMap g v‖ ^ (2 : ℕ) := by
    funext v
    ring
  rw [hscale, map_neg] at h
  exact h

-- Proof sketch: expand the affine term, rewrite the linear part as
-- `⟪Aᵀ u, x⟫ - ⟪b, u⟫`, and complete the square in `x`; the minimizer is `x = -Aᵀ u`.
omit [FiniteDimensional ℝ E] in
/-- The infimum defining `φ(u)` is the quadratic expression `-⟪b, u⟫ - (1 / 2) ‖Aᵀ u‖²`. -/
theorem objective_eq
    (g points : ι → E) (f : ι → ℝ) (u : EuclideanSpace ℝ ι) :
    objective g points f u =
      -inner ℝ (offset g points f) u -
        (1 / 2 : ℝ) * ‖synthesisMap g u‖ ^ (2 : ℕ) := by
  -- Rewrite the infimum as an `iInf`, then apply the completed-square normal form.
  rw [objective, sInf_range]
  have hfun :
      minimand g points f u =
        fun x : E ↦
          (-inner ℝ (offset g points f) u -
            (1 / 2 : ℝ) * ‖synthesisMap g u‖ ^ (2 : ℕ)) +
              (1 / 2 : ℝ) * ‖x + synthesisMap g u‖ ^ (2 : ℕ) := by
    -- The completed-square identity is pointwise, so it upgrades to a function equality.
    funext x
    exact minimand_eq_completed_square g points f u x
  rw [hfun]
  exact
    iInf_const_add_half_norm_sq_eq
      (-inner ℝ (offset g points f) u -
        (1 / 2 : ℝ) * ‖synthesisMap g u‖ ^ (2 : ℕ))
      (synthesisMap g u)

-- Proof sketch: first rewrite `φ` by the closed formula above, then differentiate the linear term
-- and the negative quadratic norm term; the latter contributes `-A(Aᵀ u)`.
/-- The dual objective is differentiable on the Euclidean weight space, with gradient
`-b - A(Aᵀ u)` at every weight vector `u`. -/
theorem hasGradientAt_objective
    (g points : ι → E) (f : ι → ℝ) (u : EuclideanSpace ℝ ι) :
    HasGradientAt
      (objective g points f)
      (-offset g points f -
        rowMap g (synthesisMap g u))
      u := by
  have hclosedForm :
      objective g points f =
        fun v : EuclideanSpace ℝ ι ↦
          -inner ℝ (offset g points f) v -
            (1 / 2 : ℝ) * ‖synthesisMap g v‖ ^ (2 : ℕ) := by
    -- The first part identifies the dual objective with its closed-form expression everywhere.
    funext v
    exact objective_eq g points f v
  rw [hclosedForm, hasGradientAt_iff_hasFDerivAt, sub_eq_add_neg (-offset g points f), map_add]
  -- Differentiate the linear and quadratic pieces separately, then add their gradients.
  have hsum :
      (fun v : EuclideanSpace ℝ ι ↦
        -inner ℝ (offset g points f) v - (1 / 2 : ℝ) * ‖synthesisMap g v‖ ^ (2 : ℕ)) =
        (fun v : EuclideanSpace ℝ ι ↦ -inner ℝ (offset g points f) v) +
          (fun v ↦ -(1 / 2 : ℝ) * ‖synthesisMap g v‖ ^ (2 : ℕ)) := by
    funext v
    simp only [Pi.add_apply, sub_eq_add_neg, neg_mul]
  rw [hsum]
  exact (hasGradientAt_neg_inner_offset g points f u).hasFDerivAt.add
    (hasGradientAt_neg_half_norm_sq_comp_synthesisMap g u).hasFDerivAt

end AffineMinorantDual
