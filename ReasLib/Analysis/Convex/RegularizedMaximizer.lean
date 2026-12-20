/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic
public import ReasLib.Analysis.Convex.RegularizedMax
import ReasLib.Analysis.Convex.StrongConvex
import ReasLib.Analysis.Convex.StrongConvex.Seminorm
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Maximizers of regularized linear objectives

Subtracting a convex penalty and a positive multiple of a strongly convex prox
function from a linear objective gives uniqueness of the maximizer on the
feasible set. In finite dimension, continuity of the penalties gives
attainment on a nonempty closed bounded feasible set.

For a bilinear coupling defined by an operator `A`, the negated dual slice is
`μ`-strongly convex when the prox function has unit modulus. Comparing the
quadratic growth inequalities for two slices gives the Lipschitz bound
`‖A‖ / μ` for the maximizer as a function of the primal variable.

## References

* Yurii Nesterov, *Introductory Lectures on Convex Optimization: A Basic Course*
  (2004), Chapter 6.
* Yurii Nesterov, *Smooth Minimization of Non-Smooth Functions* (2005), Section 2.
-/

public section

namespace ReasLib.Convex

noncomputable section

universe u v

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The regularized linear objective `w ↦ ℓ w - φ w - μ * d₂ w` has at most one
maximizer in `Q₂` when `φ` is convex on `Q₂`, `d₂` is `1`-strongly convex
on `Q₂`, and `μ > 0`. -/
theorem eq_of_isMaxOn_regularizedLinear
    {Q₂ : Set E} (ℓ : E →L[ℝ] ℝ) {d₂ φ : E → ℝ}
    (hφ : ConvexOn ℝ Q₂ φ) (hd₂ : StrongConvexOn Q₂ 1 d₂) {μ : ℝ} (hμ : 0 < μ)
    {u v : E} (hu_mem : u ∈ Q₂) (hv_mem : v ∈ Q₂)
    (hu : IsMaxOn (fun w ↦ ℓ w - φ w - μ * d₂ w) Q₂ u)
    (hv : IsMaxOn (fun w ↦ ℓ w - φ w - μ * d₂ w) Q₂ v) :
    u = v := by
  have hμd₂ : StrictConvexOn ℝ Q₂ (fun w ↦ μ * d₂ w) := by
    have hd₂_strict : StrictConvexOn ℝ Q₂ d₂ :=
      hd₂.strictConvexOn zero_lt_one
    refine ⟨hd₂.1, ?_⟩
    intro x hx y hy hxy a b ha hb hab
    have hstrict := hd₂_strict.2 hx hy hxy ha hb hab
    calc
      μ * d₂ (a • x + b • y) < μ * (a • d₂ x + b • d₂ y) :=
        mul_lt_mul_of_pos_left hstrict hμ
      _ = a • (μ * d₂ x) + b • (μ * d₂ y) := by ring
  have hstrict :
      StrictConcaveOn ℝ Q₂ (fun w ↦ ℓ w - φ w - μ * d₂ w) :=
    (ℓ.toLinearMap.concaveOn hd₂.1).sub hφ |>.sub_strictConvexOn hμd₂
  exact hstrict.eq_of_isMaxOn hu hv hu_mem hv_mem

end

end ReasLib.Convex

section

variable {E₁ : Type u} {E₂ : Type v}
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]

variable
  (A : E₁ →L[ℝ] StrongDual ℝ E₂)
  (Q : Set E₂) (phiHat d2 : E₂ → ℝ) {μ : ℝ}
  (uMu : E₁ → E₂)

/-- Multiplying a unit-strongly convex prox function by `μ > 0` gives modulus `μ`. -/
private lemma smoothedObjective_scaled_prox_strongConvexOn
    (hd2_strong : StrongConvexOn Q 1 d2)
    (hμ : 0 < μ) :
    StrongConvexOn Q μ (fun u ↦ μ * d2 u) := by
  have hsmul : (fun u ↦ μ * d2 u) = μ • d2 := by
    funext u
    simp only [Pi.smul_apply, smul_eq_mul]
  rw [hsmul]
  simpa only [mul_one, zero_mul, add_zero, zero_smul] using
    hd2_strong.nonneg_weighted_add (α₁ := μ) (α₂ := 0) hd2_strong hμ.le le_rfl

/-- For fixed `x`, the slice `u ↦ phiHat u + μ * d2 u - A x u` is `μ`-strongly
convex on `Q` when `phiHat` is convex, `d2` is unit-strongly convex, and `μ > 0`. -/
lemma smoothedObjective_slice_strongConvexOn
    (hphi : ConvexOn ℝ Q phiHat)
    (hd2_strong : StrongConvexOn Q 1 d2)
    (hμ : 0 < μ)
    (x : E₁) :
    StrongConvexOn Q μ (fun u ↦ phiHat u + μ * d2 u - A x u) := by
  have hscaled : StrongConvexOn Q μ (fun u ↦ μ * d2 u) :=
    smoothedObjective_scaled_prox_strongConvexOn Q d2 hd2_strong hμ
  have hlinear_convex : ConvexOn ℝ Q (fun u : E₂ ↦ -A x u) := by
    have hlinear_concave : ConcaveOn ℝ Q (fun u : E₂ ↦ A x u) := by
      -- The linear dual pairing is affine, so it is concave as well.
      simpa using (A x).toLinearMap.concaveOn hd2_strong.1
    exact hlinear_concave.neg
  have hperturb_convex : ConvexOn ℝ Q (fun u : E₂ ↦ phiHat u - A x u) := by
    -- Add the convex penalty to the affine perturbation.
    have hsub : (fun u ↦ phiHat u - A x u) = phiHat + (fun u ↦ -A x u) := by
      funext u
      rw [Pi.add_apply, sub_eq_add_neg]
    rw [hsub]
    exact hphi.add hlinear_convex
  -- Add the convex perturbation to the scaled prox term without changing the modulus.
  have hslice :
      (fun u ↦ phiHat u + μ * d2 u - A x u) =
        (fun u ↦ phiHat u - A x u) + (fun u ↦ μ * d2 u) := by
    funext u
    change phiHat u + μ * d2 u - A x u = phiHat u - A x u + μ * d2 u
    ring
  rw [hslice]
  exact hscaled.add_convexOn hperturb_convex

/-- A feasible maximizer of the penalized dual maximand at `x` minimizes the negated slice
`v ↦ phiHat v + μ * d2 v - A x v` over the same feasible set `Q`. -/
lemma smoothedPrimalObjectiveArgmax.isMinOn_negatedSlice
    (A : E₁ →L[ℝ] StrongDual ℝ E₂) {Q : Set E₂}
    {phiHat d2 : E₂ → ℝ} {μ : ℝ}
    {x : E₁} {u : E₂}
    (hu : u ∈ smoothedPrimalObjectiveArgmax A Q phiHat d2 μ x) :
    IsMinOn (fun v ↦ phiHat v + μ * d2 v - A x v) Q u := by
  have hu_max := ((mem_smoothedPrimalObjectiveArgmax_iff A Q phiHat d2 μ x u).mp hu).2
  refine isMinOn_iff.mpr ?_
  intro v hv
  have hmax : smoothedPrimalObjectiveMaximand A phiHat d2 μ x v ≤
      smoothedPrimalObjectiveMaximand A phiHat d2 μ x u :=
    (isMaxOn_iff.mp hu_max) v hv
  have hu_neg :
      phiHat u + μ * d2 u - A x u =
        -smoothedPrimalObjectiveMaximand A phiHat d2 μ x u := by
    simp [smoothedPrimalObjectiveMaximand, sub_eq_add_neg]
    ring
  have hv_neg :
      phiHat v + μ * d2 v - A x v =
        -smoothedPrimalObjectiveMaximand A phiHat d2 μ x v := by
    simp [smoothedPrimalObjectiveMaximand, sub_eq_add_neg]
    ring
  rw [hu_neg, hv_neg]
  exact neg_le_neg hmax

/-- A maximizer of the penalized dual maximand at `x` belongs to `Q` and minimizes
the negated slice `v ↦ phiHat v + μ * d2 v - A x v` on `Q`. -/
lemma smoothedPrimalObjectiveArgmax.isMinOnNegatedSlice
    (A : E₁ →L[ℝ] StrongDual ℝ E₂) {Q : Set E₂}
    {phiHat d2 : E₂ → ℝ} {μ : ℝ}
    {x : E₁} {u : E₂}
    (hu : u ∈ smoothedPrimalObjectiveArgmax A Q phiHat d2 μ x) :
    u ∈ Q ∧ IsMinOn (fun v ↦ phiHat v + μ * d2 v - A x v) Q u :=
  ⟨((mem_smoothedPrimalObjectiveArgmax_iff A Q phiHat d2 μ x u).mp hu).1,
    smoothedPrimalObjectiveArgmax.isMinOn_negatedSlice A hu⟩

/-- If `phiHat` is convex, `d2` is unit-strongly convex on `Q`, and `μ > 0`,
a feasible maximizer selection on `Q₁` satisfies the displacement bound with constant
`(1 / μ) * ‖A‖` between any two points of `Q₁`. -/
lemma smoothedPrimalObjectiveArgmax.selected_norm_sub_le_on
    (A : E₁ →L[ℝ] StrongDual ℝ E₂) {Q₁ : Set E₁} {Q : Set E₂}
    {phiHat d2 : E₂ → ℝ} {μ : ℝ} {uMu : E₁ → E₂}
    (hphi : ConvexOn ℝ Q phiHat)
    (hd2_strong : StrongConvexOn Q 1 d2)
    (hμ : 0 < μ)
    (huMu : ∀ ⦃x : E₁⦄, x ∈ Q₁ → uMu x ∈ smoothedPrimalObjectiveArgmax A Q phiHat d2 μ x)
    {x y : E₁} (hx : x ∈ Q₁) (hy : y ∈ Q₁) :
    ‖uMu x - uMu y‖ ≤ ((1 / μ) * ‖A‖) * ‖x - y‖ := by
  rcases smoothedPrimalObjectiveArgmax.isMinOnNegatedSlice A (huMu hx) with
    ⟨hux_mem, hux_min⟩
  rcases smoothedPrimalObjectiveArgmax.isMinOnNegatedSlice A (huMu hy) with
    ⟨huy_mem, huy_min⟩
  have hstrong_x :
      StrongConvexOn Q μ (fun u ↦ phiHat u + μ * d2 u - A x u) :=
    smoothedObjective_slice_strongConvexOn A Q phiHat d2 hphi hd2_strong hμ x
  have hstrong_y :
      StrongConvexOn Q μ (fun u ↦ phiHat u + μ * d2 u - A y u) :=
    smoothedObjective_slice_strongConvexOn A Q phiHat d2 hphi hd2_strong hμ y
  -- Apply quadratic growth at the two selected minimizers and add the resulting inequalities.
  have hquad_x :
      (phiHat (uMu y) + μ * d2 (uMu y) - A x (uMu y)) ≥
        (phiHat (uMu x) + μ * d2 (uMu x) - A x (uMu x)) +
          (μ / 2) * ‖uMu y - uMu x‖ ^ (2 : ℕ) :=
    hstrong_x.quadratic_growth_of_isMinOn_of_mem hux_mem hux_min (uMu y) huy_mem
  have hquad_y :
      (phiHat (uMu x) + μ * d2 (uMu x) - A y (uMu x)) ≥
        (phiHat (uMu y) + μ * d2 (uMu y) - A y (uMu y)) +
          (μ / 2) * ‖uMu x - uMu y‖ ^ (2 : ℕ) :=
    hstrong_y.quadratic_growth_of_isMinOn_of_mem huy_mem huy_min (uMu x) hux_mem
  have hpair :
      μ * ‖uMu x - uMu y‖ ^ (2 : ℕ) ≤
        A (x - y) (uMu x - uMu y) := by
    have hadd := add_le_add hquad_x hquad_y
    have hnorm_sq :
        ‖uMu y - uMu x‖ ^ (2 : ℕ) = ‖uMu x - uMu y‖ ^ (2 : ℕ) := by
      rw [norm_sub_rev]
    have hrew :
        ((phiHat (uMu x) + μ * d2 (uMu x) - A x (uMu x)) +
            (μ / 2) * ‖uMu y - uMu x‖ ^ (2 : ℕ)) +
          ((phiHat (uMu y) + μ * d2 (uMu y) - A y (uMu y)) +
            (μ / 2) * ‖uMu x - uMu y‖ ^ (2 : ℕ)) =
        (phiHat (uMu x) + μ * d2 (uMu x) - A x (uMu x)) +
          (phiHat (uMu y) + μ * d2 (uMu y) - A y (uMu y)) +
            μ * ‖uMu x - uMu y‖ ^ (2 : ℕ) := by
      rw [hnorm_sq]
      ring
    rw [hrew] at hadd
    have hcancel :
        ((phiHat (uMu y) + μ * d2 (uMu y) - A x (uMu y)) +
            (phiHat (uMu x) + μ * d2 (uMu x) - A y (uMu x))) -
          ((phiHat (uMu x) + μ * d2 (uMu x) - A x (uMu x)) +
            (phiHat (uMu y) + μ * d2 (uMu y) - A y (uMu y))) =
        A (x - y) (uMu x - uMu y) := by
      simp only [map_sub, sub_apply]
      ring
    linarith [hadd, hcancel]
  have hpair_le :
      A (x - y) (uMu x - uMu y) ≤ ‖A‖ * ‖x - y‖ * ‖uMu x - uMu y‖ := by
    -- Bound the bilinear perturbation by the operator norm of `A` and the norm of the selector
    -- displacement.
    have hfunctional :
        ‖A (x - y) (uMu x - uMu y)‖ ≤ ‖A (x - y)‖ * ‖uMu x - uMu y‖ := by
      simpa using (A (x - y)).le_opNorm (uMu x - uMu y)
    have hfunctional' :
        A (x - y) (uMu x - uMu y) ≤ ‖A (x - y)‖ * ‖uMu x - uMu y‖ :=
      le_trans (le_abs_self _) hfunctional
    exact hfunctional'.trans (mul_le_mul_of_nonneg_right (A.le_opNorm (x - y)) (norm_nonneg _))
  have hpair' :
      μ * ‖uMu x - uMu y‖ ^ (2 : ℕ) ≤
        ‖A‖ * ‖x - y‖ * ‖uMu x - uMu y‖ := by
    exact hpair.trans hpair_le
  by_cases hxy : uMu x = uMu y
  · rw [hxy, sub_self, norm_zero]
    positivity
  · have hnorm_pos : 0 < ‖uMu x - uMu y‖ := by
      rw [norm_pos_iff]
      exact sub_ne_zero.mpr hxy
    have hlinear :
        μ * ‖uMu x - uMu y‖ ≤ ‖A‖ * ‖x - y‖ := by
      apply le_of_mul_le_mul_right _ hnorm_pos
      simpa only [pow_two, mul_assoc] using hpair'
    have hdiv :
        ‖uMu x - uMu y‖ ≤ (‖A‖ * ‖x - y‖) / μ := by
      refine (le_div_iff₀ hμ).2 ?_
      simpa [mul_comm, mul_left_comm, mul_assoc] using hlinear
    simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hdiv

variable [FiniteDimensional ℝ E₁] [FiniteDimensional ℝ E₂]

/-- A feasible maximizer of the penalized dual maximand at `x` is a feasible
minimizer of the opposite slice `u ↦ phiHat u + μ * d2 u - A x u`. -/
lemma smoothedPrimalObjectiveArgmax.isMinOnSlice
    {x : E₁} {u : E₂}
    (hu : u ∈ smoothedPrimalObjectiveArgmax A Q phiHat d2 μ x) :
    u ∈ Q ∧ IsMinOn (fun v ↦ phiHat v + μ * d2 v - A x v) Q u :=
  smoothedPrimalObjectiveArgmax.isMinOnNegatedSlice A hu

/-- For a convex penalty and a unit-strongly convex prox function with `μ > 0`,
a pointwise feasible maximizer selection is Lipschitz with constant `(1 / μ) * ‖A‖`.
The estimate follows by comparing quadratic growth at the two selected minimizers. -/
lemma smoothedPrimalObjectiveArgmax.selected_norm_sub_le
    (hphi : ConvexOn ℝ Q phiHat)
    (hd2_strong : StrongConvexOn Q 1 d2)
    (hμ : 0 < μ)
    (huMu : ∀ x, uMu x ∈ smoothedPrimalObjectiveArgmax A Q phiHat d2 μ x)
    (x y : E₁) :
    ‖uMu x - uMu y‖ ≤ ((1 / μ) * ‖A‖) * ‖x - y‖ :=
  smoothedPrimalObjectiveArgmax.selected_norm_sub_le_on A (Q₁ := Set.univ)
    hphi hd2_strong hμ (fun {z} _ ↦ huMu z) (Set.mem_univ x) (Set.mem_univ y)

end

/-- Existence of a smoothed maximizer on a closed bounded nonempty set. -/
private lemma smoothedMaximizer_exists {E1 E2 : Type*} [NormedAddCommGroup E1] [NormedSpace ℝ E1]
    [FiniteDimensional ℝ E1] [NormedAddCommGroup E2] [NormedSpace ℝ E2]
    [FiniteDimensional ℝ E2] (Q2 : Set E2) (A : E1 →L[ℝ] (E2 →L[ℝ] ℝ))
    (phihat d2 : E2 → ℝ) (μ : ℝ) (x : E1) (hQ2_closed : IsClosed Q2)
    (hQ2_bdd : Bornology.IsBounded Q2) (hQ2_nonempty : Q2.Nonempty)
    (hphihat : ContinuousOn phihat Q2) (hd2 : ContinuousOn d2 Q2) :
    ∃ u, u ∈ smoothedPrimalObjectiveArgmax A Q2 phihat d2 μ x := by
  have hcompact : IsCompact Q2 := by
    simpa [hQ2_closed.closure_eq] using hQ2_bdd.isCompact_closure.inter_right hQ2_closed
  let g : E2 → ℝ := fun u => A x u - phihat u - μ * d2 u
  have hμd2 : ContinuousOn (fun u => μ * d2 u) Q2 := continuousOn_const.mul hd2
  have hgcont : ContinuousOn g Q2 := by
    have hAx : ContinuousOn (fun u => A x u) Q2 := (A x).continuous.continuousOn
    exact (hAx.sub hphihat).sub hμd2
  rcases hcompact.exists_isMaxOn hQ2_nonempty hgcont with ⟨u, huQ, huMax⟩
  exact ⟨u, (mem_smoothedPrimalObjectiveArgmax_iff A Q2 phihat d2 μ x u).2 ⟨huQ, huMax⟩⟩

/-- Uniqueness of the smoothed maximizer under convexity of `phihat` and strong convexity of
`d2`. -/
private lemma smoothedMaximizer_unique {E1 E2 : Type*} [NormedAddCommGroup E1] [NormedSpace ℝ E1]
    [FiniteDimensional ℝ E1] [NormedAddCommGroup E2] [NormedSpace ℝ E2]
    [FiniteDimensional ℝ E2] (Q2 : Set E2) (A : E1 →L[ℝ] (E2 →L[ℝ] ℝ))
    (phihat d2 : E2 → ℝ) (μ σ2 : ℝ) (x : E1) (hμ : 0 < μ) (hσ2 : 0 < σ2)
    (hphi : ConvexOn ℝ Q2 phihat) (hconv : StrongConvexOn Q2 σ2 d2) {u v : E2}
    (hu : u ∈ smoothedPrimalObjectiveArgmax A Q2 phihat d2 μ x)
    (hv : v ∈ smoothedPrimalObjectiveArgmax A Q2 phihat d2 μ x) :
    u = v := by
  have huQ : u ∈ Q2 := hu.1
  have hvQ : v ∈ Q2 := hv.1
  let g : E2 → ℝ := fun w => phihat w + μ * d2 w - A x w
  have hconvμ : StrongConvexOn Q2 (μ * σ2) g := by
    rcases hconv with ⟨hQ2conv, hconvI⟩
    rcases hphi with ⟨_, hphiI⟩
    refine ⟨hQ2conv, ?_⟩
    intro u hu v hv a b ha hb hsum
    have hphiI' := hphiI hu hv ha hb hsum
    have hsc0 := hconvI hu hv
    have hsc1 := hsc0 ha hb hsum
    have hμ' : 0 ≤ μ := le_of_lt hμ
    have hsc2 :
        μ * d2 (a • u + b • v) ≤
          a * μ * d2 u + b * μ * d2 v -
            a * b * ((μ * σ2) / 2 * ‖u - v‖ ^ (2 : ℕ)) := by
      have hmul := mul_le_mul_of_nonneg_left hsc1 hμ'
      have hmul' :
          μ * (a * d2 u + b * d2 v - a * b * (σ2 / 2 * ‖u - v‖ ^ (2 : ℕ))) =
            a * μ * d2 u + b * μ * d2 v -
              a * b * ((μ * σ2) / 2 * ‖u - v‖ ^ (2 : ℕ)) := by
        ring
      simpa [hmul'] using hmul
    have hsum' :
        phihat (a • u + b • v) + μ * d2 (a • u + b • v) ≤
          a * phihat u + b * phihat v +
            (a * μ * d2 u + b * μ * d2 v -
              a * b * ((μ * σ2) / 2 * ‖u - v‖ ^ (2 : ℕ))) := by
      exact add_le_add hphiI' hsc2
    have hlin : A x (a • u + b • v) = a * A x u + b * A x v := by
      simp [map_add, map_smul, smul_eq_mul]
    calc
      g (a • u + b • v)
          = phihat (a • u + b • v) + μ * d2 (a • u + b • v) - A x (a • u + b • v) := rfl
      _ ≤
          (a * phihat u + b * phihat v +
            (a * μ * d2 u + b * μ * d2 v -
              a * b * ((μ * σ2) / 2 * ‖u - v‖ ^ (2 : ℕ)))) -
            (a * A x u + b * A x v) := by
          simpa [hlin] using (sub_le_sub_right hsum' (A x (a • u + b • v)))
      _ = a * g u + b * g v - a * b * ((μ * σ2) / 2 * ‖u - v‖ ^ (2 : ℕ)) := by
          ring
  have hminu : IsMinOn g Q2 u :=
    smoothedPrimalObjectiveArgmax.isMinOn_negatedSlice A
      hu
  have hminv : IsMinOn g Q2 v :=
    smoothedPrimalObjectiveArgmax.isMinOn_negatedSlice A
      hv
  have hineq1 :=
    hconvμ.quadratic_growth_of_isMinOn_of_mem huQ hminu v hvQ
  have hineq2 :=
    hconvμ.quadratic_growth_of_isMinOn_of_mem hvQ hminv u huQ
  have hμσ : 0 < μ * σ2 := mul_pos hμ hσ2
  have htmp := add_le_add hineq1 hineq2
  have hnorm : ‖u - v‖ ^ (2 : ℕ) = ‖v - u‖ ^ (2 : ℕ) := by
    simp [norm_sub_rev]
  have hsq_zero : ‖v - u‖ ^ (2 : ℕ) = 0 := by
    nlinarith [htmp, hnorm, hμσ]
  have hnorm_zero : ‖v - u‖ = 0 := by
    nlinarith
  have hsub : v - u = 0 := norm_eq_zero.mp hnorm_zero
  have hvu : v = u := sub_eq_zero.mp hsub
  exact hvu.symm

/-- A choice of maximizer of `A x u - phihat u - μ * d2 u` over the closed, bounded,
nonempty set `Q2` when both penalties are continuous there. The maximizer is unique
if `phihat` is convex, `d2` is strongly convex with positive modulus, and `μ > 0`. -/
noncomputable def smoothedMaximizer {E1 E2 : Type*}
    [NormedAddCommGroup E1] [NormedSpace ℝ E1]
    [FiniteDimensional ℝ E1] [NormedAddCommGroup E2] [NormedSpace ℝ E2]
    [FiniteDimensional ℝ E2] (Q2 : Set E2) (A : E1 →L[ℝ] (E2 →L[ℝ] ℝ))
    (phihat d2 : E2 → ℝ) (μ : ℝ) (hQ2_closed : IsClosed Q2)
    (hQ2_bdd : Bornology.IsBounded Q2) (hQ2_nonempty : Q2.Nonempty)
    (hphihat : ContinuousOn phihat Q2) (hd2 : ContinuousOn d2 Q2) (x : E1) : E2 :=
  Classical.choose
    (smoothedMaximizer_exists (Q2 := Q2) (A := A) (phihat := phihat) (d2 := d2) (μ := μ)
      (x := x) hQ2_closed hQ2_bdd hQ2_nonempty hphihat hd2)

/-- The selected point belongs to `Q2` and maximizes the penalized bilinear slice there. -/
lemma smoothedMaximizer_isSmoothedMaximizer {E1 E2 : Type*} [NormedAddCommGroup E1]
    [NormedSpace ℝ E1] [FiniteDimensional ℝ E1] [NormedAddCommGroup E2] [NormedSpace ℝ E2]
    [FiniteDimensional ℝ E2] (Q2 : Set E2) (A : E1 →L[ℝ] (E2 →L[ℝ] ℝ))
    (phihat d2 : E2 → ℝ) (μ : ℝ) (hQ2_closed : IsClosed Q2)
    (hQ2_bdd : Bornology.IsBounded Q2) (hQ2_nonempty : Q2.Nonempty)
    (hphihat : ContinuousOn phihat Q2) (hd2 : ContinuousOn d2 Q2) (x : E1) :
    smoothedMaximizer Q2 A phihat d2 μ hQ2_closed hQ2_bdd hQ2_nonempty hphihat hd2 x ∈
      smoothedPrimalObjectiveArgmax A Q2 phihat d2 μ x :=
  Classical.choose_spec
    (smoothedMaximizer_exists (Q2 := Q2) (A := A) (phihat := phihat) (d2 := d2) (μ := μ)
      (x := x) hQ2_closed hQ2_bdd hQ2_nonempty hphihat hd2)

/-- Any smoothed maximizer agrees with the canonical selector when uniqueness holds. -/
private lemma smoothedMaximizer_eq_of_isSmoothedMaximizer {E1 E2 : Type*} [NormedAddCommGroup E1]
    [NormedSpace ℝ E1] [FiniteDimensional ℝ E1] [NormedAddCommGroup E2] [NormedSpace ℝ E2]
    [FiniteDimensional ℝ E2] (Q2 : Set E2) (A : E1 →L[ℝ] (E2 →L[ℝ] ℝ))
    (phihat d2 : E2 → ℝ) (μ σ2 : ℝ) (x : E1) (hμ : 0 < μ) (hσ2 : 0 < σ2)
    (hphi : ConvexOn ℝ Q2 phihat) (hconv : StrongConvexOn Q2 σ2 d2)
    (hQ2_closed : IsClosed Q2) (hQ2_bdd : Bornology.IsBounded Q2) (hQ2_nonempty : Q2.Nonempty)
    (hphihat : ContinuousOn phihat Q2) (hd2 : ContinuousOn d2 Q2) {u : E2}
    (hu : u ∈ smoothedPrimalObjectiveArgmax A Q2 phihat d2 μ x) :
    smoothedMaximizer Q2 A phihat d2 μ hQ2_closed hQ2_bdd hQ2_nonempty hphihat hd2 x = u := by
  exact smoothedMaximizer_unique (Q2 := Q2) (A := A) (phihat := phihat) (d2 := d2) (μ := μ)
    (σ2 := σ2) (x := x) hμ hσ2 hphi hconv
    (smoothedMaximizer_isSmoothedMaximizer (Q2 := Q2) (A := A) (phihat := phihat) (d2 := d2)
      (μ := μ) hQ2_closed hQ2_bdd hQ2_nonempty hphihat hd2 x)
    hu
