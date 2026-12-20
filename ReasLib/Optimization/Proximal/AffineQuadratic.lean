/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Data.EReal.Function
public import Mathlib.Analysis.InnerProductSpace.Basic
public import ReasLib.Analysis.Convex.Conjugate.Attained
import ReasLib.Analysis.InnerProductSpace.Quadratic

/-!
# Affine-quadratic proximal subproblems

A supporting plane with the prescribed slope certifies that its support
point uniquely minimizes the objective after adding a linear tilt and
half the squared distance to a center. Completing the square expresses
the augmented objective gap as the support gap plus half the squared
distance to the candidate.

For continuous strongly convex functions with the stated quadratic lower
bound on a finite-dimensional inner product space, the augmented
objective has a unique minimizer for every center and tilt. The
minimizer also uniquely solves the extended-real formulation.
-/

@[expose] public section

open scoped RealInnerProductSpace

/-- A real supporting plane at a point certifies that the corresponding affine unit-quadratic
augmentation is uniquely minimized there. -/
lemma toEReal_affineQuadratic_uniqueMinimizer
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → ℝ) (p center dual : E)
    (supports : ∀ z, f p + inner ℝ (center - dual - p) (z - p) ≤ f z) :
    (∀ z,
      f.toEReal p +
          ((inner ℝ dual (p - center) + ‖p - center‖ ^ 2 / 2 : ℝ) : EReal) ≤
        f.toEReal z +
          ((inner ℝ dual (z - center) + ‖z - center‖ ^ 2 / 2 : ℝ) : EReal)) ∧
      (∀ z,
        f.toEReal z +
            ((inner ℝ dual (z - center) + ‖z - center‖ ^ 2 / 2 : ℝ) : EReal) ≤
          f.toEReal p +
            ((inner ℝ dual (p - center) + ‖p - center‖ ^ 2 / 2 : ℝ) : EReal) →
        z = p) ∧
      f.toEReal p ≠ ⊤ := by
  -- Completing the square separates the supplied support gap from the
  -- nonnegative squared distance to the candidate point.
  have objective_gap (z : E) :
      f z + inner ℝ dual (z - center) + ‖z - center‖ ^ 2 / 2 =
        f p + inner ℝ dual (p - center) + ‖p - center‖ ^ 2 / 2 +
          (f z - f p - inner ℝ (center - dual - p) (z - p)) +
          ‖z - p‖ ^ 2 / 2 := by
    have displacement : z - center = (p - center) + (z - p) := by abel
    have normal_eq : center - dual - p = -(dual + (p - center)) := by abel
    have translate := InnerProductSpace.half_norm_sub_sq_translate center p z
    have dual_translate :
        inner ℝ dual (z - center) = inner ℝ dual (p - center) + inner ℝ dual (z - p) := by
      rw [displacement, inner_add_right]
    rw [normal_eq, inner_neg_left, inner_add_left, dual_translate]
    linarith
  have support_gap_nonneg (z : E) :
      0 ≤ f z - f p - inner ℝ (center - dual - p) (z - p) := by
    linarith [supports z]
  constructor
  · intro z
    simp only [Function.toEReal_apply, ← EReal.coe_add, EReal.coe_le_coe_iff]
    nlinarith [objective_gap z, support_gap_nonneg z, sq_nonneg ‖z - p‖]
  constructor
  · intro z objective_le
    have real_objective_le :
        f z + inner ℝ dual (z - center) + ‖z - center‖ ^ 2 / 2 ≤
          f p + inner ℝ dual (p - center) + ‖p - center‖ ^ 2 / 2 := by
      simpa only [Function.toEReal_apply, ← EReal.coe_add, EReal.coe_le_coe_iff,
        add_assoc] using objective_le
    by_contra different
    have distance_pos : 0 < ‖z - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr different)
    have square_pos : 0 < ‖z - p‖ ^ 2 := pow_pos distance_pos _
    rw [objective_gap z] at real_objective_le
    linarith [support_gap_nonneg z]
  · rw [Function.toEReal_apply]
    exact EReal.coe_ne_top _

namespace ConsensusADMM.SmoothRealization

open Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E]

/-- Every quadratic augmented objective has a unique real minimizer. The
quadratic coercivity certificate controls arbitrary centers and multipliers. -/
theorem exists_unique_augmented (f : E → ℝ) (μ : ℝ) (hμ : 0 < μ)
    (hc : Continuous f) (hs : StrongConvexOn univ μ f) (h0 : f 0 = 0)
    (hl : ∀ x, μ / 2 * ‖x‖ ^ 2 ≤ f x) (center dual : E) :
    ∃! p, ∀ z,
      f p + (⟪dual, p - center⟫ + ‖p - center‖ ^ 2 / 2) ≤
        f z + (⟪dual, z - center⟫ + ‖z - center‖ ^ 2 / 2) := by
  let H : E → ℝ := fun x ↦ f x + ‖x‖ ^ 2 / 2
  have hH : SmoothInterpolation.QuadraticCore H (μ + 1) := by
    refine ⟨by positivity, hc.add ((continuous_norm.pow 2).div_const 2), ?_, ?_, ?_⟩
    · rw [strongConvexOn_iff_convex] at hs ⊢
      convert hs using 1
      ext x
      dsimp [H]
      ring
    · simp [H, h0]
    · intro x
      dsimp [H]
      linarith [hl x]
  obtain ⟨p, hp⟩ := hH.exists_minimizer (center - dual)
  have identity (x : E) :
      f x + (⟪dual, x - center⟫ + ‖x - center‖ ^ 2 / 2) =
        H x - ⟪center - dual, x⟫ + (‖center‖ ^ 2 / 2 - ⟪dual, center⟫) := by
    dsimp [H]
    rw [inner_sub_right, inner_sub_left, norm_sub_sq_real, real_inner_comm x center]
    ring
  refine ⟨p, ?_, ?_⟩
  · intro z
    simpa only [identity, add_le_add_iff_right] using hp z
  · intro z hz
    have hzp : H z - ⟪center - dual, z⟫ ≤ H p - ⟪center - dual, p⟫ := by
      simpa only [identity, add_le_add_iff_right] using hz p
    have bound := SmoothInterpolation.strong_minimum_bound
      (hH.tilt_stronglyConvex (center - dual)) hp z
    by_contra hne
    have hdist : 0 < ‖z - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    have hsep : 0 < (μ + 1) / 2 * ‖z - p‖ ^ 2 :=
      mul_pos (half_pos (add_pos hμ zero_lt_one)) (pow_pos hdist _)
    linarith

/-- The real augmented minimizer is finite and uniquely minimizes its extended
real lift, including among all ambient-space inputs. -/
theorem exists_unique_augmented_ofReal (f : E → ℝ) (μ : ℝ) (hμ : 0 < μ)
    (hc : Continuous f) (hs : StrongConvexOn univ μ f) (h0 : f 0 = 0)
    (hl : ∀ x, μ / 2 * ‖x‖ ^ 2 ≤ f x) (center dual : E) :
    ∃! p, f.toEReal p ≠ ⊤ ∧ f.toEReal p ≠ ⊥ ∧ ∀ z,
      f.toEReal p + ((⟪dual, p - center⟫ + ‖p - center‖ ^ 2 / 2 : ℝ) : EReal) ≤
        f.toEReal z + ((⟪dual, z - center⟫ + ‖z - center‖ ^ 2 / 2 : ℝ) : EReal) := by
  obtain ⟨p, hp, hu⟩ := exists_unique_augmented f μ hμ hc hs h0 hl center dual
  refine ⟨p, ⟨EReal.coe_ne_top _, EReal.coe_ne_bot _, ?_⟩, ?_⟩
  · intro z
    simpa only [Function.toEReal_apply, ← EReal.coe_add, EReal.coe_le_coe_iff] using hp z
  · intro z hz
    apply hu z
    simpa only [Function.toEReal_apply, ← EReal.coe_add, EReal.coe_le_coe_iff] using hz.2.2

end ConsensusADMM.SmoothRealization
