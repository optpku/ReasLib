/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Topology.Order.Monotone

/-!
# Variation of curves with monotone coordinates

For a differentiable Euclidean curve whose coordinates are nondecreasing after
fixed sign changes, the derivative of the signed coordinate sum bounds its
Euclidean speed.

For a bounded `C¹` curve on `(0, η)` with this monotonicity, the signed sum can be
normalized by subtracting its right limit at zero. The result extends continuously
to zero with value zero and retains the same derivative bound on the open interval.
-/

public section

open Filter
open scoped Topology

namespace EuclideanSpace

/-- The linear functional summing oriented Euclidean coordinates. -/
noncomputable def orientedCoordinateSum {ι : Type*} [Fintype ι] (signs : ι → ℝ) :
    EuclideanSpace ℝ ι →L[ℝ] ℝ := ∑ i, signs i • EuclideanSpace.proj i

/-- The oriented coordinate sum evaluates as a finite weighted sum. -/
lemma orientedCoordinateSum_apply {ι : Type*} [Fintype ι] (signs : ι → ℝ)
    (z : EuclideanSpace ℝ ι) : orientedCoordinateSum signs z = ∑ i, signs i * z i := by
  -- Evaluate the linear functionals coordinate by coordinate.
  rw [orientedCoordinateSum, sum_apply]
  rfl

/-- The sum of the absolute Euclidean coordinates bounds the norm. -/
lemma norm_le_sum_absCoordinates {ι : Type*} [Fintype ι] (z : EuclideanSpace ℝ ι) :
    ‖z‖ ≤ ∑ i, |z i| := by
  -- Apply the triangle inequality in the standard orthonormal basis.
  let basis := EuclideanSpace.basisFun ι ℝ
  calc
    ‖z‖ = ‖∑ i, z i • basis i‖ :=
      congrArg norm (basis.sum_repr z).symm
    _ ≤ ∑ i, ‖z i • basis i‖ := norm_sum_le _ _
    _ = ∑ i, |z i| := Finset.sum_congr rfl fun i _ ↦ by
      rw [norm_smul, Real.norm_eq_abs, basis.norm_eq_one, mul_one]

/-- When the oriented coordinates of a curve are nondecreasing,
the derivative of their sum bounds the Euclidean speed. -/
lemma norm_le_derivOrientedCoordinateSum {ι : Type*} [Fintype ι]
    {γ : ℝ → EuclideanSpace ℝ ι} {signs : ι → ℝ} {t η : ℝ} {w : EuclideanSpace ℝ ι}
    (ht : t ∈ Set.Ioo 0 η) (hγ : HasDerivAt γ w t) (hsigns : ∀ i, |signs i| = 1)
    (hMono : ∀ i, MonotoneOn (fun u ↦ signs i * γ u i) (Set.Ioo 0 η)) :
    ‖w‖ ≤ deriv (orientedCoordinateSum signs ∘ γ) t := by
  -- Each oriented derivative is nonnegative and therefore equals the coordinate speed.
  have hCoord (i : ι) : signs i * w i = |w i| := by
    have hDeriv : HasDerivAt (fun u ↦ signs i * γ u i) (signs i * w i) t :=
      ((EuclideanSpace.proj i).hasFDerivAt.comp_hasDerivAt t hγ).const_mul _
    have hWithin := (hMono i).derivWithin_nonneg (x := t)
    rw [derivWithin_of_isOpen isOpen_Ioo ht, hDeriv.deriv] at hWithin
    rw [← abs_of_nonneg hWithin, abs_mul, hsigns i, one_mul]
  rw [((orientedCoordinateSum signs).hasFDerivAt.comp_hasDerivAt t hγ).deriv,
    orientedCoordinateSum_apply]
  simpa only [hCoord] using norm_le_sum_absCoordinates w

end EuclideanSpace

/-- A bounded nondecreasing function on a right interval
has a continuous normalization at zero, preserving its interior derivatives. -/
private lemma variationOfMonotoneOn {B : ℝ → ℝ} {η : ℝ} (hη : 0 < η)
    (hSmooth : ContDiffOn ℝ 1 B (Set.Ioo 0 η)) (hMono : MonotoneOn B (Set.Ioo 0 η))
    (hBdd : BddBelow (B '' Set.Ioo 0 η)) :
    ∃ A : ℝ → ℝ, A 0 = 0 ∧ ContinuousOn A (Set.Ico 0 η) ∧
      ContDiffOn ℝ 1 A (Set.Ioo 0 η) ∧ Set.EqOn (deriv A) (deriv B) (Set.Ioo 0 η) := by
  let b := sInf (B '' Set.Ioo 0 η)
  let A (t : ℝ) := if t = 0 then 0 else B t - b
  have hEq : Set.EqOn A (fun t ↦ B t - b) (Set.Ioo 0 η) := fun t ht ↦ ite_eq_right ht.1.ne'
  have hA : ContDiffOn ℝ 1 A (Set.Ioo 0 η) := (hSmooth.sub contDiffOn_const).congr hEq
  have hzero : A 0 = 0 := ite_eq_left rfl
  refine ⟨A, hzero, ?_, hA, ?_⟩
  · -- The extension is continuous at zero by monotone convergence to the infimum.
    intro t ht
    rcases ht.1.eq_or_lt with heq | hpos
    · subst t
      rw [← Set.Ioo_insert_left hη, continuousWithinAt_insert_self, ContinuousWithinAt, hzero]
      have hLim : Tendsto B (𝓝[>] (0 : ℝ)) (𝓝 b) :=
        hMono.tendsto_nhdsWithin_Ioo_right (Set.nonempty_Ioo.mpr hη) hBdd
      have hDiff : Tendsto (fun u ↦ B u - b) (𝓝[Set.Ioo 0 η] (0 : ℝ)) (𝓝 0) := by
        have hFilter : 𝓝[Set.Ioo 0 η] (0 : ℝ) ≤ 𝓝[>] (0 : ℝ) :=
          nhdsWithin_mono _ Set.Ioo_subset_Ioi_self
        simpa only [sub_self] using (hLim.sub_const b).mono_left hFilter
      exact hDiff.congr' (hEq.eventuallyEq_of_mem self_mem_nhdsWithin).symm
    · exact (hA.continuousOn t ⟨hpos, ht.2⟩).continuousAt
        (isOpen_Ioo.mem_nhds ⟨hpos, ht.2⟩) |>.continuousWithinAt
  · -- On the open interval, subtracting a constant does not change the derivative.
    intro t ht
    rw [(hEq.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht)).deriv_eq]
    exact deriv_sub_const _

namespace EuclideanSpace

/-- A bounded Euclidean curve with monotone oriented coordinates
has a normalized variation whose derivative dominates its speed. -/
lemma variationOfMonotoneCoordinates {ι : Type*} [Fintype ι]
    {γ : ℝ → EuclideanSpace ℝ ι} {signs : ι → ℝ} {η R : ℝ} {x : EuclideanSpace ℝ ι}
    (hη : 0 < η) (hSmooth : ContDiffOn ℝ 1 γ (Set.Ioo 0 η)) (hsigns : ∀ i, |signs i| = 1)
    (hMono : ∀ i, MonotoneOn (fun u ↦ signs i * γ u i) (Set.Ioo 0 η))
    (hBall : Set.MapsTo γ (Set.Ioo 0 η) (Metric.closedBall x R)) :
    ∃ A : ℝ → ℝ, A 0 = 0 ∧ ContinuousOn A (Set.Ico 0 η) ∧
      ContDiffOn ℝ 1 A (Set.Ioo 0 η) ∧
      Set.EqOn (deriv A) (deriv (orientedCoordinateSum signs ∘ γ)) (Set.Ioo 0 η) ∧
      ∀ t ∈ Set.Ioo 0 η, ∀ {w}, HasDerivAt γ w t → ‖w‖ ≤ deriv A t := by
  let projection := orientedCoordinateSum signs
  let variation := projection ∘ γ
  -- The sum is increasing and bounded by the image of a compact ball.
  have hVariation : ContDiffOn ℝ 1 variation (Set.Ioo 0 η) :=
    projection.contDiff.comp_contDiffOn hSmooth
  have hMonoSum : MonotoneOn variation (Set.Ioo 0 η) := by
    intro s hs t ht hst
    simp only [variation, projection, Function.comp_apply, orientedCoordinateSum_apply]
    exact Finset.sum_le_sum fun i _ ↦ hMono i hs ht hst
  have hSubset : variation '' Set.Ioo 0 η ⊆ projection '' Metric.closedBall x R := by
    rintro _ ⟨t, ht, rfl⟩
    exact Set.mem_image_of_mem projection (hBall ht)
  have hBdd := ((isCompact_closedBall x R).bddBelow_image projection.continuous.continuousOn).mono
    hSubset
  -- Normalize at zero and transfer the interior speed bound unchanged.
  obtain ⟨A, hA0, hA, hSmoothA, hDeriv⟩ := variationOfMonotoneOn hη hVariation hMonoSum hBdd
  refine ⟨A, hA0, hA, hSmoothA, hDeriv, ?_⟩
  intro t ht w hw
  rw [hDeriv ht]
  exact norm_le_derivOrientedCoordinateSum ht hw hsigns hMono

end EuclideanSpace
