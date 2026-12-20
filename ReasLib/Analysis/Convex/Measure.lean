/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Convex.Continuous
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import ReasLib.Analysis.Convex.Deriv
import ReasLib.Analysis.Convex.Topology
import Mathlib.Topology.Order.Monotone

/-!
# Measurability and almost-everywhere differentiability of convex functions

A real-valued convex function on an interval is Borel measurable on the interval
and differentiable almost everywhere for Lebesgue measure restricted to it.
The differentiability argument uses monotonicity of the left derivative.
On an open convex domain in a finite-dimensional real normed space, continuity
also gives Borel measurability of the restriction.
-/

public section

open MeasureTheory Set
open scoped Topology

namespace ConvexOn

variable {I : Set ℝ} {φ : ℝ → ℝ}

/-- A convex real-valued function on an interval is Borel measurable for the subspace Borel
structure on that interval. -/
-- Proof sketch: Use continuity on `interior I`, then extend measurability across the at-most
-- two boundary points of an interval to obtain measurability on the whole subtype `I`.
theorem measurable_restrict
    (hφ : ConvexOn ℝ I φ) :
    Measurable (domRestrict I φ) := by
  classical
  let bad : Set I := {z | (z : ℝ) ∉ interior I}
  let ψ : ℝ → ℝ := Set.piecewise (interior I) φ (fun _ ↦ 0)
  have hbad : bad.Finite := by
    have himage : Subtype.val '' bad = I \ interior I := by
      ext x
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨z.2, hz⟩
      · intro hx
        refine ⟨⟨x, hx.1⟩, ?_, rfl⟩
        simpa [bad] using hx.2
    refine Set.Finite.of_finite_image ?_ (Set.injOn_of_injective Subtype.val_injective)
    · simpa [himage] using (hφ.1.finite_diff_interior)
  have hψ : Measurable ψ := by
    -- The interior part is continuous by convexity, and the complement is constant.
    exact hφ.continuousOn_interior.measurable_piecewise continuousOn_const measurableSet_interior
  refine measurable_of_measurable_on_compl_finite bad hbad ?_
  have hψsub : Measurable fun z : ↥(badᶜ) ↦ ψ z := by
    exact hψ.comp (measurable_subtype_coe.comp measurable_subtype_coe)
  convert hψsub using 1
  ext z
  have hzInterior : ((z : I) : ℝ) ∈ interior I := by
    have hzNotBad : (z : I) ∉ bad := z.2
    simpa [bad] using hzNotBad
  change φ ((z : I) : ℝ) = ψ ((z : I) : ℝ)
  simp [ψ, hzInterior]

/-- A convex function on an interval is differentiable almost everywhere on that interval. -/
-- The monotone left derivative has only countably many discontinuities on the interior.
-- Outside those points and the finitely many included endpoints, the one-sided derivatives
-- coincide and the function is differentiable.
theorem ae_differentiableAt
    (hφ : ConvexOn ℝ I φ) :
    ∀ᵐ x ∂(volume.restrict I), DifferentiableAt ℝ φ x := by
  let bad :
      Set ℝ := {x ∈ interior I |
        ¬ ContinuousWithinAt (fun z ↦ derivWithin φ (Iio z) z) (interior I) x}
  have hbadCount : bad.Countable :=
    (hφ.monotoneOn_leftDeriv).countable_not_continuousWithinAt
  have hbadAE : ∀ᵐ x ∂volume, x ∉ bad := by
    rw [ae_iff]
    simpa [bad] using (hbadCount.measure_zero volume)
  have hInteriorAE : ∀ᵐ x ∂(volume.restrict I), x ∈ interior I := by
    rw [ae_iff]
    change (volume.restrict I) (interior I)ᶜ = 0
    rw [Measure.restrict_apply measurableSet_interior.compl]
    simpa [Set.sdiff_eq, inter_assoc, inter_left_comm, inter_comm] using
      ((hφ.1.finite_diff_interior).countable.measure_zero volume)
  have hbadAERestrict : ∀ᵐ x ∂(volume.restrict I), x ∉ bad :=
    ae_restrict_of_ae hbadAE
  filter_upwards [hInteriorAE, hbadAERestrict] with x hxInterior hxBad
  have hcontWithin :
      ContinuousWithinAt (fun z ↦ derivWithin φ (Iio z) z) (interior I) x := by
    by_contra hnot
    exact hxBad ⟨hxInterior, hnot⟩
  have hcontAt :
      ContinuousAt (fun z ↦ derivWithin φ (Iio z) z) x := by
    exact (continuousWithinAt_iff_continuousAt (isOpen_interior.mem_nhds hxInterior)).1 hcontWithin
  have hEq :
      derivWithin φ (Iio x) x = derivWithin φ (Ioi x) x :=
    leftDeriv_eq_rightDeriv_of_continuousAt_leftDeriv hφ hxInterior hcontAt
  exact (differentiableAt_iff_leftDeriv_eq_rightDeriv hφ hxInterior).2 hEq


/-- A convex real-valued function on an open subset of a finite-dimensional real normed space
is measurable for the subspace Borel structure on its domain. -/
theorem measurable_restrict_of_isOpen {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {G : Set E} {φ : E → ℝ}
    (hG_open : IsOpen G) (hφ : ConvexOn ℝ G φ) :
    Measurable (domRestrict G φ) :=
  (hφ.continuousOn hG_open).domRestrict.measurable

end ConvexOn
