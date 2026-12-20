/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, ReasBook, Yifan Bai, Wanli Ma, Zichen Wang
Integration reference: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Distribution.BoundedVariation.Embedding
public import ReasLib.Analysis.Distribution.TotalVariation.BoundedSets
public import ReasLib.MeasureTheory.Function.LpBidual

import Mathlib.Analysis.LocallyConvex.WeakSpace
import Mathlib.Analysis.Normed.Module.WeakDual
import ReasLib.MeasureTheory.Function.LpPairing

/-!
# Weak and weak-* compactness of BV images

On a finite-measure Euclidean domain in dimension greater than one, the canonical
weak-to-weak-star bidual map of critical `Lp` has closed range. This gives weak
compactness of the closure of each zero-centered norm closed ball. The BV
Sobolev bounds give weak relative compactness at the finite critical exponent
and weak-* relative compactness under the L∞–L¹ pairing in dimension one.
-/

public section

open scoped ENNReal

namespace VariationalRegularization.BVCompactness

variable {d : ℕ} {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
  [MeasureTheory.IsFiniteMeasure (domainMeasure Ω)]

/-- Pulling back the weak image of a zero-centered norm closed ball in critical `Lp`
along the injective weak-space map recovers the same norm-bounded set. -/
lemma isBounded_preimage_criticalLp_closedBall (h1d : 1 < d) (C : ℝ) :
    Bornology.IsBounded
      ((toWeakSpace ℝ (criticalLpSpace Ω (Nat.le_of_lt h1d))) ⁻¹'
        (toWeakSpace ℝ (criticalLpSpace Ω (Nat.le_of_lt h1d)) ''
          Metric.closedBall (0 : criticalLpSpace Ω (Nat.le_of_lt h1d)) C)) := by
  rw [Set.preimage_image_eq _ (toWeakSpace ℝ (criticalLpSpace Ω (Nat.le_of_lt h1d))).injective]
  exact Metric.isBounded_closedBall

/-- A zero-centered norm closed ball in critical `Lp` is weakly closed because the
norm and weak closures of a convex set agree. -/
lemma isClosed_weakImage_criticalLp_closedBall (h1d : 1 < d) (C : ℝ) :
    IsClosed
      (toWeakSpace ℝ (criticalLpSpace Ω (Nat.le_of_lt h1d)) ''
        Metric.closedBall (0 : criticalLpSpace Ω (Nat.le_of_lt h1d)) C) := by
  have hconvex : Convex ℝ (Metric.closedBall (0 : criticalLpSpace Ω (Nat.le_of_lt h1d)) C) :=
    convex_closedBall _ _
  apply isClosed_of_closure_subset
  rw [← hconvex.toWeakSpace_closure ℝ, Metric.isClosed_closedBall.closure_eq]

/-- On a finite-measure domain in dimension greater than one, the canonical map
from weak critical `Lp` into its weak-star bidual has closed range. -/
lemma isClosed_range_criticalLp_bidual (h1d : 1 < d) :
    IsClosed (Set.range (NormedSpace.inclusionInDoubleDualWeak ℝ
      (criticalLpSpace Ω (Nat.le_of_lt h1d)))) := by
  have hreal := (criticalExponent_toReal_holderConjugate h1d).symm
  have hp : criticalExponent d ≠ ⊤ := by
    intro h
    have hpos := hreal.pos
    simp only [h, ENNReal.toReal_top, lt_self_iff_false] at hpos
  have hq : (d : ENNReal) ≠ ⊤ := by simp
  exact @MeasureTheory.Lp.isClosed_range_inclusionInDoubleDualWeak _ _ (domainMeasure Ω)
    inferInstance (criticalExponent d) (d : ENNReal)
    (factOneLeCriticalExponent (Nat.le_of_lt h1d)) ⟨by exact_mod_cast h1d.le⟩
    (criticalExponent_holderConjugate h1d) hp hq hreal

/-- The weak-star closure of the canonical bidual image of any subset of weak
critical `Lp` lies in the range of the bidual map. -/
lemma closure_criticalLp_bidual_image_subset_range (h1d : 1 < d)
    (S : Set (WeakSpace ℝ (criticalLpSpace Ω (Nat.le_of_lt h1d)))) :
    closure
        (NormedSpace.inclusionInDoubleDualWeak ℝ (criticalLpSpace Ω (Nat.le_of_lt h1d)) '' S) ⊆
      Set.range (NormedSpace.inclusionInDoubleDualWeak ℝ (criticalLpSpace Ω (Nat.le_of_lt h1d))) := by
  exact closure_minimal (Set.image_subset_range _ _) (isClosed_range_criticalLp_bidual h1d)

/-- On a finite-measure domain in dimension greater than one, the weak closure of
every zero-centered norm closed ball in critical `Lp` is compact. -/
lemma isCompact_closure_weakImage_criticalLp_closedBall (h1d : 1 < d) (C : ℝ) :
    IsCompact (closure
      (toWeakSpace ℝ (criticalLpSpace Ω (Nat.le_of_lt h1d)) ''
        Metric.closedBall (0 : criticalLpSpace Ω (Nat.le_of_lt h1d)) C)) := by
  exact NormedSpace.isCompact_closure_of_isBounded
    (𝕜 := ℝ) (X := criticalLpSpace Ω (Nat.le_of_lt h1d)) _
    (isBounded_preimage_criticalLp_closedBall (Ω := Ω) h1d C)
    (closure_criticalLp_bidual_image_subset_range h1d _)

/-- On a bounded open domain of finite measure with bounded BV extension in dimension
`d > 1`, the critical weak image of a BV closed ball lies in the weak image of a
zero-centered critical Lᵖ norm ball of nonnegative radius. -/
lemma criticalWeakImage_closedBall_subset
    (h1d : 1 < d)
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    [HasBoundedBVExtension Ω]
    (R : ℝ) :
    ∃ C : ℝ,
      0 ≤ C ∧
      criticalWeakImage h1d hΩ (Metric.closedBall (0 : BV Ω) R) ⊆
        toWeakSpace ℝ (criticalLpSpace Ω (Nat.le_of_lt h1d)) ''
          Metric.closedBall (0 : criticalLpSpace Ω (Nat.le_of_lt h1d)) C := by
  -- Isolate the easy quantitative consequence of the exact critical bound before
  -- attacking weak compactness of the closure.
  rcases criticalClosedBall_exactBound (d := d) (Ω := Ω) h1d hΩ R with ⟨C, hC_nonneg, hC⟩
  refine ⟨C, hC_nonneg, ?_⟩
  intro z hz
  rcases hz with ⟨y, hy, rfl⟩
  rcases hy with ⟨u, hu, rfl⟩
  refine ⟨toCriticalLp (d := d) (Ω := Ω) (Nat.le_of_lt h1d) hΩ u, ?_, rfl⟩
  -- Unfold the canonical `Lp` packaging once so the exact critical `eLpNorm` estimate becomes a
  -- closed-ball norm bound.
  rw [Metric.mem_closedBall, dist_zero_right]
  have htoCritical_fun :
      ((toCriticalLp (d := d) (Ω := Ω) (Nat.le_of_lt h1d) hΩ u :
          criticalLpSpace Ω (Nat.le_of_lt h1d)) :
          EuclideanSpace ℝ (Fin d) → ℝ) =
        (u.toL1 : EuclideanSpace ℝ (Fin d) → ℝ) := by
    -- The critical-space representative and the canonical `L¹` representative are the same
    -- function once we forget the `Lp` packaging.
    exact
      congrArg
        (fun z : (EuclideanSpace ℝ (Fin d)) →ₘ[domainMeasure Ω] ℝ =>
          (z : EuclideanSpace ℝ (Fin d) → ℝ))
        (toCriticalLp_toAEEqFun (d := d) (Ω := Ω) (Nat.le_of_lt h1d) hΩ u)
  have hnorm :
      ‖toCriticalLp (d := d) (Ω := Ω) (Nat.le_of_lt h1d) hΩ u‖ =
        ENNReal.toReal
          (MeasureTheory.eLpNorm u.toL1 (criticalExponent d) (domainMeasure Ω)) := by
    -- Rewrite the `Lp` norm through the pointwise representative supplied by
    -- `toCriticalLp_toAEEqFun`.
    rw [MeasureTheory.Lp.norm_def]
    refine congrArg ENNReal.toReal ?_
    apply MeasureTheory.eLpNorm_congr_ae
    exact Filter.Eventually.of_forall (congrFun htoCritical_fun)
  rw [hnorm]
  exact ENNReal.toReal_le_of_le_ofReal hC_nonneg (hC hu)

/-- On a bounded open domain of finite measure with bounded BV extension in dimension
`d > 1`, the preimage of the critical weak image of a BV closed ball under
`toWeakSpace` is bounded in the critical Lᵖ norm. -/
lemma isBounded_preimage_criticalWeakImage_closedBall
    (h1d : 1 < d)
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    [HasBoundedBVExtension Ω]
    (R : ℝ) :
    Bornology.IsBounded
      (((toWeakSpace ℝ (criticalLpSpace Ω (Nat.le_of_lt h1d))) ⁻¹'
        criticalWeakImage h1d hΩ (Metric.closedBall (0 : BV Ω) R)) : Set
          (criticalLpSpace Ω (Nat.le_of_lt h1d))) := by
  obtain ⟨C, _, hsubset⟩ := criticalWeakImage_closedBall_subset h1d hΩ R
  exact (isBounded_preimage_criticalLp_closedBall (Ω := Ω) h1d C).subset
    (Set.preimage_mono hsubset)

/-- On a bounded open domain of finite measure with bounded BV extension in dimension
`d > 1`, the critical Lᵖ image of a BV closed ball has compact closure in the weak topology. -/
lemma isCompact_closure_criticalWeakImage_closedBall
    (h1d : 1 < d)
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    [HasBoundedBVExtension Ω]
    (R : ℝ) :
    IsCompact
      (closure
        (criticalWeakImage h1d hΩ (Metric.closedBall (0 : BV Ω) R))) := by
  rcases
      criticalWeakImage_closedBall_subset
        (d := d) (Ω := Ω) h1d hΩ R with
    ⟨C, _hC_nonneg, hsubset⟩
  -- The exact critical bound places the weak image inside one weak closed ball, so the canonical
  -- support owner closes the compactness argument directly.
  exact
    (isCompact_closure_weakImage_criticalLp_closedBall (d := d) (Ω := Ω) h1d C).of_isClosed_subset
      isClosed_closure (closure_mono hsubset)

/-- On a bounded open domain of finite measure with bounded BV extension in dimension
`d > 1`, a BV-bounded family has compact closure in the weak topology of critical Lᵖ. -/
theorem isCompact_closure_criticalWeakImage
    (h1d : 1 < d)
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    [HasBoundedBVExtension Ω]
    (S : Set (BV Ω))
    (hS : IsBVBounded (BV.toL1 '' S)) :
    IsCompact (closure (criticalWeakImage h1d hΩ S)) := by
  -- The critical clause uses the same closed-ball reduction, now on the
  -- canonical weak image surface exposed by the owner file.
  rcases BV.subset_closedBall_of_isBVBounded S hS with ⟨R, hR⟩
  have hmono :
      criticalWeakImage h1d hΩ S ⊆
        criticalWeakImage h1d hΩ (Metric.closedBall (0 : BV Ω) R) := by
    -- Consume the exposed weak-image monotonicity theorem directly.
    exact criticalWeakImage_mono (d := d) (Ω := Ω) h1d hΩ hR
  -- Compactness of the closed-ball image transfers to the closed subset cut out by `S`.
  exact
    (isCompact_closure_criticalWeakImage_closedBall (d := d) (Ω := Ω) h1d hΩ R).of_isClosed_subset
      isClosed_closure (closure_mono hmono)

section OneDimensional

variable {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 1))}

private lemma endpointWeakStarImage_subset_closedBall_of_dualBound
    [MeasureTheory.IsFiniteMeasure (domainMeasure Ω)]
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 1))))
    [HasBoundedBVExtension Ω]
    {S : Set (BV Ω)}
    {R : ℝ}
    (hR :
      ∀ ⦃u : BV Ω⦄, u ∈ S →
        ‖(endpointWeakStarOfLp (toEndpointLp hΩ u)).toStrongDual‖ ≤ R) :
    endpointWeakStarImage hΩ S ⊆
      WeakDual.toStrongDual ⁻¹'
        Metric.closedBall
          (0 : StrongDual ℝ (MeasureTheory.Lp ℝ 1 (domainMeasure Ω))) R := by
  intro z hz
  rcases hz with ⟨w, hw, rfl⟩
  rcases hw with ⟨u, hu, rfl⟩
  -- The chosen endpoint witness already satisfies the advertised strong-dual norm bound.
  simpa [Metric.mem_closedBall, dist_zero_right] using hR hu

private lemma endpointWeakStarImage_compact_of_subset_closedBall
    [MeasureTheory.IsFiniteMeasure (domainMeasure Ω)]
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 1))))
    [HasBoundedBVExtension Ω]
    {S : Set (BV Ω)}
    {R : ℝ}
    (hsubset :
      endpointWeakStarImage hΩ S ⊆
        WeakDual.toStrongDual ⁻¹'
          Metric.closedBall
            (0 : StrongDual ℝ (MeasureTheory.Lp ℝ 1 (domainMeasure Ω))) R) :
    IsCompact (closure (endpointWeakStarImage hΩ S)) := by
  -- Banach-Alaoglu gives compactness of the ambient weak-* closed ball.
  exact
    (WeakDual.isCompact_closedBall
        (𝕜 := ℝ)
        (E := MeasureTheory.Lp ℝ 1 (domainMeasure Ω))
        (0 : StrongDual ℝ (MeasureTheory.Lp ℝ 1 (domainMeasure Ω))) R).of_isClosed_subset
      isClosed_closure
      (closure_minimal hsubset
        (WeakDual.isClosed_closedBall
          (𝕜 := ℝ)
          (E := MeasureTheory.Lp ℝ 1 (domainMeasure Ω))
          (0 : StrongDual ℝ (MeasureTheory.Lp ℝ 1 (domainMeasure Ω))) R))

/-- On a bounded open subset of the line of finite measure with bounded BV extension,
the L∞ representatives of a BV closed ball define a uniformly norm-bounded family
of functionals on L¹ under the multiplication pairing. -/
lemma endpointClosedBall_dualBound
    [MeasureTheory.IsFiniteMeasure (domainMeasure Ω)]
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 1))))
    [HasBoundedBVExtension Ω]
    (R : ℝ) :
    ∃ C : ℝ,
      0 ≤ C ∧
      ∀ ⦃u : BV Ω⦄, u ∈ Metric.closedBall (0 : BV Ω) R →
        ‖(endpointWeakStarOfLp (toEndpointLp hΩ u)).toStrongDual‖ ≤ C := by
  -- Reuse the quantitative endpoint a.e. bound, then pass it through the canonical `L∞` pairing.
  rcases endpointClosedBall_aeBound (Ω := Ω) hΩ R with ⟨C, hC_nonneg, hC⟩
  refine ⟨C, hC_nonneg, ?_⟩
  intro u hu
  have htoEndpoint_fun :
      ((toEndpointLp (Ω := Ω) hΩ u : MeasureTheory.Lp ℝ ⊤ (domainMeasure Ω)) :
          EuclideanSpace ℝ (Fin 1) → ℝ) =
        (u.toL1 : EuclideanSpace ℝ (Fin 1) → ℝ) := by
    exact
      congrArg
        (fun z : (EuclideanSpace ℝ (Fin 1)) →ₘ[domainMeasure Ω] ℝ =>
          (z : EuclideanSpace ℝ (Fin 1) → ℝ))
        (toEndpointLp_toAEEqFun (Ω := Ω) hΩ u)
  have htoEndpoint_ae :
      ((toEndpointLp (Ω := Ω) hΩ u : MeasureTheory.Lp ℝ ⊤ (domainMeasure Ω)) :
          EuclideanSpace ℝ (Fin 1) → ℝ) =ᵐ[domainMeasure Ω] u.toL1 := by
    -- The exposed `AEEqFun` bridge identifies the endpoint representative with `u.toL1`.
    exact Filter.Eventually.of_forall (congrFun htoEndpoint_fun)
  have hnorm_endpoint : ‖toEndpointLp (Ω := Ω) hΩ u‖ ≤ C := by
    -- Transfer the a.e. pointwise bound from `u.toL1` to the packaged endpoint representative.
    have hnorm_endpoint' :=
      MeasureTheory.Lp.norm_le_of_ae_bound
        (f := toEndpointLp (Ω := Ω) hΩ u) hC_nonneg ?_
    · simpa using hnorm_endpoint'
    filter_upwards [htoEndpoint_ae, hC hu] with x hx_eq hx_bound
    simpa [hx_eq] using hx_bound
  let f := toEndpointLp hΩ u
  have hpair :
      (endpointWeakStarOfLp f).toStrongDual =
        ((ContinuousLinearMap.mul ℝ ℝ).lpPairing (domainMeasure Ω) (⊤ : ENNReal) 1 f) := by
    ext g
    rw [WeakDual.toStrongDual_apply, endpointWeakStarOfLp_apply]
  rw [hpair]
  exact (ContinuousLinearMap.norm_mul_lpPairing_le (domainMeasure Ω) ⊤ 1 f).trans hnorm_endpoint

/-- On a bounded open subset of the line of finite measure with bounded BV extension,
the image of a BV closed ball under the L∞–L¹ pairing has weak-* compact closure. -/
lemma isCompact_closure_endpointWeakStarImage_closedBall
    [MeasureTheory.IsFiniteMeasure (domainMeasure Ω)]
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 1))))
    [HasBoundedBVExtension Ω]
    (R : ℝ) :
    IsCompact
      (closure
        (endpointWeakStarImage hΩ (Metric.closedBall (0 : BV Ω) R))) := by
  -- The Banach-Alaoglu step now only consumes the closed-ball dual bound, which
  -- is packaged separately from the endpoint compactness endgame.
  rcases endpointClosedBall_dualBound (Ω := Ω) hΩ R with ⟨C, _, hC⟩
  refine endpointWeakStarImage_compact_of_subset_closedBall (Ω := Ω) (R := C) hΩ ?_
  refine endpointWeakStarImage_subset_closedBall_of_dualBound (Ω := Ω) (R := C) hΩ ?_
  intro u hu
  exact hC hu

/-- On a bounded open subset of the line of finite measure with bounded BV extension,
a BV-bounded family has weak-* compact closure under the L∞–L¹ pairing at the
one-dimensional critical exponent `∞`. -/
theorem isCompact_closure_endpointWeakStarImage
    [MeasureTheory.IsFiniteMeasure (domainMeasure Ω)]
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 1))))
    [HasBoundedBVExtension Ω]
    (S : Set (BV Ω))
    (hS : IsBVBounded (BV.toL1 '' S)) :
    IsCompact (closure (endpointWeakStarImage hΩ S)) := by
  -- The one-dimensional endpoint also reduces to one BV closed ball and then
  -- uses the owner-side monotonicity theorem on the weak-* image surface.
  rcases BV.subset_closedBall_of_isBVBounded S hS with ⟨R, hR⟩
  have hmono :
      endpointWeakStarImage hΩ S ⊆
        endpointWeakStarImage hΩ (Metric.closedBall (0 : BV Ω) R) := by
    -- The endpoint surface already exposes the required monotonicity theorem.
    exact endpointWeakStarImage_mono (Ω := Ω) hΩ hR
  -- The endpoint closed-ball compactness owner finishes the weak-* compactness claim.
  exact
    (isCompact_closure_endpointWeakStarImage_closedBall (Ω := Ω) hΩ R).of_isClosed_subset
      isClosed_closure (closure_mono hmono)

end OneDimensional

end VariationalRegularization.BVCompactness
