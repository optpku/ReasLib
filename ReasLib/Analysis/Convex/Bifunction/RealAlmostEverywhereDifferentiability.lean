/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Bifunction.RealGradient
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Tactic

/-!
# Almost-everywhere differentiability of real concave-convex bifunctions

A real-valued bifunction that is concave in the first variable and convex in the
second is jointly differentiable almost everywhere on a product of open convex
sets in finite-dimensional coordinate spaces. Its differentiability locus is
dense in the product, and its gradient in concatenated coordinates is continuous
on that locus.

Local Lipschitz bounds allow Rademacher's theorem to be applied on balls. A
countable cover then gives a Lebesgue-null exceptional set in the product.
-/

public section

open scoped Topology Pointwise

namespace Bifunction

private theorem volume_nondifferentiable_packedRealKernel_on_ball
    {m n : ℕ}
    {C : Set (Fin m → ℝ)} {D : Set (Fin n → ℝ)}
    {K : (Fin m → ℝ) → (Fin n → ℝ) → ℝ}
    (hC_open : IsOpen C) (hD_open : IsOpen D)
    (hC_conv : Convex ℝ C) (hD_conv : Convex ℝ D)
    (hK : IsRealConcaveConvexOn C D K)
    (c : (Fin m → ℝ) × (Fin n → ℝ)) {r : ℝ} (hr : 0 < r)
    (hclosedSub : Metric.closedBall c (2 * r) ⊆ C ×ˢ D) :
    MeasureTheory.volume
        (Metric.ball c r \
          {p | p ∈ C ×ˢ D ∧
            DifferentiableAt ℝ (Bifunction.packedRealKernel K) (Fin.append p.1 p.2)}) = 0 := by
  let S : Set ((Fin m → ℝ) × (Fin n → ℝ)) := Metric.closedBall c (2 * r)
  have hSsub : S ⊆ C ×ˢ D := by
    simpa [S] using hclosedSub
  have hBounded : Function.PointwiseBoundedOn
      (fun _ : PUnit.{1} => Function.uncurry K) (C ×ˢ D) := by
    intro p _
    simpa [Set.range_const] using
      (Bornology.isBounded_singleton (s := ({Function.uncurry K p} : Set ℝ)))
  obtain ⟨L, hL⟩ := equiLipschitzOn_pi_of_pointwiseBounded
    hC_open hD_open hC_conv hD_conv (fun _ : PUnit.{1} => hK) hBounded
    S hSsub Metric.isClosed_closedBall (isCompact_closedBall c (2 * r)).isBounded
  have hLip : LipschitzOnWith L (Function.uncurry K) S := hL PUnit.unit
  have hHaar : MeasureTheory.Measure.IsAddHaarMeasure
      (MeasureTheory.volume : MeasureTheory.Measure ((Fin m → ℝ) × (Fin n → ℝ))) :=
    @MeasureTheory.Measure.prod.instIsAddHaarMeasure
      (Fin m → ℝ) inferInstance inferInstance inferInstance
      (Fin n → ℝ) inferInstance inferInstance inferInstance
      MeasureTheory.volume MeasureTheory.volume
      (MeasureTheory.isAddHaarMeasure_volume_pi (Fin m))
      (MeasureTheory.isAddHaarMeasure_volume_pi (Fin n))
      inferInstance inferInstance inferInstance
  have hAErestrict :
      ∀ᵐ p ∂(MeasureTheory.volume.restrict S), DifferentiableWithinAt ℝ (Function.uncurry K) S p :=
    @LipschitzOnWith.ae_differentiableWithinAt
      (E := (Fin m → ℝ) × (Fin n → ℝ)) (F := ℝ) (C := L) (s := S)
      (μ := MeasureTheory.volume) (f := Function.uncurry K)
      inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance
      inferInstance inferInstance hHaar hLip Metric.isClosed_closedBall.measurableSet
  have hAE :
      ∀ᵐ p ∂(MeasureTheory.volume :
        MeasureTheory.Measure ((Fin m → ℝ) × (Fin n → ℝ))),
        p ∈ S → DifferentiableWithinAt ℝ (Function.uncurry K) S p :=
    (MeasureTheory.ae_restrict_iff' Metric.isClosed_closedBall.measurableSet).1 hAErestrict
  let badS : Set ((Fin m → ℝ) × (Fin n → ℝ)) :=
    {p | p ∈ S ∧ ¬ DifferentiableWithinAt ℝ (Function.uncurry K) S p}
  have hBadNull : MeasureTheory.volume badS = 0 := by
    have hBadCompl :
        ∀ᵐ p ∂(MeasureTheory.volume :
          MeasureTheory.Measure ((Fin m → ℝ) × (Fin n → ℝ))), p ∉ badS := by
      simpa [badS] using hAE
    exact (MeasureTheory.compl_mem_ae_iff).mp hBadCompl
  have hsubsetBad :
      Metric.ball c r \
          {p | p ∈ C ×ˢ D ∧
            DifferentiableAt ℝ (Bifunction.packedRealKernel K) (Fin.append p.1 p.2)} ⊆
        badS := by
    intro p hp
    constructor
    · have hpdist : dist p c < r := hp.1
      have : dist p c ≤ 2 * r := by
        linarith
      simpa [S] using this
    · by_contra hpDiff
      have hSNhds : S ∈ 𝓝 p := by
        have hpdist : dist p c < 2 * r := by
          have hpdist' : dist p c < r := hp.1
          linarith
        exact Metric.closedBall_mem_nhds_of_mem (by simpa [Metric.mem_ball] using hpdist)
      have hpS : p ∈ S := by
        have hpdist : dist p c < r := hp.1
        have : dist p c ≤ 2 * r := by
          linarith
        simpa [S] using this
      have hpDiffAt : DifferentiableAt ℝ (Function.uncurry K) p :=
        hpDiff.differentiableAt hSNhds
      have hpPacked :
          DifferentiableAt ℝ (Bifunction.packedRealKernel K) (Fin.append p.1 p.2) :=
        (Bifunction.uncurriedDifferentiableAt_iff_packedRealDifferentiableAt
          (K := K) (u := p.1) (v := p.2)).1 hpDiffAt
      exact hp.2 ⟨hSsub hpS, hpPacked⟩
  exact MeasureTheory.measure_mono_null hsubsetBad hBadNull

/-- For a real concave-convex kernel `K` on an open convex rectangle `C × D`, let `E` be its
differentiability locus in the rectangle. Then `E` is dense in `C × D`, the complement `(C × D) \ E` has Lebesgue measure
zero, and the gradient mapping is continuous on `E`. The differentiability and gradient are
expressed below via the packed map `z ↦ K(z₁, z₂)` on `ℝ^(m+n)`, which is equivalent to
differentiability of `K` on the product space. -/
theorem dense_nullComplement_continuous_packedRealGradientAt
    {m n : ℕ}
    {C : Set (Fin m → ℝ)} {D : Set (Fin n → ℝ)}
    {K : (Fin m → ℝ) → (Fin n → ℝ) → ℝ}
    (hC_open : IsOpen C) (hD_open : IsOpen D)
    (hC_conv : Convex ℝ C) (hD_conv : Convex ℝ D)
    (hK : IsRealConcaveConvexOn C D K) :
    let E : Set ((Fin m → ℝ) × (Fin n → ℝ)) :=
      {p | p ∈ C ×ˢ D ∧ DifferentiableAt ℝ (packedRealKernel K) (Fin.append p.1 p.2)}
    C ×ˢ D ⊆ closure E ∧
      MeasureTheory.volume ((C ×ˢ D) \ E) = 0 ∧
      Continuous (fun p : {p // p ∈ E} => packedRealGradientAt K p.1.1 p.1.2) := by
  classical
  intro E
  have hNull : MeasureTheory.volume ((C ×ˢ D) \ E) = 0 := by
    -- Local Lipschitz control gives null exceptional sets on a countable ball cover.
    let centers : Nat → ((Fin m → ℝ) × (Fin n → ℝ)) :=
      TopologicalSpace.denseSeq ((Fin m → ℝ) × (Fin n → ℝ))
    let A : Nat × Nat → Set ((Fin m → ℝ) × (Fin n → ℝ)) := fun p =>
      let c := centers p.1
      let r : ℝ := 1 / (p.2 + 1 : ℝ)
      if Metric.closedBall c (2 * r) ⊆ C ×ˢ D then Metric.ball c r else ∅
    have hOpenProd : IsOpen (C ×ˢ D) := hC_open.prod hD_open
    have hCover : C ×ˢ D ⊆ ⋃ p : Nat × Nat, A p := by
      intro x hxCD
      rcases Metric.mem_nhds_iff.mp (hOpenProd.mem_nhds hxCD) with ⟨R, hRpos, hBallSub⟩
      obtain ⟨m0, hm0⟩ := exists_nat_one_div_lt (show 0 < R / 4 by linarith)
      have hr0 : 0 < (1 / (m0 + 1 : ℝ)) := by positivity
      obtain ⟨k, hk⟩ :=
        (TopologicalSpace.denseRange_denseSeq
          (α := (Fin m → ℝ) × (Fin n → ℝ))).exists_dist_lt
            (x := x) (ε := 1 / (m0 + 1 : ℝ)) hr0
      let c : (Fin m → ℝ) × (Fin n → ℝ) := centers k
      let r : ℝ := 1 / (m0 + 1 : ℝ)
      have hxBall : x ∈ Metric.ball c r := by
        simpa [Metric.mem_ball, c, r, dist_comm] using hk
      have hClosedSub : Metric.closedBall c (2 * r) ⊆ C ×ˢ D := by
        intro z hz
        have hzx : dist z x < R := by
          have hzc : dist z c ≤ 2 * r := by
            simpa [c, r] using hz
          have hcx : dist c x < r := by
            simpa [c, r, dist_comm] using hk
          have : dist z x ≤ dist z c + dist c x := dist_triangle _ _ _
          linarith
        exact hBallSub hzx
      refine Set.mem_iUnion.2 ⟨(k, m0), ?_⟩
      have hClosedSub' : Metric.closedBall (centers k) (2 * (1 / (m0 + 1 : ℝ))) ⊆ C ×ˢ D := by
        simpa [c, r] using hClosedSub
      have hxBall' : x ∈ Metric.ball (centers k) (1 / (m0 + 1 : ℝ)) := by
        simpa [c, r] using hxBall
      dsimp [A]
      rw [ite_eq_left hClosedSub']
      exact hxBall'
    have hSubset :
        (C ×ˢ D) \ E ⊆ ⋃ p : Nat × Nat, A p \ E := by
      intro x hx
      rcases Set.mem_iUnion.1 (hCover hx.1) with ⟨p, hpA⟩
      exact Set.mem_iUnion.2 ⟨p, ⟨hpA, hx.2⟩⟩
    have hNullA :
        ∀ p : Nat × Nat, MeasureTheory.volume (A p \ E) = 0 := by
      intro p
      let c : (Fin m → ℝ) × (Fin n → ℝ) := centers p.1
      let r : ℝ := 1 / (p.2 + 1 : ℝ)
      by_cases hA : Metric.closedBall c (2 * r) ⊆ C ×ˢ D
      · have hr : 0 < r := by positivity
        change MeasureTheory.volume
            ((if Metric.closedBall c (2 * r) ⊆ C ×ˢ D then Metric.ball c r else ∅) \ E) = 0
        simp [hA]
        simpa [E] using
          volume_nondifferentiable_packedRealKernel_on_ball
            (C := C) (D := D) (K := K) hC_open hD_open hC_conv hD_conv hK c hr hA
      · change MeasureTheory.volume
          ((if Metric.closedBall c (2 * r) ⊆ C ×ˢ D then Metric.ball c r else ∅) \ E) = 0
        simp [hA]
    have hNullUnion :
        MeasureTheory.volume (⋃ p : Nat × Nat, A p \ E) = 0 :=
      MeasureTheory.measure_iUnion_null hNullA
    exact MeasureTheory.measure_mono_null hSubset hNullUnion
  have hDense : C ×ˢ D ⊆ closure E := by
    -- Once the exceptional set is null, intersect the ambient full-measure dense set with any
    -- open neighborhood inside `C ×ˢ D`.
    intro p hpCD
    let bad : Set ((Fin m → ℝ) × (Fin n → ℝ)) := (C ×ˢ D) \ E
    have hBadNull : MeasureTheory.volume bad = 0 := by
      simpa [bad] using hNull
    have hAlmostEverywhere :
        ∀ᵐ q ∂(MeasureTheory.volume :
          MeasureTheory.Measure ((Fin m → ℝ) × (Fin n → ℝ))), q ∉ bad := by
      rw [MeasureTheory.ae_iff]
      simpa using hBadNull
    have hDenseBadCompl :
        Dense (badᶜ) :=
      MeasureTheory.Measure.dense_of_ae (μ := MeasureTheory.volume) hAlmostEverywhere
    rw [mem_closure_iff]
    intro s hs hpS
    rcases hDenseBadCompl.inter_open_nonempty (s ∩ (C ×ˢ D)) (hs.inter (hC_open.prod hD_open))
        ⟨p, hpS, hpCD⟩ with ⟨q, hq⟩
    have hqS : q ∈ s := hq.1.1
    have hqCD : q ∈ C ×ˢ D := hq.1.2
    have hqNotBad : q ∉ bad := hq.2
    have hqE : q ∈ E := by
      by_contra hqE'
      exact hqNotBad ⟨hqCD, hqE'⟩
    exact ⟨q, hqS, hqE⟩
  have hCont :
      Continuous (fun p : {p // p ∈ E} => packedRealGradientAt K p.1.1 p.1.2) := by
    simpa [E] using
      continuous_packedRealGradientAt_on_differentiabilityLocus
        (C := C) (D := D) (K := K) hC_open hD_open hC_conv hD_conv hK
  exact ⟨hDense, hNull, hCont⟩

end Bifunction
