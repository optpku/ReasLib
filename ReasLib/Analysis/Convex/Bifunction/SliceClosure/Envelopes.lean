/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Bifunction.SliceClosure
public import ReasLib.Analysis.Convex.Bifunction.ObjectiveSections
public import ReasLib.Analysis.Convex.FunctionClosure.Concave
public import ReasLib.Topology.Semicontinuity.BallEnvelope.ClosedBall
import ReasLib.Analysis.Convex.FunctionClosure.LowerSemicontinuous
import ReasLib.Analysis.Convex.FunctionClosure.Segment
import ReasLib.Topology.Semicontinuity.BallEnvelope.FixedPoint
import Mathlib.Topology.Order.DenselyOrdered

/-!
# Ball envelopes for mixed closures of bifunctions

The lower mixed closure first takes the concave closure in the first variable
and then the convex closure in the second. When both pairing representations
hold and the closed translated and tilted program has equal primal and dual
optimal values, the negated mixed closure value is the primal lower limit and
the dual upper limit at zero perturbation. The same value is recovered by the
corresponding closed-ball envelopes with radii below any positive cap.

At fixed positive radii, the open-ball minimax bounds the infimum of the upper
mixed closure from above. The open-ball maximin is bounded above by the
supremum of the lower mixed closure.
-/

public section

open Filter

namespace Bifunction

variable {m n : ℕ}

/-- For a concave-convex kernel whose lower mixed closure has both the Fenchel and adjoint
pairing representations of the same bifunction, equality of the translated and tilted optima
identifies the primal lower limit and dual upper limit with the negative mixed closure value. -/
theorem mixedClosure_shifted_liminf_limsup
    (K : (Fin m → ℝ) → (Fin n → ℝ) → EReal) (_h : IsConcaveConvexOn Set.univ Set.univ K)
    {F : (Fin m → ℝ) → (Fin n → ℝ) → EReal}
    (u : Fin m → ℝ) (xStar : Fin n → ℝ)
    (hGClosed : ClosedConvexBifunction (translatedTiltedBifunction F u xStar))
    (hLowerRep : convexClosureInSecond (concaveClosureInFirst K) = convexBifunctionClosedKernel F)
    (hGenuineSelfRep :
      ∀ u : Fin m → ℝ, ∀ xStar : Fin n → ℝ,
        (convexClosureInSecond (concaveClosureInFirst K)) u xStar =
          adjointPairingCoord F u xStar)
    (hEqualValues : HasEqualOptimalValuesForTranslatedTiltedPrograms F u xStar) :
    Filter.liminf
        (fun v : Fin m → ℝ => -(convexClosureInSecond (concaveClosureInFirst K)) (u + v) xStar)
        (nhds (0 : Fin m → ℝ)) =
        -(convexClosureInSecond (concaveClosureInFirst K)) u xStar ∧
      Filter.limsup
          (fun yStar : Fin n → ℝ =>
            -(convexClosureInSecond (concaveClosureInFirst K)) u (xStar + yStar))
          (nhds (0 : Fin n → ℝ)) =
        -(convexClosureInSecond (concaveClosureInFirst K)) u xStar := by
  have hPrimal :
      convexProgramAssociatedWith (translatedTiltedBifunction F u xStar) =
        fun v ↦ -(convexClosureInSecond (concaveClosureInFirst K)) (u + v) xStar := by
    rw [translateTilt_primalValue_eq_neg_shiftedPairing, hLowerRep]
  have hDual :
      concaveProgramAssociatedWith
          (adjointOfConvexBifunctionAsConcave ⟨translatedTiltedBifunction F u xStar, hGClosed.1⟩) =
        fun yStar ↦ -(convexClosureInSecond (concaveClosureInFirst K)) u (xStar + yStar) := by
    rw [translateTilt_dualValue_eq_neg_shiftedPairing u xStar hGClosed.1]
    exact funext fun yStar ↦ congrArg Neg.neg (hGenuineSelfRep u (xStar + yStar)).symm
  simpa only [hPrimal, hDual, add_zero] using
    translateTilt_liminf_limsup_at_zero u xStar hGClosed hEqualValues

private theorem convexFunctionClosure_zero_eq_liminf
    {m : ℕ}
    (p : (Fin m → ℝ) → EReal)
    (hConvex : ConvexFunction p)
    (hZeroNeTop : p 0 ≠ (⊤ : EReal)) :
    convexFunctionClosure p 0 =
      Filter.liminf p (nhds (0 : Fin m → ℝ)) := by
  by_cases hNoBot : ∀ u : Fin m → ℝ, p u ≠ (⊥ : EReal)
  · exact (epigraph_convexFunctionClosure_eq_closure_epigraph p hNoBot).2 0
  · rcases not_forall.mp hNoBot with ⟨u0, hu0Bot'⟩
    have hu0Bot : p u0 = (⊥ : EReal) := not_ne_iff.mp hu0Bot'
    have hClosureBot :
        convexFunctionClosure p = fun _ => (⊥ : EReal) :=
      convexFunctionClosure_eq_bot_of_exists_bot (f := p) ⟨u0, hu0Bot⟩
    have hClosureZeroBot :
        convexFunctionClosure p 0 = (⊥ : EReal) := by
      exact congrFun hClosureBot (0 : Fin m → ℝ)
    have hImproper :
        ImproperConvexFunctionOn (Set.univ : Set (Fin m → ℝ)) p := by
      refine ⟨by simpa [ConvexFunction] using hConvex, ?_⟩
      intro hProper
      have hbot_lt : (⊥ : EReal) < p u0 :=
        properConvexFunctionOn_univ_imp_bot_lt (f := p) hProper u0
      rw [hu0Bot] at hbot_lt
      exact lt_irrefl _ hbot_lt
    have hWitnessLtZero : ∃ x : Fin m → ℝ, p x < (0 : EReal) := by
      refine ⟨u0, ?_⟩
      simpa [hu0Bot]
    obtain ⟨x, hxri, _⟩ :=
      exists_lt_on_ri_effectiveDomain_of_convexFunction
        (f := p) hConvex (α := 0) hWitnessLtZero
    have hZeroMemDomain :
        (0 : EuclideanSpace Real (Fin m)) ∈
          (fun y : EuclideanSpace Real (Fin m) => (y : Fin m → ℝ)) ⁻¹'
            effectiveDomain (Set.univ : Set (Fin m → ℝ)) p := by
      have hZeroDom :
          (0 : Fin m → ℝ) ∈ effectiveDomain (Set.univ : Set (Fin m → ℝ)) p := by
        rw [effectiveDomain_eq]
        exact ⟨by simp, (lt_top_iff_ne_top).2 hZeroNeTop⟩
      simpa using hZeroDom
    have hZeroClosureDomain :
        (0 : EuclideanSpace Real (Fin m)) ∈
          closure
            ((fun y : EuclideanSpace Real (Fin m) => (y : Fin m → ℝ)) ⁻¹'
              effectiveDomain (Set.univ : Set (Fin m → ℝ)) p) :=
      subset_closure hZeroMemDomain
    have hSegmentTendstoClosure :
        Filter.Tendsto
          (fun t : Real => p ((1 - t) • x + t • (0 : EuclideanSpace Real (Fin m))))
          (nhdsWithin (1 : Real) (Set.Iio (1 : Real)))
          (nhds (convexFunctionClosure p 0)) :=
      (convexFunctionClosure_eq_limit_along_segment (f := p) (x := x) hxri).2
        hImproper (0 : EuclideanSpace Real (Fin m)) hZeroClosureDomain
    have hSegmentTendstoBot :
        Filter.Tendsto
          (fun t : Real => p ((1 - t) • x.ofLp))
          (nhdsWithin (1 : Real) (Set.Iio (1 : Real)))
          (nhds (⊥ : EReal)) := by
      simpa [hClosureBot] using hSegmentTendstoClosure
    have hSegmentLiminfBot :
        Filter.liminf
            (fun t : Real => p ((1 - t) • x.ofLp))
            (nhdsWithin (1 : Real) (Set.Iio (1 : Real))) =
          (⊥ : EReal) := by
      simpa using Filter.Tendsto.liminf_eq hSegmentTendstoBot
    have hSegmentMap :
        Filter.Tendsto
          (fun t : Real => (1 - t) • x.ofLp)
          (nhdsWithin (1 : Real) (Set.Iio (1 : Real)))
          (nhds (0 : Fin m → ℝ)) := by
      have hcont :
          Continuous (fun t : Real => (1 - t) • x.ofLp) := by
        fun_prop
      have hTendsto :
          Filter.Tendsto (fun t : Real => (1 - t) • x.ofLp) (nhds (1 : Real))
            (nhds (((1 : Real) - 1) • x.ofLp)) :=
        hcont.continuousAt.tendsto
      simpa using tendsto_nhdsWithin_of_tendsto_nhds hTendsto
    have hLiminfLeSegment :
        Filter.liminf p (nhds (0 : Fin m → ℝ)) ≤
          Filter.liminf
            (fun t : Real => p ((1 - t) • x.ofLp))
            (nhdsWithin (1 : Real) (Set.Iio (1 : Real))) :=
      Filter.liminf_le_liminf_of_le hSegmentMap
    have hLiminfBot :
        Filter.liminf p (nhds (0 : Fin m → ℝ)) = (⊥ : EReal) := by
      apply le_antisymm
      · exact le_trans hLiminfLeSegment (by simpa using hSegmentLiminfBot)
      · exact bot_le
    calc
      convexFunctionClosure p 0 = (⊥ : EReal) := hClosureZeroBot
      _ = Filter.liminf p (nhds (0 : Fin m → ℝ)) := hLiminfBot.symm

/-- If the lower mixed closure avoids bottom and has both pairing representations,
equality of the tilted optima gives the convex closure at zero of the negative shifted
primal section. -/
theorem mixedClosure_shiftedPrimal_convexClosure_zero
    (K : (Fin m → ℝ) → (Fin n → ℝ) → EReal) (h : IsConcaveConvexOn Set.univ Set.univ K)
    {F : (Fin m → ℝ) → (Fin n → ℝ) → EReal}
    (u : Fin m → ℝ) (xStar : Fin n → ℝ)
    (hLowerNoBot : ∀ u x, convexClosureInSecond (concaveClosureInFirst K) u x ≠ ⊥)
    (hGClosed : ClosedConvexBifunction (translatedTiltedBifunction F u xStar))
    (hLowerRep : convexClosureInSecond (concaveClosureInFirst K) = convexBifunctionClosedKernel F)
    (hGenuineSelfRep :
      ∀ u : Fin m → ℝ, ∀ xStar : Fin n → ℝ,
        (convexClosureInSecond (concaveClosureInFirst K)) u xStar =
          adjointPairingCoord F u xStar)
    (hEqualValues : HasEqualOptimalValuesForTranslatedTiltedPrograms F u xStar) :
    convexFunctionClosure
        (fun v : Fin m → ℝ => -(convexClosureInSecond (concaveClosureInFirst K)) (u + v) xStar)
        (0 : Fin m → ℝ) =
      -(convexClosureInSecond (concaveClosureInFirst K)) u xStar := by
  let p : (Fin m → ℝ) → EReal := fun v ↦ -(convexClosureInSecond (concaveClosureInFirst K)) (u + v) xStar
  have hPrimal : convexProgramAssociatedWith (translatedTiltedBifunction F u xStar) = p := by
    rw [translateTilt_primalValue_eq_neg_shiftedPairing]
    simp only [p, hLowerRep, convexBifunctionClosedKernel]
  have hConvex : ConvexFunction p := by
    rw [← hPrimal]
    exact convex_primalValue ⟨translatedTiltedBifunction F u xStar, hGClosed.1⟩
  have hZeroNeTop : p 0 ≠ ⊤ := by
    exact fun hTop ↦ hLowerNoBot u xStar (EReal.neg_eq_top_iff.mp (by simpa only [p, add_zero] using hTop))
  exact (convexFunctionClosure_zero_eq_liminf p hConvex hZeroNeTop).trans
    (mixedClosure_shifted_liminf_limsup K h u xStar hGClosed hLowerRep hGenuineSelfRep
      hEqualValues).1

/-- Every second-coordinate section of the lower mixed closure is fixed by the
lower open-ball envelope. -/
theorem mixedClosure_secondSection_eq_ballInfEnvelope
    (K : (Fin m → ℝ) → (Fin n → ℝ) → EReal) (u : Fin m → ℝ) :
    (fun y ↦ (convexClosureInSecond (concaveClosureInFirst K)) u y) =
      ERealFunction.ballInfEnvelope (fun y ↦ (convexClosureInSecond (concaveClosureInFirst K)) u y) := by
  exact congrArg (fun G => G u) (convexClosureInSecond_idempotent (concaveClosureInFirst K)).symm

/-- If the lower mixed closure avoids bottom, its negative shifted second section has
concave closure at zero equal to the negative value at the shift. -/
theorem mixedClosure_shiftedDual_concaveClosure_zero
    (K : (Fin m → ℝ) → (Fin n → ℝ) → EReal) (u : Fin m → ℝ) (xStar : Fin n → ℝ)
    (hLowerNoBot : ∀ u x, (convexClosureInSecond (concaveClosureInFirst K)) u x ≠ ⊥) :
    concaveClosure (fun y ↦ -(convexClosureInSecond (concaveClosureInFirst K)) u (xStar + y)) 0 =
      -(convexClosureInSecond (concaveClosureInFirst K)) u xStar := by
  let q : (Fin n → ℝ) → EReal := fun y ↦ (convexClosureInSecond (concaveClosureInFirst K)) u (xStar + y)
  have hqLsc : LowerSemicontinuous q :=
    LowerSemicontinuous.comp
      (ERealFunction.lowerSemicontinuous_ballInfEnvelope (concaveClosureInFirst K u))
      (continuous_const.add continuous_id)
  have hqClosure : convexFunctionClosure q = q := by
    rw [convexFunctionClosure_eq_lowerSemicontinuousClosure,
      ERealFunction.lowerSemicontinuousClosure_eq_envelope_of_no_bot q
        (fun y ↦ hLowerNoBot u (xStar + y))]
    rw [← lowerSemicontinuousHull_eq_envelope]
    exact lowerSemicontinuousHull_eq_of_lsc hqLsc
  change concaveClosure (fun y ↦ -q y) 0 = _
  simp only [concaveClosure, neg_neg, hqClosure, q, add_zero]

/-- The negative capped closed-ball upper envelope of the shifted dual section equals
the lower mixed closure value when both pairings represent it and the tilted optima agree. -/
theorem neg_cappedDualEnvelope_eq_mixedClosure
    (K : (Fin m → ℝ) → (Fin n → ℝ) → EReal) (h : IsConcaveConvexOn Set.univ Set.univ K)
    {F : (Fin m → ℝ) → (Fin n → ℝ) → EReal}
    (hLowerRep : convexClosureInSecond (concaveClosureInFirst K) = convexBifunctionClosedKernel F)
    (hGenuineSelfRep :
      ∀ u : Fin m → ℝ, ∀ xStar : Fin n → ℝ,
        (convexClosureInSecond (concaveClosureInFirst K)) u xStar =
          adjointPairingCoord F u xStar)
    (u : Fin m → ℝ) (xStar : Fin n → ℝ)
    (δ : {δ : ℝ // 0 < δ})
    (hGClosed : ClosedConvexBifunction (translatedTiltedBifunction F u xStar))
    (hEqualValues : HasEqualOptimalValuesForTranslatedTiltedPrograms F u xStar) :
    -(⨅ (ρ : {ρ : ℝ // 0 < ρ ∧ ρ < δ.1}),
        ⨆ (yStar : {yStar : Fin n → ℝ // ‖yStar‖ ≤ ρ.1}),
          -(convexClosureInSecond (concaveClosureInFirst K)) u (xStar + yStar.1))
      =
    (convexClosureInSecond (concaveClosureInFirst K)) u xStar := by
  let g : {ρ : ℝ // 0 < ρ} → EReal :=
    fun ρ =>
      ⨆ (yStar : {yStar : Fin n → ℝ // ‖yStar‖ ≤ ρ.1}),
        -(convexClosureInSecond (concaveClosureInFirst K)) u (xStar + yStar.1)
  have hMono : Monotone g := by
    intro ρ ρ' hρ
    refine iSup_le ?_
    intro yStar
    exact le_iSup_of_le ⟨yStar.1, le_trans yStar.2 hρ⟩ le_rfl
  have hRestrEq :
      (⨅ (ρ : {ρ : ℝ // 0 < ρ ∧ ρ < δ.1}),
        ⨆ (yStar : {yStar : Fin n → ℝ // ‖yStar‖ ≤ ρ.1}),
          -(convexClosureInSecond (concaveClosureInFirst K)) u (xStar + yStar.1))
        =
      (⨅ (ρ : {ρ : ℝ // 0 < ρ}),
        ⨆ (yStar : {yStar : Fin n → ℝ // ‖yStar‖ ≤ ρ.1}),
          -(convexClosureInSecond (concaveClosureInFirst K)) u (xStar + yStar.1)) := by
    simpa [g] using
      iInf_cappedPositiveRadii_eq_of_monotone
        (δ := δ) g hMono
  have hLimsupEq :
      Filter.limsup
          (fun yStar : Fin n → ℝ =>
            -(convexClosureInSecond (concaveClosureInFirst K)) u (xStar + yStar))
          (nhds (0 : Fin n → ℝ))
        =
      -(convexClosureInSecond (concaveClosureInFirst K)) u xStar := by
    simpa using
      (mixedClosure_shifted_liminf_limsup
        K h (F := F) u xStar hGClosed hLowerRep hGenuineSelfRep
        hEqualValues).2
  calc
    -(⨅ (ρ : {ρ : ℝ // 0 < ρ ∧ ρ < δ.1}),
        ⨆ (yStar : {yStar : Fin n → ℝ // ‖yStar‖ ≤ ρ.1}),
          -(convexClosureInSecond (concaveClosureInFirst K)) u (xStar + yStar.1))
        =
      -(⨅ (ρ : {ρ : ℝ // 0 < ρ}),
        ⨆ (yStar : {yStar : Fin n → ℝ // ‖yStar‖ ≤ ρ.1}),
          -(convexClosureInSecond (concaveClosureInFirst K)) u (xStar + yStar.1)) := by
            rw [hRestrEq]
    _ =
      -Filter.limsup
        (fun yStar : Fin n → ℝ =>
          -(convexClosureInSecond (concaveClosureInFirst K)) u (xStar + yStar))
        (nhds (0 : Fin n → ℝ)) := by
          congr 1
          symm
          simpa only [iInf_subtype, iSup_subtype, sub_zero] using Filter.limsup_nhds_eq_iInf_iSup_closedBall
            (fun yStar ↦ -(convexClosureInSecond (concaveClosureInFirst K)) u (xStar + yStar)) 0
    _ = (convexClosureInSecond (concaveClosureInFirst K)) u xStar := by
          rw [hLimsupEq]
          simp

/-- The lower mixed closure value equals the negative capped closed-ball lower envelope
of the shifted primal section when both pairings represent it and the tilted optima agree. -/
theorem mixedClosure_eq_neg_cappedPrimalEnvelope
    (K : (Fin m → ℝ) → (Fin n → ℝ) → EReal) (h : IsConcaveConvexOn Set.univ Set.univ K)
    {F : (Fin m → ℝ) → (Fin n → ℝ) → EReal}
    (hLowerRep : convexClosureInSecond (concaveClosureInFirst K) = convexBifunctionClosedKernel F)
    (hGenuineSelfRep :
      ∀ u : Fin m → ℝ, ∀ xStar : Fin n → ℝ,
        (convexClosureInSecond (concaveClosureInFirst K)) u xStar =
          adjointPairingCoord F u xStar)
    (u : Fin m → ℝ) (xStar : Fin n → ℝ)
    (ε : {ε : ℝ // 0 < ε})
    (hGClosed : ClosedConvexBifunction (translatedTiltedBifunction F u xStar))
    (hEqualValues : HasEqualOptimalValuesForTranslatedTiltedPrograms F u xStar) :
    (convexClosureInSecond (concaveClosureInFirst K)) u xStar
      =
    -(⨆ (ρ : {ρ : ℝ // 0 < ρ ∧ ρ < ε.1}),
        ⨅ (v : {v : Fin m → ℝ // ‖v‖ ≤ ρ.1}),
          -(convexClosureInSecond (concaveClosureInFirst K)) (u + v.1) xStar) := by
  let g : {ρ : ℝ // 0 < ρ} → EReal :=
    fun ρ =>
      ⨅ (v : {v : Fin m → ℝ // ‖v‖ ≤ ρ.1}),
        -(convexClosureInSecond (concaveClosureInFirst K)) (u + v.1) xStar
  have hAnti : Antitone g := by
    intro ρ ρ' hρ
    refine le_iInf ?_
    intro v
    exact iInf_le_of_le ⟨v.1, le_trans v.2 hρ⟩ le_rfl
  have hRestrEq :
      (⨆ (ρ : {ρ : ℝ // 0 < ρ ∧ ρ < ε.1}),
        ⨅ (v : {v : Fin m → ℝ // ‖v‖ ≤ ρ.1}),
          -(convexClosureInSecond (concaveClosureInFirst K)) (u + v.1) xStar)
        =
      (⨆ (ρ : {ρ : ℝ // 0 < ρ}),
        ⨅ (v : {v : Fin m → ℝ // ‖v‖ ≤ ρ.1}),
          -(convexClosureInSecond (concaveClosureInFirst K)) (u + v.1) xStar) := by
    simpa [g] using
      iSup_cappedPositiveRadii_eq_of_antitone
        (ε := ε) g hAnti
  have hLiminfEq :
      Filter.liminf
          (fun v : Fin m → ℝ =>
            -(convexClosureInSecond (concaveClosureInFirst K)) (u + v) xStar)
          (nhds (0 : Fin m → ℝ))
        =
      -(convexClosureInSecond (concaveClosureInFirst K)) u xStar := by
    simpa using
      (mixedClosure_shifted_liminf_limsup
        K h (F := F) u xStar hGClosed hLowerRep hGenuineSelfRep
        hEqualValues).1
  calc
    (convexClosureInSecond (concaveClosureInFirst K)) u xStar
        =
      -Filter.liminf
        (fun v : Fin m → ℝ =>
          -(convexClosureInSecond (concaveClosureInFirst K)) (u + v) xStar)
        (nhds (0 : Fin m → ℝ)) := by
          rw [hLiminfEq]
          simp
    _ =
      -(⨆ (ρ : {ρ : ℝ // 0 < ρ}),
        ⨅ (v : {v : Fin m → ℝ // ‖v‖ ≤ ρ.1}),
          -(convexClosureInSecond (concaveClosureInFirst K)) (u + v.1) xStar) := by
            congr 1
            simpa only [iInf_subtype, iSup_subtype, sub_zero] using Filter.liminf_nhds_eq_iSup_iInf_closedBall
              (fun v ↦ -(convexClosureInSecond (concaveClosureInFirst K)) (u + v) xStar) 0
    _ =
      -(⨆ (ρ : {ρ : ℝ // 0 < ρ ∧ ρ < ε.1}),
        ⨅ (v : {v : Fin m → ℝ // ‖v‖ ≤ ρ.1}),
          -(convexClosureInSecond (concaveClosureInFirst K)) (u + v.1) xStar) := by
            rw [hRestrEq]

/-- The negative capped dual upper envelope bounds the lower mixed closure from below
when the two pairing representations hold and the tilted optima agree. -/
theorem neg_cappedDualEnvelope_le_mixedClosure
    (K : (Fin m → ℝ) → (Fin n → ℝ) → EReal) (h : IsConcaveConvexOn Set.univ Set.univ K)
    {F : (Fin m → ℝ) → (Fin n → ℝ) → EReal}
    (hLowerRep : convexClosureInSecond (concaveClosureInFirst K) = convexBifunctionClosedKernel F)
    (hGenuineSelfRep :
      ∀ u : Fin m → ℝ, ∀ xStar : Fin n → ℝ,
        (convexClosureInSecond (concaveClosureInFirst K)) u xStar =
          adjointPairingCoord F u xStar)
    (u : Fin m → ℝ) (xStar : Fin n → ℝ)
    (δ : {δ : ℝ // 0 < δ})
    (hGClosed : ClosedConvexBifunction (translatedTiltedBifunction F u xStar))
    (hEqualValues : HasEqualOptimalValuesForTranslatedTiltedPrograms F u xStar) :
    -(⨅ (ρ : {ρ : ℝ // 0 < ρ ∧ ρ < δ.1}),
        ⨆ (yStar : {yStar : Fin n → ℝ // ‖yStar‖ ≤ ρ.1}),
          -(convexClosureInSecond (concaveClosureInFirst K)) u (xStar + yStar.1))
      ≤
    (convexClosureInSecond (concaveClosureInFirst K)) u xStar := by
  exact (neg_cappedDualEnvelope_eq_mixedClosure K h hLowerRep hGenuineSelfRep
    u xStar δ hGClosed hEqualValues).le

/-- The negative capped primal lower envelope bounds the lower mixed closure from above
when the two pairing representations hold and the tilted optima agree. -/
theorem mixedClosure_le_neg_cappedPrimalEnvelope
    (K : (Fin m → ℝ) → (Fin n → ℝ) → EReal) (h : IsConcaveConvexOn Set.univ Set.univ K)
    {F : (Fin m → ℝ) → (Fin n → ℝ) → EReal}
    (hLowerRep : convexClosureInSecond (concaveClosureInFirst K) = convexBifunctionClosedKernel F)
    (hGenuineSelfRep :
      ∀ u : Fin m → ℝ, ∀ xStar : Fin n → ℝ,
        (convexClosureInSecond (concaveClosureInFirst K)) u xStar =
          adjointPairingCoord F u xStar)
    (u : Fin m → ℝ) (xStar : Fin n → ℝ)
    (ε : {ε : ℝ // 0 < ε})
    (hGClosed : ClosedConvexBifunction (translatedTiltedBifunction F u xStar))
    (hEqualValues : HasEqualOptimalValuesForTranslatedTiltedPrograms F u xStar) :
    (convexClosureInSecond (concaveClosureInFirst K)) u xStar
      ≤
    -(⨆ (ρ : {ρ : ℝ // 0 < ρ ∧ ρ < ε.1}),
        ⨅ (v : {v : Fin m → ℝ // ‖v‖ ≤ ρ.1}),
          -(convexClosureInSecond (concaveClosureInFirst K)) (u + v.1) xStar) := by
  exact (mixedClosure_eq_neg_cappedPrimalEnvelope K h hLowerRep hGenuineSelfRep
    u xStar ε hGClosed hEqualValues).le

/-- At fixed positive radii, the infimum of the first-coordinate concave closure over
the second ball is bounded above by the open-ball minimax value. -/
theorem iInf_concaveClosureInFirst_le_openBallMinimax
    (K : (Fin m → ℝ) → (Fin n → ℝ) → EReal)
    (u : Fin m → ℝ) (xStar : Fin n → ℝ)
    (ε : {ε : ℝ // 0 < ε}) (δ : {δ : ℝ // 0 < δ}) :
    (⨅ (z : {z : Fin n → ℝ // ‖z - xStar‖ < δ.1}),
      concaveClosureInFirst K u z.1)
      ≤
    (⨅ (z : {z : Fin n → ℝ // ‖z - xStar‖ < δ.1}),
      ⨆ (w : {w : Fin m → ℝ // ‖w - u‖ < ε.1}), K w.1 z.1) := by
  -- Compare pointwise in `z`: `cl₁ K` is the infimum over all radii, so a fixed radius `ε`
  -- yields an upper bound for the corresponding section value.
  refine iInf_mono ?_
  intro z
  exact iInf_le_of_le ε le_rfl

/-- At fixed positive radii, the open-ball maximin value is bounded above by the
supremum of the second-coordinate convex closure over the first ball. -/
theorem openBallMaximin_le_iSup_convexClosureInSecond
    (K : (Fin m → ℝ) → (Fin n → ℝ) → EReal)
    (u : Fin m → ℝ) (xStar : Fin n → ℝ)
    (ε : {ε : ℝ // 0 < ε}) (δ : {δ : ℝ // 0 < δ}) :
    (⨆ (w : {w : Fin m → ℝ // ‖w - u‖ < ε.1}),
      ⨅ (z : {z : Fin n → ℝ // ‖z - xStar‖ < δ.1}), K w.1 z.1)
      ≤
    (⨆ (w : {w : Fin m → ℝ // ‖w - u‖ < ε.1}),
      convexClosureInSecond K w.1 xStar) := by
  -- Compare pointwise in `w`: the fixed-radius infimum is one candidate in the supremum
  -- defining `cl₂ K`.
  refine iSup_mono ?_
  intro w
  exact le_iSup_of_le δ le_rfl

/-- At fixed positive radii, the infimum of the upper mixed closure over the second
ball is bounded above by the open-ball minimax value. -/
theorem iInf_upperMixedClosure_le_openBallMinimax
    (K : (Fin m → ℝ) → (Fin n → ℝ) → EReal)
    (u : Fin m → ℝ) (xStar : Fin n → ℝ)
    (ε : {ε : ℝ // 0 < ε}) (δ : {δ : ℝ // 0 < δ}) :
    (⨅ (z : {z : Fin n → ℝ // ‖z - xStar‖ < δ.1}),
      concaveClosureInFirst (convexClosureInSecond K) u z.1)
      ≤
    (⨅ (z : {z : Fin n → ℝ // ‖z - xStar‖ < δ.1}),
      ⨆ (w : {w : Fin m → ℝ // ‖w - u‖ < ε.1}), K w.1 z.1) := by
  -- First compare the mixed upper-closure envelope with the corresponding envelope for `cl₂ K`.
  have hUpperToSecond :
      (⨅ (z : {z : Fin n → ℝ // ‖z - xStar‖ < δ.1}),
        concaveClosureInFirst (convexClosureInSecond K) u z.1)
        ≤
      (⨅ (z : {z : Fin n → ℝ // ‖z - xStar‖ < δ.1}),
        ⨆ (w : {w : Fin m → ℝ // ‖w - u‖ < ε.1}), convexClosureInSecond K w.1 z.1) :=
    iInf_concaveClosureInFirst_le_openBallMinimax
      (K := convexClosureInSecond K) (u := u) (xStar := xStar) (ε := ε) (δ := δ)
  have hSecondToBase :
      (⨅ (z : {z : Fin n → ℝ // ‖z - xStar‖ < δ.1}),
        ⨆ (w : {w : Fin m → ℝ // ‖w - u‖ < ε.1}), convexClosureInSecond K w.1 z.1)
        ≤
      (⨅ (z : {z : Fin n → ℝ // ‖z - xStar‖ < δ.1}),
        ⨆ (w : {w : Fin m → ℝ // ‖w - u‖ < ε.1}), K w.1 z.1) := by
    -- Use the pointwise estimate `cl₂ K ≤ K` inside the fixed-radius envelope.
    refine iInf_mono ?_
    intro z
    refine iSup_mono ?_
    intro w
    exact ERealFunction.ballInfEnvelope_le (K w.1) z.1
  exact le_trans hUpperToSecond hSecondToBase

/-- At fixed positive radii, the open-ball maximin value is bounded above by the
supremum of the lower mixed closure over the first ball. -/
theorem openBallMaximin_le_iSup_lowerMixedClosure
    (K : (Fin m → ℝ) → (Fin n → ℝ) → EReal)
    (u : Fin m → ℝ) (xStar : Fin n → ℝ)
    (ε : {ε : ℝ // 0 < ε}) (δ : {δ : ℝ // 0 < δ}) :
    (⨆ (w : {w : Fin m → ℝ // ‖w - u‖ < ε.1}),
      ⨅ (z : {z : Fin n → ℝ // ‖z - xStar‖ < δ.1}), K w.1 z.1)
      ≤
    (⨆ (w : {w : Fin m → ℝ // ‖w - u‖ < ε.1}),
      convexClosureInSecond (concaveClosureInFirst K) w.1 xStar) := by
  have hBaseToFirst :
      (⨆ (w : {w : Fin m → ℝ // ‖w - u‖ < ε.1}),
        ⨅ (z : {z : Fin n → ℝ // ‖z - xStar‖ < δ.1}), K w.1 z.1)
        ≤
      (⨆ (w : {w : Fin m → ℝ // ‖w - u‖ < ε.1}),
        ⨅ (z : {z : Fin n → ℝ // ‖z - xStar‖ < δ.1}), concaveClosureInFirst K w.1 z.1) := by
    -- Use the pointwise estimate `K ≤ cl₁ K` inside the fixed-radius envelope.
    refine iSup_mono ?_
    intro w
    refine iInf_mono ?_
    intro z
    exact ERealFunction.le_ballSupEnvelope (fun a ↦ K a z.1) w.1
  have hFirstToLower :
      (⨆ (w : {w : Fin m → ℝ // ‖w - u‖ < ε.1}),
        ⨅ (z : {z : Fin n → ℝ // ‖z - xStar‖ < δ.1}), concaveClosureInFirst K w.1 z.1)
        ≤
      (⨆ (w : {w : Fin m → ℝ // ‖w - u‖ < ε.1}),
        convexClosureInSecond (concaveClosureInFirst K) w.1 xStar) :=
    openBallMaximin_le_iSup_convexClosureInSecond
      (K := concaveClosureInFirst K) (u := u) (xStar := xStar) (ε := ε) (δ := δ)
  exact le_trans hBaseToFirst hFirstToLower

end Bifunction
