/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.DFP.TwoPhaseControls.Observables.GraphJetSmoothness
public import ReasLib.Optimization.DFP.TwoPhaseControls.Observables.Continuity
public import ReasLib.Optimization.DFP.TwoPhaseControls.StateJet
import all ReasLib.Optimization.DFP.TwoPhaseControls.Observables
import ReasLib.Analysis.Normed.CompactFiber
import Mathlib.Data.Finset.Max
import Mathlib.Order.Filter.Finite
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# A common regularity domain for all two-leg observables
-/

public section

noncomputable section

open scoped EuclideanSpace Matrix Topology

namespace DFP.TwoLeg

/-- The five branch margins needed by the canonical spectral and angular charts. -/
@[expose] def observableBranchFactors (x : ℝ × ℝ × ℝ) : Fin 5 → ℝ :=
  let ε := x.1
  let p := x.2.1
  let h := x.2.2
  let F₁ := DFP.FirstLeg.frame ε p h
  let F₂ := DFP.SecondLeg.frame ε p h
  let observable := observableMap x
  ![(DFP.FirstLeg.coordinates ε p h).1,
    (DFP.SecondLeg.coordinates ε p h).1,
    (F₁ * F₂) 0 0,
    Real.pi / 2 - |observable.firstEndpointAngleIncrement.toReal|,
    Real.pi / 2 - |observable.secondEndpointAngleIncrement.toReal|]

/-- Evaluation of the five branch-selection margins of a two-leg state. -/
theorem observableBranchFactors_apply (x : ℝ × ℝ × ℝ) (i : Fin 5) :
    observableBranchFactors x i =
      (let ε := x.1
       let p := x.2.1
       let h := x.2.2
       let F₁ := DFP.FirstLeg.frame ε p h
       let F₂ := DFP.SecondLeg.frame ε p h
       let observable := DFP.TwoLeg.observableMap x
       ![(DFP.FirstLeg.coordinates ε p h).1,
         (DFP.SecondLeg.coordinates ε p h).1,
         (F₁ * F₂) 0 0,
         Real.pi / 2 - |observable.firstEndpointAngleIncrement.toReal|,
         Real.pi / 2 - |observable.secondEndpointAngleIncrement.toReal|] i) := by
  rfl

/-- The canonical oriented spectral coordinates and signed-angle representatives of a
two-leg state lie in their coherent positive local branches. -/
@[expose]
def ObservableBranchConditions (x : ℝ × ℝ × ℝ) : Prop :=
  let ε := x.1
  let p := x.2.1
  let h := x.2.2
  let F₁ := DFP.FirstLeg.frame ε p h
  let F₂ := DFP.SecondLeg.frame ε p h
  let observable := DFP.TwoLeg.observableMap x
  0 < (DFP.FirstLeg.coordinates ε p h).1 ∧
    0 < (DFP.SecondLeg.coordinates ε p h).1 ∧
    F₁ * F₂ ∈ EuclideanPlane.SignedAngle.chart ∧
    observable.firstEndpointAngleIncrement.toReal ∈
      Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) ∧
    observable.secondEndpointAngleIncrement.toReal ∈
      Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)

/-- Coherent canonical branch conditions are equivalent to positivity of all five
branch-selection margins. -/
theorem observableBranchConditions_iff (x : ℝ × ℝ × ℝ) :
    ObservableBranchConditions x ↔ ∀ i : Fin 5, 0 < observableBranchFactors x i := by
  constructor
  · rintro ⟨hfirst, hsecond, hchart, hfirstAngle, hsecondAngle⟩ i
    fin_cases i
    · simpa [observableBranchFactors] using hfirst
    · simpa [observableBranchFactors] using hsecond
    · simpa [observableBranchFactors] using (EuclideanPlane.SignedAngle.mem_chart _).1 hchart
    · have habs : |(DFP.TwoLeg.observableMap x).firstEndpointAngleIncrement.toReal| <
          Real.pi / 2 := abs_lt.mpr ⟨hfirstAngle.1, hfirstAngle.2⟩
      simpa [observableBranchFactors] using sub_pos.mpr habs
    · have habs : |(DFP.TwoLeg.observableMap x).secondEndpointAngleIncrement.toReal| <
          Real.pi / 2 := abs_lt.mpr ⟨hsecondAngle.1, hsecondAngle.2⟩
      simpa [observableBranchFactors] using sub_pos.mpr habs
  · intro hpos
    have hfirst : 0 < (DFP.FirstLeg.coordinates x.1 x.2.1 x.2.2).1 := by
      simpa [observableBranchFactors] using hpos (0 : Fin 5)
    have hsecond : 0 < (DFP.SecondLeg.coordinates x.1 x.2.1 x.2.2).1 := by
      simpa [observableBranchFactors] using hpos (1 : Fin 5)
    have hchart : DFP.FirstLeg.frame x.1 x.2.1 x.2.2 *
        DFP.SecondLeg.frame x.1 x.2.1 x.2.2 ∈ EuclideanPlane.SignedAngle.chart := by
      apply (EuclideanPlane.SignedAngle.mem_chart _).2
      simpa [observableBranchFactors] using hpos (2 : Fin 5)
    have hfirstAngleAbs :
        |(DFP.TwoLeg.observableMap x).firstEndpointAngleIncrement.toReal| <
          Real.pi / 2 := by
      apply sub_pos.mp
      simpa [observableBranchFactors] using hpos (3 : Fin 5)
    have hsecondAngleAbs :
        |(DFP.TwoLeg.observableMap x).secondEndpointAngleIncrement.toReal| <
          Real.pi / 2 := by
      apply sub_pos.mp
      simpa [observableBranchFactors] using hpos (4 : Fin 5)
    exact ⟨hfirst, hsecond, hchart, abs_lt.mp hfirstAngleAbs,
      abs_lt.mp hsecondAngleAbs⟩

/-- Positivity of every branch-selection margin supplies all canonical branch conditions. -/
theorem observableBranchConditions_of_factors_pos (x : ℝ × ℝ × ℝ)
    (hpos : ∀ i : Fin 5, 0 < observableBranchFactors x i) :
    ObservableBranchConditions x := by
  exact (observableBranchConditions_iff x).2 hpos

/-- Every observable branch margin is continuous at the common canceled base. -/
theorem observableBranchFactors_continuousAt (i : Fin 5) :
    ContinuousAt (fun x : ℝ × ℝ × ℝ ↦ observableBranchFactors x i) (0, 2, 1) := by
  have hcoord1 := DFP.FirstLeg.coordinates_continuousAt
  have hcoord2 := DFP.SecondLeg.coordinates_continuousAt
  have hprod := relativeFrameEntry_continuousAt 0 0
  have hangle1 := DFP.TwoLeg.firstEndpointAngleMargin_continuousAt
  have hangle2 := DFP.TwoLeg.secondEndpointAngleMargin_continuousAt
  fin_cases i
  · have h := continuousAt_fst.comp hcoord1
    apply h.congr
    exact Filter.Eventually.of_forall (fun x => rfl)
  · have h := continuousAt_fst.comp hcoord2
    apply h.congr
    exact Filter.Eventually.of_forall (fun x => rfl)
  · exact hprod
  · exact hangle1
  · exact hangle2

/-- Every observable branch margin is positive at the common canceled base. -/
theorem observableBranchFactors_pos_at_base (i : Fin 5) :
    0 < observableBranchFactors (0, 2, 1) i := by
  fin_cases i <;>
    norm_num [observableBranchFactors, observableMap,
      DFP.FirstLeg.coordinates, DFP.FirstLeg.frame, DFP.FirstLeg.outputMetric,
      DFP.FirstLeg.outputGradient, DFP.FirstLeg.spectralFactors,
      DFP.FirstLeg.gradientFactors, DFP.SecondLeg.coordinates,
      DFP.SecondLeg.frame, DFP.SecondLeg.outputMetric, DFP.SecondLeg.outputGradient,
      DFP.SecondLeg.spectralFactors, DFP.SecondLeg.gradientFactors,
      EuclideanPlane.frame, EuclideanPlane.perp_apply, RealSymmetric2.lowVector,
      RealSymmetric2.lowRaw, RealSymmetric2.low, RealSymmetric2.high,
      RealSymmetric2.gap, RealSymmetric2.lowDenom, Matrix.mulVec, dotProduct,
      Matrix.mul_apply, Fin.sum_univ_two, EuclideanPlane.frame_mulVec]
  · exact Real.pi_pos
  · have hvector :
        WithLp.toLp 2 ((EuclideanSpace.equiv (Fin 2) ℝ)
          (!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2))) =
            (!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) := by
      rfl
    rw [hvector, EuclideanPlane.orientation.oangle_self]
    simp only [Real.Angle.toReal_zero, abs_zero, Nat.ofNat_pos,
      div_pos_iff_of_pos_right, gt_iff_lt]
    exact Real.pi_pos

/-- On a bounded closed coefficient ball, all five branch margins share one positive lower bound
throughout one common zero-scale neighborhood. -/
theorem exists_pos_le_observableBranchFactors_near_zero (B : ℝ) (hB : 0 ≤ B) :
    ∃ m > 0, ∃ δ > 0,
      ∀ θ ∈ Metric.closedBall (0 : (ℝ × ℝ) × (ℝ × ℝ)) B,
        ∀ i : Fin 5, ∀ ε : ℝ, |ε| < δ →
          m ≤ observableBranchFactors
            (graphJetPath θ.1.1 θ.1.2 θ.2.1 θ.2.2 ε) i := by
  obtain ⟨j, _, hj⟩ := Finset.univ.exists_min_image (observableBranchFactors (0, 2, 1))
    (Finset.univ_nonempty : (Finset.univ : Finset (Fin 5)).Nonempty)
  let m : ℝ := observableBranchFactors (0, 2, 1) j / 2
  have hm : 0 < m := half_pos (observableBranchFactors_pos_at_base j)
  have hlt (i : Fin 5) : m < observableBranchFactors (0, 2, 1) i :=
    (half_lt_self (observableBranchFactors_pos_at_base j)).trans_le (hj i (Finset.mem_univ i))
  have hK : IsCompact (Metric.closedBall (0 : GraphJetCoeffs) B) :=
    isCompact_closedBall _ _
  obtain ⟨δ, hδ, hbound⟩ := hK.exists_pos_forall_of_eventually_nhds_zero
    (P := fun ε θ ↦ ∀ i : Fin 5, m < observableBranchFactors (jointGraphJetPath (θ, ε)) i)
    (by
      intro θ _
      apply Filter.eventually_all.mpr
      intro i
      have hpath : ContinuousAt (fun z : ℝ × GraphJetCoeffs ↦ jointGraphJetPath z.swap)
          (0, θ) :=
        ContinuousAt.comp (f := Prod.swap) (g := jointGraphJetPath)
          (x := ((0, θ) : ℝ × GraphJetCoeffs))
          (jointGraphJetPath_analyticAt θ).continuousAt continuous_swap.continuousAt
      have houter := observableBranchFactors_continuousAt i
      rw [← jointGraphJetPath_zero θ] at houter
      have hcont : ContinuousAt
          (fun z : ℝ × GraphJetCoeffs ↦ observableBranchFactors (jointGraphJetPath z.swap) i)
          (0, θ) :=
        ContinuousAt.comp (f := fun z : ℝ × GraphJetCoeffs ↦ jointGraphJetPath z.swap)
          (g := fun x ↦ observableBranchFactors x i) (x := (0, θ)) houter hpath
      exact continuousAt_const.eventually_lt hcont (by
        simpa only [jointGraphJetPath_zero] using hlt i))
  refine ⟨m, hm, δ, hδ, ?_⟩
  intro θ hθ i ε hε
  simpa only [jointGraphJetPath_apply] using
    (hbound θ hθ ε (by simpa only [Real.norm_eq_abs] using hε) i).le

/-- The complete common-domain factors: thirteen factored-state margins followed by five
observable branch margins. -/
@[expose] def observableDomainFactors (θ : (ℝ × ℝ) × (ℝ × ℝ)) (ε : ℝ) : Fin 18 → ℝ :=
  Fin.append (DFP.TwoLeg.StateJet.domainFactors θ ε)
    (observableBranchFactors (graphJetPath θ.1.1 θ.1.2 θ.2.1 θ.2.2 ε))

/-- The first thirteen common-domain factors are the factored-state margins. -/
theorem observableDomainFactors_state
    (θ : (ℝ × ℝ) × (ℝ × ℝ)) (ε : ℝ) (i : Fin 13) :
    observableDomainFactors θ ε (Fin.castAdd 5 i) =
      DFP.TwoLeg.StateJet.domainFactors θ ε i := by
  unfold observableDomainFactors
  rw [Fin.append_left]

/-- The final five common-domain factors are the canonical branch-selection margins. -/
theorem observableDomainFactors_branch
    (θ : (ℝ × ℝ) × (ℝ × ℝ)) (ε : ℝ) (i : Fin 5) :
    observableDomainFactors θ ε (Fin.natAdd 13 i) =
      observableBranchFactors
        (DFP.TwoLeg.graphJetPath θ.1.1 θ.1.2 θ.2.1 θ.2.2 ε) i := by
  unfold observableDomainFactors
  rw [Fin.append_right]

/-- Evaluation of the ordered vector of eighteen factored-state and branch margins. -/
theorem observableDomainFactors_apply
    (θ : (ℝ × ℝ) × (ℝ × ℝ)) (ε : ℝ) (i : Fin 18) :
    observableDomainFactors θ ε i =
      (let x := DFP.TwoLeg.graphJetPath θ.1.1 θ.1.2 θ.2.1 θ.2.2 ε
       let p := x.2.1
       let h := x.2.2
       let B₁ := 1 + 2 * ε ^ 3 + ε ^ 4
       let C₁ := (1 + ε ^ 3) ^ 2 + p * ε ^ 6 * (1 + ε) ^ 2
       let metric₁ := DFP.FirstLeg.outputMetric ε p h
       let spectral₁ := DFP.FirstLeg.spectralFactors ε p h
       let gradient₁ := DFP.FirstLeg.gradientFactors ε p h
       let L := spectral₁.1
       let H := spectral₁.2
       let Q := gradient₁.1
       let U := gradient₁.2
       let w₁ := ε * L * Q - 2 * H * U
       let w₂ := H * U - 2 * ε ^ 3 * L * Q
       let beta := ε ^ 3 * L * Q * w₁ + H * U * w₂
       let gamma := ε ^ 6 * L * w₁ ^ 2 + H * w₂ ^ 2
       let metric₂ := DFP.SecondLeg.outputMetric ε p h
       let spectral₂ := DFP.SecondLeg.spectralFactors ε p h
       let gradient₂ := DFP.SecondLeg.gradientFactors ε p h
       let F₁ := DFP.FirstLeg.frame ε p h
       let F₂ := DFP.SecondLeg.frame ε p h
       let observable := DFP.TwoLeg.observableMap x
       ![B₁, C₁,
         RealSymmetric2.high (metric₁ 0 0) (metric₁ 0 1) (metric₁ 1 1),
         RealSymmetric2.lowDenom (metric₁ 0 0) (metric₁ 0 1) (metric₁ 1 1),
         spectral₁.2 * gradient₁.2, spectral₁.1 * gradient₁.1 ^ 2,
         beta, gamma,
         RealSymmetric2.high (metric₂ 0 0) (metric₂ 0 1) (metric₂ 1 1),
         RealSymmetric2.lowDenom (metric₂ 0 0) (metric₂ 0 1) (metric₂ 1 1),
         spectral₂.2 * gradient₂.2, spectral₂.1 * gradient₂.1 ^ 2,
         (DFP.SecondLeg.canonicalFactors ε p h).1,
         (DFP.FirstLeg.coordinates ε p h).1,
         (DFP.SecondLeg.coordinates ε p h).1,
         (F₁ * F₂) 0 0,
         Real.pi / 2 - |observable.firstEndpointAngleIncrement.toReal|,
         Real.pi / 2 - |observable.secondEndpointAngleIncrement.toReal|] i) := by
  refine Fin.addCases (m := 13) (n := 5) (fun j => ?_) (fun j => ?_) i
  · rw [observableDomainFactors_state]
    have h := DFP.TwoLeg.StateJet.domainFactors_apply θ ε j
    simp only [DFP.TwoLeg.graphJetPath_apply, DFP.TwoLeg.radiusFactor,
      DFP.SecondLeg.canonicalFactors] at h ⊢
    fin_cases j
    all_goals simpa using h
  · rw [observableDomainFactors_branch]
    have h := observableBranchFactors_apply
      (DFP.TwoLeg.graphJetPath θ.1.1 θ.1.2 θ.2.1 θ.2.2 ε) j
    simp only [DFP.TwoLeg.graphJetPath_apply] at h ⊢
    fin_cases j
    all_goals simpa using h

/-- On a closed graph-coefficient ball of nonnegative radius, all state and observable branch
margins have a common positive lower bound. For each positive remainder coefficient, one
scale radius preserves the margin bound and controls the order-nine Taylor remainder. -/
theorem observableJetsCommonDomain (B : ℝ) (hB : 0 ≤ B) :
    let f := graphObservableFamily
    let J := fun θ ↦ FiniteTaylorJet.ofFunction ℝ 9 (f θ) 0
    ∃ m > 0, ∀ C > 0, ∃ δ ∈ Set.Ioo (0 : ℝ) (1 / 4),
      ∀ θ ∈ Metric.closedBall (0 : (ℝ × ℝ) × (ℝ × ℝ)) B,
        ∀ ε : ℝ, |ε| < δ →
          (∀ i : Fin 18, m ≤ observableDomainFactors θ ε i) ∧
            ‖(J θ).remainder (f θ) 0 ε‖ ≤ C * |ε| ^ 9 := by
  dsimp only
  obtain ⟨ms, hms, δs, hδs, hs⟩ :=
    DFP.TwoLeg.StateJet.exists_pos_le_domainFactors_near_zero B hB
  obtain ⟨mb, hmb, δb, hδb, hb⟩ := exists_pos_le_observableBranchFactors_near_zero B hB
  let m := min ms mb
  have hm : 0 < m := by
    exact lt_min hms hmb
  refine ⟨m, hm, ?_⟩
  intro C hC
  have huniform := graphObservableFamily_uniformOn B
  obtain ⟨δr, hδr, hr⟩ :=
    FiniteTaylorJet.IsUniformRemainderOn.bound (huniform.remainder C hC)
  let δ := min δs (min δb (min δr (1 / 8)))
  have hδ : 0 < δ := by
    dsimp only [δ]
    exact lt_min hδs (lt_min hδb (lt_min hδr (by norm_num)))
  have hδquarter : δ < 1 / 4 := by
    have hδeighth : δ ≤ 1 / 8 := by
      dsimp only [δ]
      exact (min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_right _ _))
    linarith
  refine ⟨δ, ⟨hδ, hδquarter⟩, ?_⟩
  intro θ hθ ε hε
  have hεs : |ε| < δs := hε.trans_le (by
    dsimp only [δ]
    exact min_le_left _ _)
  have hεb : |ε| < δb := hε.trans_le (by
    dsimp only [δ]
    exact (min_le_right _ _).trans (min_le_left _ _))
  have hεr : |ε| < δr := hε.trans_le (by
    dsimp only [δ]
    exact (min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _)))
  constructor
  · intro i
    refine Fin.addCases (m := 13) (n := 5) (fun j ↦ ?_) (fun j ↦ ?_) i
    · rw [observableDomainFactors, Fin.append_left]
      exact (min_le_left ms mb).trans (hs θ hθ j ε hεs)
    · rw [observableDomainFactors, Fin.append_right]
      exact (min_le_right ms mb).trans (hb θ hθ j ε hεb)
  · have hrem := hr θ hθ ε (by simpa only [Real.norm_eq_abs] using hεr)
    calc
      ‖(FiniteTaylorJet.ofFunction ℝ 9 (graphObservableFamily θ) 0).remainder
          (graphObservableFamily θ) 0 ε‖
          ≤ C * ‖ε‖ ^ (9 : ℝ) := hrem
      _ = C * |ε| ^ (9 : ℕ) := by
        rw [Real.norm_eq_abs]
        exact congrArg (fun z : ℝ ↦ C * z) (Real.rpow_natCast |ε| 9)

end DFP.TwoLeg
