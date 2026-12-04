/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Papers/DFP_wolfe_local/README.md (Contributors).
-/

module

public import ReasLib.Optimization.DFP.TwoPhaseControls.StateMap.Linearization
public import ReasLib.Optimization.DFP.TwoPhaseOrbit
public import ReasLib.Optimization.DFP.AbstractSecantStep.Wolfe
public import ReasLib.Analysis.Calculus.LocalCutoff.CenterStable
public import ReasLib.Analysis.Calculus.LocalInvariantGraph
public import ReasLib.Analysis.Calculus.LocalInvariantGraph.GraphIterateBounds
public import ReasLib.Optimization.DFP.TwoPhaseControls.AmplitudeJet
public import ReasLib.Optimization.DFP.TwoPhaseOrbit.CenterDisplacement
public import ReasLib.Optimization.DFP.TwoPhaseOrbit.CenterTailUniform
public import ReasLib.Optimization.DFP.TwoPhaseOrbit.CenterConvergence
public import ReasLib.Optimization.DFP.TwoPhaseOrbit.AmplitudeTail
public import ReasLib.Optimization.DFP.TwoPhaseOrbit.FrameAngleDivergence
public import ReasLib.Topology.Real.VanishingStepModulo
public import ReasLib.Optimization.DFP.TwoPhaseOrbit.EndpointSet
public import ReasLib.LinearAlgebra.Matrix.OrthogonalTransport
public import ReasLib.Topology.Sequences.Interleave
public import ReasLib.Optimization.DFP.TwoPhaseOrbit.StepLength
public import ReasLib.Optimization.DFP.TwoPhaseOrbit.EndpointGradientLimit
public import ReasLib.Optimization.DFP.TwoPhaseOrbit.PhaseRadiusApproximation
public import ReasLib.Optimization.DFP.TwoPhaseOrbit.EndpointCorrection
import all ReasLib.Geometry.Euclidean.Plane.Rotation
import all ReasLib.LinearAlgebra.Matrix.RealSymmetric2
import all ReasLib.Optimization.DFP.SpectralRecovery
import all ReasLib.Optimization.DFP.TwoPhaseControls.FirstLeg
import all ReasLib.Optimization.DFP.TwoPhaseControls.SlowCurve
import all ReasLib.Analysis.Calculus.LocalInvariantGraph
public import ReasLib.Optimization.DFP.CenterManifold.RegularStep
public import ReasLib.Optimization.DFP.CenterManifold.Graph

/-!
# The separate spectral recurrence of Section 6

The regular one-step formulas below are the exact inverse DFP update in the
current eigenbasis. The two controls keep the same cycle scale while the
intermediate eigenbasis changes. The signed two-step map and its linearization
are those of `cm-two-step-map`, independently of the polar construction.

The source C⁷ graph is constructed from uniform C⁸ zero-start graph-transform
iterates and Arzelà–Ascoli. `centerProposition` includes the literal initialization,
infinite actual recurrence and inverse-cubic scale law for every sufficiently
small positive initial scale. The Section 6.3 interfaces retain the same physical
orbit, source frame first crossings, cancellation constants and limiting circle.
No polar or earlier counterexample existence theorem is used here.
-/

public section

noncomputable section

open Filter
open scoped Asymptotics EuclideanSpace Matrix Topology


namespace ReasLib.Optimization.DFP.CenterManifold



theorem prescribedInitialization (p h : ℝ → ℝ) (ε₀ : ℝ) :
    (DFP.TwoPhaseOrbit.State.initial p h ε₀).point =
        WithLp.toLp 2 ![(1 : ℝ), p ε₀ * ε₀ ^ 2] ∧
      (DFP.TwoPhaseOrbit.State.initial p h ε₀).gradient =
        WithLp.toLp 2 ![(1 : ℝ), p ε₀ * ε₀ ^ 2] ∧
      (DFP.TwoPhaseOrbit.State.initial p h ε₀).metric =
        Matrix.diagonal ![h ε₀ * p ε₀ * ε₀ ^ 4, h ε₀] := by
  have hgradient : (DFP.TwoPhaseOrbit.State.initial p h ε₀).gradient =
      WithLp.toLp 2 ![(1 : ℝ), p ε₀ * ε₀ ^ 2] := by
    rw [DFP.TwoPhaseOrbit.State.gradient_def,
      DFP.TwoPhaseOrbit.State.initial_amplitude, DFP.TwoPhaseOrbit.State.initial_frame,
      DFP.TwoPhaseOrbit.State.initial_p, DFP.TwoPhaseOrbit.State.initial_epsilon]
    simp
  refine ⟨?_, hgradient, ?_⟩
  · rw [DFP.TwoPhaseOrbit.State.initial_point, hgradient]
  · rw [DFP.TwoPhaseOrbit.State.metric_def, DFP.TwoPhaseOrbit.State.initial_frame,
      DFP.TwoPhaseOrbit.State.initial_h, DFP.TwoPhaseOrbit.State.initial_p,
      DFP.TwoPhaseOrbit.State.initial_epsilon]
    simp

/-- the second-stage factor package exposes
its spectral, gradient, and canonical pairs. -/

theorem secondFactors_apply (ε p h : ℝ) :
    DFP.SecondLeg.factors ε p h =
      (DFP.SecondLeg.spectralFactors ε p h, DFP.SecondLeg.gradientFactors ε p h,
        DFP.SecondLeg.canonicalFactors ε p h) := by
  exact DFP.SecondLeg.factors_apply ε p h

/-- the ten positive removable factors for
both actual stages, in spectral, gradient, and radius order. -/

def twoStageFactors (x : ℝ × ℝ × ℝ) : Fin 10 → ℝ :=
  let first := DFP.FirstLeg.factors x.1 x.2.1 x.2.2
  let second := DFP.SecondLeg.factors x.1 x.2.1 x.2.2
  ![first.1.1, first.1.2, first.2.1.1, first.2.1.2, first.2.2.1,
    second.1.1, second.1.2, second.2.1.1, second.2.1.2, second.2.2.1]

/-- the ten-factor interface refers to the
original stage spectral, gradient, and radius factors. -/

theorem twoStageFactors_apply (ε p h : ℝ) :
    twoStageFactors (ε, p, h) =
      ![(DFP.FirstLeg.spectralFactors ε p h).1, (DFP.FirstLeg.spectralFactors ε p h).2,
        (DFP.FirstLeg.gradientFactors ε p h).1, (DFP.FirstLeg.gradientFactors ε p h).2,
        (DFP.FirstLeg.canonicalFactors ε p h).1,
        (DFP.SecondLeg.spectralFactors ε p h).1, (DFP.SecondLeg.spectralFactors ε p h).2,
        (DFP.SecondLeg.gradientFactors ε p h).1, (DFP.SecondLeg.gradientFactors ε p h).2,
        (DFP.SecondLeg.canonicalFactors ε p h).1] := by
  simp only [twoStageFactors, DFP.FirstLeg.factors_apply, secondFactors_apply]

/-- both actual stages have continuous
removable factor data at the common base state. -/

theorem twoStageFactors_continuousAt :
    ContinuousAt twoStageFactors ((0, 2, 1) : ℝ × ℝ × ℝ) := by
  have hfirst := DFP.FirstLeg.factorsAnalytic.continuousAt
  have hsecond := DFP.SecondLeg.factorsAnalytic.continuousAt
  unfold twoStageFactors
  fun_prop

/-- the ten actual stage factors at the
base state are `(2,1,1,1,2,2,1,1,2,1)`. -/

theorem twoStageFactors_base :
    twoStageFactors ((0, 2, 1) : ℝ × ℝ × ℝ) =
      ![(2 : ℝ), 1, 1, 1, 2, 2, 1, 1, 2, 1] := by
  simp only [twoStageFactors, DFP.FirstLeg.factorsBase, DFP.SecondLeg.factorsBase]

/-- one fixed neighborhood bounds all ten
actual stage factors strictly above `1/2`. -/

theorem twoStageFactors_eventually_half_lt :
    ∀ᶠ x in 𝓝 ((0, 2, 1) : ℝ × ℝ × ℝ),
      ∀ i, (1 / 2 : ℝ) < twoStageFactors x i := by
  apply Filter.eventually_all.mpr
  intro i
  have hbase : (1 / 2 : ℝ) < twoStageFactors ((0, 2, 1) : ℝ × ℝ × ℝ) i := by
    rw [twoStageFactors_base]
    fin_cases i
    all_goals norm_num
  have hcontinuous := (continuous_apply i).continuousAt.comp twoStageFactors_continuousAt
  exact hcontinuous.eventually (Ioi_mem_nhds hbase)

/-- positive scale, amplitude, and oriented
frame give valid actual two-stage data on a fixed neighborhood of `(0,2,1)`. -/

theorem phaseValidity_near_base :
    ∀ᶠ x in 𝓝 ((0, 2, 1) : ℝ × ℝ × ℝ),
      ∀ s : DFP.TwoPhaseOrbit.State, s.coordinates = x →
        s.frame ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ →
        0 < s.amplitude → 0 < s.ε → s.PhaseValidity := by
  have hshape : ∀ᶠ x : ℝ × ℝ × ℝ in 𝓝 (0, 2, 1), 0 < x.2.1 := by
    have hbase : (0 : ℝ) < 2 := by norm_num
    exact (continuousAt_fst.comp continuousAt_snd).eventually (Ioi_mem_nhds hbase)
  have hhigh : ∀ᶠ x : ℝ × ℝ × ℝ in 𝓝 (0, 2, 1), 0 < x.2.2 := by
    have hbase : (0 : ℝ) < 1 := by norm_num
    exact (continuousAt_snd.comp continuousAt_snd).eventually (Ioi_mem_nhds hbase)
  have hscale : ∀ᶠ x : ℝ × ℝ × ℝ in 𝓝 (0, 2, 1), x.1 < 1 / 4 := by
    have hbase : (0 : ℝ) < 1 / 4 := by norm_num
    exact continuousAt_fst.eventually (Iio_mem_nhds hbase)
  filter_upwards [twoStageFactors_eventually_half_lt, hshape, hhigh, hscale]
    with x hfactor hp hh hεlt
  intro s hcoordinates hframe hG hε
  have htuple : (s.ε, s.p, s.h) = x := by
    rw [← DFP.TwoPhaseOrbit.State.coordinates_def]
    exact hcoordinates
  rw [← htuple] at hfactor hp hh hεlt
  have hpositive : ∀ i, 0 < twoStageFactors (s.ε, s.p, s.h) i := by
    intro i
    have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
    exact hhalf.trans (hfactor i)
  apply DFP.TwoPhaseOrbit.State.PhaseValidity.ofComponents s hframe hε hεlt hp hh hG
  · simpa [twoStageFactors_apply] using hpositive 0
  · simpa [twoStageFactors_apply] using hpositive 1
  · simpa [twoStageFactors_apply] using hpositive 2
  · simpa [twoStageFactors_apply] using hpositive 3
  · simpa [twoStageFactors_apply] using hpositive 4
  · simpa [twoStageFactors_apply] using hpositive 5
  · simpa [twoStageFactors_apply] using hpositive 6
  · simpa [twoStageFactors_apply] using hpositive 7
  · simpa [twoStageFactors_apply] using hpositive 8
  · simpa [twoStageFactors_apply] using hpositive 9

/-- a fixed regular neighborhood gives exact
agreement with both actual inverse DFP stages, without any invariant-graph premise. -/

theorem exactCycle_near_base :
    ∃ δ > 0, ∀ s : DFP.TwoPhaseOrbit.State,
      dist s.coordinates (0, 2, 1) < δ →
        s.frame ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ →
        0 < s.amplitude → 0 < s.ε → s.ExactCycle := by
  obtain ⟨δ, hδ, hvalid⟩ := Metric.eventually_nhds_iff.mp phaseValidity_near_base
  refine ⟨δ, hδ, ?_⟩
  intro s hdist hframe hG hε
  exact DFP.TwoPhaseOrbit.State.exactCycle_of_phaseValidity s
    (hvalid hdist s rfl hframe hG hε)

/-- both exact stages use the incoming
cycle scale `ε`, with ratios `2/3`, `1/3`; the second uses the updated frame. -/

theorem alternatingControls (s : DFP.TwoPhaseOrbit.State) (h : s.PhaseValidity) :
    (DFP.TwoPhaseOrbit.State.firstStep s h).secantMatrix = !![1, s.ε; s.ε, 1] ∧
      (DFP.TwoPhaseOrbit.State.firstStep s h).tau = 2 / 3 ∧
      (DFP.TwoPhaseOrbit.State.secondStep s h).secantMatrix =
        !![1, -2 * s.ε; -2 * s.ε, 1] ∧
      (DFP.TwoPhaseOrbit.State.secondStep s h).tau = 1 / 3 ∧
      s.middleFrame = s.frame * DFP.FirstLeg.frame s.ε s.p s.h := by
  simp only [DFP.TwoPhaseOrbit.State.firstStep_secantMatrix,
    DFP.TwoPhaseOrbit.State.firstStep_tau, DFP.TwoPhaseOrbit.State.secondStep_secantMatrix,
    DFP.TwoPhaseOrbit.State.secondStep_tau, TwoPhaseControls.first_matrix,
    TwoPhaseControls.second_matrix, TwoPhaseControls.first_tau, TwoPhaseControls.second_tau,
    DFP.TwoPhaseOrbit.State.middleFrame_def, and_self]

/-- actual physical successor coordinates
and frame are the source signed two-step map and its two ordered eigenframe updates. -/

theorem physicalTwoStep (s : DFP.TwoPhaseOrbit.State) :
    s.next.coordinates = DFP.TwoLeg.stateMap s.coordinates ∧
      s.next.frame = s.middleFrame * DFP.SecondLeg.frame s.ε s.p s.h ∧
      s.next.point = s.point + s.firstDisplacement + s.secondDisplacement := by
  exact ⟨DFP.TwoPhaseOrbit.State.next_coordinates s,
    DFP.TwoPhaseOrbit.State.next_frame s,
    (DFP.TwoPhaseOrbit.State.next_point s).trans
      (congrArg (fun x ↦ x + s.secondDisplacement)
        (DFP.TwoPhaseOrbit.State.middlePoint_def s))⟩

/-- orthogonal congruence preserves positive
definiteness of the actual local inverse Hessian. -/

theorem frameConjugate_posDef (H R : Matrix (Fin 2) (Fin 2) ℝ)
    (hH : H.PosDef) (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ) :
    (R * H * R.transpose).PosDef := by
  have hdet : R.det = 1 := (Matrix.mem_specialOrthogonalGroup_iff.mp hR).2
  have hunit : IsUnit R := by
    apply (Matrix.isUnit_iff_isUnit_det R).mpr
    rw [hdet]
    exact isUnit_one
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial R, ← Matrix.star_eq_conjTranspose]
  exact (Matrix.IsUnit.posDef_star_right_conjugate_iff hunit).mpr hH

/-- the first source eigenframe update
preserves the orientation of the physical middle frame. -/

theorem middleFrame_oriented (s : DFP.TwoPhaseOrbit.State) (h : s.PhaseValidity) :
    s.middleFrame ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ := by
  rw [DFP.TwoPhaseOrbit.State.middleFrame_def]
  exact mul_mem h.frame_specialOrthogonal
    (DFP.FirstLeg.frame_mem_specialOrthogonalGroup s.ε s.p s.h
      (ne_of_gt h.firstGradientLow_pos))

/-- all three physical inverse Hessians
in an admissible source cycle are positive definite. -/

theorem physicalMatrices_posDef (s : DFP.TwoPhaseOrbit.State) (h : s.PhaseValidity) :
    s.metric.PosDef ∧ s.middleMetric.PosDef ∧ s.next.metric.PosDef := by
  have hfirst := DFP.TwoPhaseOrbit.State.firstPhaseExact_of_phaseValidity s h
  have hsecond := DFP.TwoPhaseOrbit.State.secondPhaseExact_of_phaseValidity s h
  constructor
  · rw [DFP.TwoPhaseOrbit.State.metric_def]
    exact frameConjugate_posDef _ _
      (DFP.TwoPhaseOrbit.State.firstStep_inverseHessian_posDef s h)
      h.frame_specialOrthogonal
  · constructor
    · rw [hfirst.metric]
      exact frameConjugate_posDef _ _
        (DFP.TwoPhaseOrbit.State.firstStep s h).nextInverseHessian_posDef
        h.frame_specialOrthogonal
    · rw [hsecond.metric]
      exact frameConjugate_posDef _ _
        (DFP.TwoPhaseOrbit.State.secondStep s h).nextInverseHessian_posDef
        (middleFrame_oriented s h)

/-- a single fixed neighborhood gives two
exact source stages and positive physical matrices, before any initial scale is selected. -/

theorem localSpectralRecurrence :
    ∃ δ > 0, ∀ s : DFP.TwoPhaseOrbit.State,
      dist s.coordinates (0, 2, 1) < δ →
        s.frame ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ →
        0 < s.amplitude → 0 < s.ε →
        s.ExactCycle ∧ s.metric.PosDef ∧ s.middleMetric.PosDef ∧ s.next.metric.PosDef := by
  obtain ⟨δ, hδ, hexact⟩ := exactCycle_near_base
  refine ⟨δ, hδ, ?_⟩
  intro s hdist hframe hG hε
  have hcycle := hexact s hdist hframe hG hε
  exact ⟨hcycle, physicalMatrices_posDef s hcycle.valid⟩

/-- the first-stage source formulas agree
with the actual first leg in a valid physical cycle. -/

theorem firstStageRegularStep (s : DFP.TwoPhaseOrbit.State) (h : s.PhaseValidity) :
    DFP.FirstLeg.outputMetric s.ε s.p s.h = regularMetric s.p s.h (s.ε ^ 2) s.ε ∧
      s.amplitude • DFP.FirstLeg.outputGradient s.ε s.p s.h =
        s.amplitude • regularGradient s.p (s.ε ^ 2) s.ε (2 / 3) := by
  have hmetric : (DFP.TwoPhaseOrbit.State.firstStep s h).inverseHessian =
      Matrix.diagonal ![s.h * s.p * (s.ε ^ 2) ^ 2, s.h] := by
    rw [DFP.TwoPhaseOrbit.State.firstStep_inverseHessian, ← pow_mul]
  have hgradient : (DFP.TwoPhaseOrbit.State.firstStep s h).gradient =
      s.amplitude • ![(1 : ℝ), s.p * s.ε ^ 2] :=
    DFP.TwoPhaseOrbit.State.firstStep_gradient s h
  have hcontrol : (DFP.TwoPhaseOrbit.State.firstStep s h).secantMatrix =
      !![1, s.ε; s.ε, 1] := by
    rw [DFP.TwoPhaseOrbit.State.firstStep_secantMatrix, TwoPhaseControls.first_matrix]
  have houtput := DFP.TwoPhaseOrbit.State.firstStep_output s h
  constructor
  · exact (congrArg Prod.fst houtput).symm.trans
      (spectralMetricUpdate _ s.p s.h (s.ε ^ 2) s.ε s.amplitude
        hmetric hgradient hcontrol)
  · have hregular := spectralGradientUpdate (DFP.TwoPhaseOrbit.State.firstStep s h)
      s.p s.h (s.ε ^ 2) s.ε s.amplitude hmetric hgradient hcontrol
    rw [DFP.TwoPhaseOrbit.State.firstStep_tau, TwoPhaseControls.first_tau] at hregular
    exact (congrArg Prod.snd houtput).symm.trans hregular

/-- the first canonical factors expose the
source recovery quotients for the updated radius and shape. -/

theorem firstCanonicalFactors_apply (ε p h : ℝ) :
    DFP.FirstLeg.canonicalFactors ε p h =
      ((DFP.FirstLeg.spectralFactors ε p h).1 *
          (DFP.FirstLeg.gradientFactors ε p h).1 /
          ((DFP.FirstLeg.spectralFactors ε p h).2 *
            (DFP.FirstLeg.gradientFactors ε p h).2),
        (DFP.FirstLeg.spectralFactors ε p h).2 *
          (DFP.FirstLeg.gradientFactors ε p h).2 ^ 2 /
          ((DFP.FirstLeg.spectralFactors ε p h).1 *
            (DFP.FirstLeg.gradientFactors ε p h).1 ^ 2)) := by
  rfl

/-- after the first rotation the second
step's actual inputs have precisely the recovered `pnew,hnew,rnew,Gnew` form. -/

theorem middleCanonicalInput (s : DFP.TwoPhaseOrbit.State) (h : s.PhaseValidity) :
    (DFP.TwoPhaseOrbit.State.secondStep s h).inverseHessian =
      Matrix.diagonal
        ![(DFP.FirstLeg.spectralFactors s.ε s.p s.h).2 *
            (DFP.FirstLeg.canonicalFactors s.ε s.p s.h).2 *
            (s.ε ^ 2 * (DFP.FirstLeg.canonicalFactors s.ε s.p s.h).1) ^ 2,
          (DFP.FirstLeg.spectralFactors s.ε s.p s.h).2] ∧
      (DFP.TwoPhaseOrbit.State.secondStep s h).gradient =
        (s.amplitude * (DFP.FirstLeg.gradientFactors s.ε s.p s.h).1) •
          ![(1 : ℝ), (DFP.FirstLeg.canonicalFactors s.ε s.p s.h).2 *
            (s.ε ^ 2 * (DFP.FirstLeg.canonicalFactors s.ε s.p s.h).1)] := by
  have hL := ne_of_gt h.firstSpectralLow_pos
  have hH := ne_of_gt h.firstSpectralHigh_pos
  have hQ := ne_of_gt h.firstGradientLow_pos
  have hU := ne_of_gt h.firstGradientHigh_pos
  constructor
  · rw [DFP.TwoPhaseOrbit.State.secondStep_inverseHessian, firstCanonicalFactors_apply]
    congr 1
    ext i
    fin_cases i
    · norm_num
      field_simp [hL, hH, hQ, hU]
    · norm_num
  · rw [DFP.TwoPhaseOrbit.State.secondStep_gradient, firstCanonicalFactors_apply]
    ext i
    fin_cases i
    · norm_num
    · norm_num
      field_simp [hL, hH, hQ, hU]

/-- the actual second leg is the same regular
step applied to the UPDATED spectral coordinates and the ORIGINAL cycle scale. -/

theorem secondStageRegularStep (s : DFP.TwoPhaseOrbit.State) (h : s.PhaseValidity) :
    DFP.SecondLeg.outputMetric s.ε s.p s.h =
      regularMetric (DFP.FirstLeg.canonicalFactors s.ε s.p s.h).2
        (DFP.FirstLeg.spectralFactors s.ε s.p s.h).2
        (s.ε ^ 2 * (DFP.FirstLeg.canonicalFactors s.ε s.p s.h).1) (-2 * s.ε) ∧
      s.amplitude • DFP.SecondLeg.outputGradient s.ε s.p s.h =
        (s.amplitude * (DFP.FirstLeg.gradientFactors s.ε s.p s.h).1) •
          regularGradient (DFP.FirstLeg.canonicalFactors s.ε s.p s.h).2
            (s.ε ^ 2 * (DFP.FirstLeg.canonicalFactors s.ε s.p s.h).1)
            (-2 * s.ε) (1 / 3) := by
  obtain ⟨hmetric, hgradient⟩ := middleCanonicalInput s h
  have hcontrol : (DFP.TwoPhaseOrbit.State.secondStep s h).secantMatrix =
      !![1, -2 * s.ε; -2 * s.ε, 1] := by
    rw [DFP.TwoPhaseOrbit.State.secondStep_secantMatrix, TwoPhaseControls.second_matrix]
  have houtput := DFP.TwoPhaseOrbit.State.secondStep_output s h
  constructor
  · exact (congrArg Prod.fst houtput).symm.trans
      (spectralMetricUpdate _ _ _ _ _ _ hmetric hgradient hcontrol)
  · have hregular := spectralGradientUpdate (DFP.TwoPhaseOrbit.State.secondStep s h)
      _ _ _ _ _ hmetric hgradient hcontrol
    rw [DFP.TwoPhaseOrbit.State.secondStep_tau, TwoPhaseControls.second_tau] at hregular
    exact (congrArg Prod.snd houtput).symm.trans hregular

/-- the parameter choices in the source graph
transform make its slope, uniform contraction, and all order-2 through order-8
highest-derivative coefficients strictly contractive simultaneously. -/

theorem orbitScale_succ_eq_stateMap (p h : ℝ → ℝ) (ε₀ : ℝ) (j : ℕ) :
    ((DFP.TwoPhaseOrbit.ofSlowCurve p h ε₀).state (j + 1)).ε =
      (DFP.TwoLeg.stateMap
        (((DFP.TwoPhaseOrbit.ofSlowCurve p h ε₀).state j).ε,
          ((DFP.TwoPhaseOrbit.ofSlowCurve p h ε₀).state j).p,
          ((DFP.TwoPhaseOrbit.ofSlowCurve p h ε₀).state j).h)).1 := by
  rw [DFP.TwoPhaseOrbit.ofSlowCurve_succ]
  have hraw := congrArg Prod.fst (DFP.TwoPhaseOrbit.State.next_coordinates
    ((DFP.TwoPhaseOrbit.ofSlowCurve p h ε₀).state j))
  simpa only [DFP.TwoPhaseOrbit.State.coordinates_def] using hraw

/-- the actual source amplitudes have the
FULL uniform quadratic remainder `Gⱼ−G∞−(13/3)G∞εⱼ = O(εⱼ²)` in
cm-limiting-scales. Constants are selected before every small initial scale. -/

theorem slowCurveAmplitudeQuadraticTail (curve : DFP.TwoLeg.SlowCurve) :
    ∃ εbar ∈ Set.Ioo (0 : ℝ) (1 / 4), ∃ K > 0,
      ∀ ε₀ ∈ Set.Ioc 0 εbar,
        let orbit := DFP.TwoPhaseOrbit.ofSlowCurve curve.shape curve.high ε₀
        ∃ Glim > 0,
          Tendsto (fun j : ℕ ↦ (orbit.state j).amplitude) atTop (𝓝 Glim) ∧
          ∀ j : ℕ, |(orbit.state j).amplitude - Glim -
            (13 / 3) * Glim * (orbit.state j).ε| ≤ K * (orbit.state j).ε ^ 2 := by
  have hfiveSix : 5 < 6 := by norm_num
  have hsixFive : (fun ε : ℝ ↦ ε ^ 6) =O[𝓝 0] (fun ε : ℝ ↦ ε ^ 5) :=
    (Asymptotics.isLittleO_pow_pow hfiveSix).isBigO
  have hscaleSix :
      (fun ε : ℝ ↦ (DFP.TwoLeg.stateMap (ε, curve.shape ε, curve.high ε)).1 -
        (ε - (3 / 2) * ε ^ 4 + (5 / 4) * ε ^ 5)) =O[𝓝 0]
        (fun ε : ℝ ↦ ε ^ 6) := by
    simpa only [DFP.TwoLeg.stateMap_fst] using
      DFP.TwoLeg.slowGraphSignedRecurrence curve.shape curve.high
        curve.shapeRemainder curve.highRemainder
  have hcorrection : (fun ε : ℝ ↦ (5 / 4) * ε ^ 5) =O[𝓝 0]
      (fun ε : ℝ ↦ ε ^ 5) :=
    (Asymptotics.isBigO_refl (fun ε : ℝ ↦ ε ^ 5) (𝓝 0)).const_mul_left (5 / 4)
  have hscaleFive :
      (fun ε : ℝ ↦ (DFP.TwoLeg.stateMap (ε, curve.shape ε, curve.high ε)).1 - ε +
        (3 / 2) * ε ^ 4) =O[𝓝 0] (fun ε : ℝ ↦ ε ^ 5) := by
    apply ((hscaleSix.trans hsixFive).add hcorrection).congr'
    · filter_upwards [] with ε
      ring
    · rfl
  have hratioFive :
      (fun ε : ℝ ↦ (DFP.TwoLeg.observableMap (ε, curve.shape ε, curve.high ε)).amplitudeRatio -
        1 + (13 / 2) * ε ^ 4) =O[𝓝 0] (fun ε : ℝ ↦ ε ^ 5) := by
    apply ((slowCurveAmplitudeExpansion curve).trans hsixFive).congr'
    · filter_upwards [] with ε
      ring
    · rfl
  obtain ⟨Cε, hCε, δε, hδε, hscaleLocal⟩ :=
    Asymptotics.IsUniformRemainderOn.exists_pos_natPow_bound_of_isBigO hscaleFive
  obtain ⟨CG, hCG, δG, hδG, hratioLocal⟩ :=
    Asymptotics.IsUniformRemainderOn.exists_pos_natPow_bound_of_isBigO hratioFive
  obtain ⟨ηGraph, hηGraph, hgraph⟩ := slowCurveStateOnGraph curve
  obtain ⟨ηScale, hηScale, hscale⟩ := slowCurveScaleAsymptotic curve
  obtain ⟨ηAmplitude, hηAmplitude, Gmin, hGmin, M, hGminM, hamplitude⟩ :=
    DFP.TwoPhaseOrbit.slowCurveAmplitudeUniformBounds curve.shape curve.high
      curve.isInvariant curve.shapeRemainder curve.highRemainder
  let εbar := min ηAmplitude (min ηGraph (min ηScale
    (min (δε / 2) (min (δG / 2) (min (3 / 26) (1 / (2 * (Cε + 1))))))))
  have hden : 0 < 2 * (Cε + 1) := by positivity
  have hcap : (0 : ℝ) < 3 / 26 := by norm_num
  have hεbarPos : 0 < εbar := by
    exact lt_min hηAmplitude.1 (lt_min hηGraph.1 (lt_min hηScale
      (lt_min (half_pos hδε) (lt_min (half_pos hδG) (lt_min hcap (one_div_pos.mpr hden))))))
  have hεbarLt : εbar < 1 / 4 := (min_le_left _ _).trans_lt hηAmplitude.2
  let K : ℝ := 2 * (M * (CG + (13 / 3) * Cε + 169 / 6) + (169 / 9) * M)
  have hM : 0 < M := hGmin.trans_le hGminM
  have hK : 0 < K := by
    dsimp only [K]
    positivity
  refine ⟨εbar, ⟨hεbarPos, hεbarLt⟩, K, hK, ?_⟩
  intro ε₀ hε₀
  dsimp only
  let orbit := DFP.TwoPhaseOrbit.ofSlowCurve curve.shape curve.high ε₀
  let a : ℕ → ℝ := fun j ↦ (orbit.state j).amplitude
  let ε : ℕ → ℝ := fun j ↦ (orbit.state j).ε
  have hsmall : ε₀ ≤ ηAmplitude ∧ ε₀ ≤ ηGraph ∧ ε₀ ≤ ηScale ∧ ε₀ ≤ δε / 2 ∧
      ε₀ ≤ δG / 2 ∧ ε₀ ≤ 3 / 26 ∧ ε₀ ≤ 1 / (2 * (Cε + 1)) := by
    simpa only [εbar, le_min_iff] using hε₀.2
  have hεAmplitude : ε₀ ∈ Set.Ioc 0 ηAmplitude := ⟨hε₀.1, hsmall.1⟩
  have hεGraph : ε₀ ∈ Set.Ioc 0 ηGraph := ⟨hε₀.1, hsmall.2.1⟩
  have hεScale : ε₀ ∈ Set.Ioc 0 ηScale := ⟨hε₀.1, hsmall.2.2.1⟩
  obtain ⟨Glim, hGlimRange, hlimit, hbounds⟩ := hamplitude ε₀ hεAmplitude
  have hGlim : 0 < Glim := hGmin.trans_le hGlimRange.1
  have ha (j : ℕ) : 0 < a j := hGmin.trans_le (hbounds j).1
  have haM (j : ℕ) : a j ≤ M := (hbounds j).2
  have hεPositive (j : ℕ) : 0 < ε j := (hgraph ε₀ hεGraph j).2.1
  have hεBound (j : ℕ) : ε j ≤ ε₀ := (hgraph ε₀ hεGraph j).2.2
  have hεZero : Tendsto ε atTop (𝓝 0) :=
    (hscale ε₀ hεScale).symm.tendsto_nhds inverseCubicScale_tendsto_zero
  have hcoordinates (j : ℕ) : (orbit.state j).coordinates =
      (ε j, curve.shape (ε j), curve.high (ε j)) := by
    rw [DFP.TwoPhaseOrbit.State.coordinates_def]
    exact congrArg (fun z : ℝ × ℝ ↦ (ε j, z)) (hgraph ε₀ hεGraph j).1
  have hnextScale (j : ℕ) : ε (j + 1) =
      (DFP.TwoLeg.stateMap (ε j, curve.shape (ε j), curve.high (ε j))).1 := by
    have hraw : ε (j + 1) =
        (DFP.TwoLeg.stateMap ((orbit.state j).ε, (orbit.state j).p, (orbit.state j).h)).1 :=
      orbitScale_succ_eq_stateMap curve.shape curve.high ε₀ j
    rw [← DFP.TwoPhaseOrbit.State.coordinates_def, hcoordinates] at hraw
    exact hraw
  have hnextAmplitude (j : ℕ) : a (j + 1) / a j =
      (DFP.TwoLeg.observableMap (ε j, curve.shape (ε j), curve.high (ε j))).amplitudeRatio := by
    have hsuccessor : orbit.state (j + 1) = (orbit.state j).next :=
      DFP.TwoPhaseOrbit.ofSlowCurve_succ curve.shape curve.high ε₀ j
    dsimp only [a]
    rw [hsuccessor, DFP.TwoPhaseOrbit.State.nextAmplitudeRatio _ (ne_of_gt (ha j)), hcoordinates]
  have hscaleBound (j : ℕ) :
      |ε (j + 1) - ε j + (3 / 2) * ε j ^ 4| ≤ Cε * ε j ^ 5 := by
    have hdist : |ε j| < δε := by
      rw [abs_of_pos (hεPositive j)]
      exact ((hεBound j).trans hsmall.2.2.2.1).trans_lt (half_lt_self hδε)
    have hraw := hscaleLocal (ε j) hdist
    rw [← hnextScale j] at hraw
    simpa only [Real.norm_eq_abs, abs_of_pos (hεPositive j)] using hraw
  have hratioBound (j : ℕ) :
      |a (j + 1) / a j - 1 + (13 / 2) * ε j ^ 4| ≤ CG * ε j ^ 5 := by
    have hdist : |ε j| < δG := by
      rw [abs_of_pos (hεPositive j)]
      exact ((hεBound j).trans hsmall.2.2.2.2.1).trans_lt (half_lt_self hδG)
    have hraw := hratioLocal (ε j) hdist
    rw [← hnextAmplitude j] at hraw
    simpa only [Real.norm_eq_abs, abs_of_pos (hεPositive j)] using hraw
  have hsmallAmplitude (j : ℕ) : (13 / 3) * ε j ≤ 1 / 2 := by
    have hbound := (hεBound j).trans hsmall.2.2.2.2.2.1
    linarith
  have hdecrement (j : ℕ) : ε j ^ 4 ≤ ε j - ε (j + 1) := by
    have hcapj := (hεBound j).trans hsmall.2.2.2.2.2.2
    have hmul : ε j * (2 * (Cε + 1)) ≤ 1 := (le_div_iff₀ hden).mp hcapj
    have hlocalSmall : Cε * ε j ≤ 1 / 2 := by nlinarith [hεPositive j]
    have hresidual : Cε * ε j ^ 5 ≤ (1 / 2) * ε j ^ 4 := by
      calc
        Cε * ε j ^ 5 = (Cε * ε j) * ε j ^ 4 := by ring
        _ ≤ (1 / 2) * ε j ^ 4 :=
          mul_le_mul_of_nonneg_right hlocalSmall (pow_nonneg (hεPositive j).le 4)
    have hbound := (abs_le.mp (hscaleBound j)).2
    linarith
  refine ⟨Glim, hGlim, hlimit, ?_⟩
  intro j
  exact amplitudeQuadraticTail a ε Glim M CG Cε ha haM hεPositive hsmallAmplitude hdecrement
    hCG.le hCε.le hratioBound hscaleBound hlimit hεZero hGlim.le hGlimRange.2 j

/-- the exact source spectral representation
forces the boundary gradient norm to have the SAME positive limit as its amplitude. -/

theorem boundaryGradientNormLimit (orbit : DFP.TwoPhaseOrbit) (G : ℝ) (hG : 0 < G)
    (hframe : ∀ j, (orbit.state j).frame ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ)
    (hscale : Tendsto (fun j ↦ (orbit.state j).ε) atTop (𝓝 0))
    (hshape : Tendsto (fun j ↦ (orbit.state j).p) atTop (𝓝 2))
    (hamplitude : Tendsto (fun j ↦ (orbit.state j).amplitude) atTop (𝓝 G)) :
    Tendsto (fun j ↦ ‖(orbit.state j).gradient‖) atTop (𝓝 G) := by
  have hhighZero : Tendsto
      (fun j ↦ |(orbit.state j).amplitude| * |(orbit.state j).p * (orbit.state j).ε ^ 2|)
      atTop (𝓝 0) := by
    have hraw := (hamplitude.mul (hshape.mul (hscale.pow 2))).abs
    simpa only [zero_pow (Nat.succ_ne_zero 1), mul_zero, abs_zero, abs_mul] using hraw
  have hbound (j : ℕ) :
      |‖(orbit.state j).gradient‖ - (|(orbit.state j).amplitude|)| ≤
        |(orbit.state j).amplitude| * |(orbit.state j).p * (orbit.state j).ε ^ 2| := by
    have hnorm : ‖(orbit.state j).amplitude • (orbit.state j).lowVector‖ =
        |(orbit.state j).amplitude| := by
      rw [norm_smul, Real.norm_eq_abs, lowVector_norm _ (hframe j), mul_one]
    calc
      |‖(orbit.state j).gradient‖ - (|(orbit.state j).amplitude|)| =
          |‖(orbit.state j).gradient‖ - ‖(orbit.state j).amplitude • (orbit.state j).lowVector‖| :=
        congrArg (fun z : ℝ ↦ |‖(orbit.state j).gradient‖ - z|) hnorm.symm
      _ ≤ ‖(orbit.state j).gradient - (orbit.state j).amplitude • (orbit.state j).lowVector‖ :=
        abs_norm_sub_norm_le _ _
      _ = _ := gradientLowVector_error _ (hframe j)
  have herrorZero : Tendsto
      (fun j ↦ ‖(orbit.state j).gradient‖ - |(orbit.state j).amplitude|) atTop (𝓝 0) := by
    apply squeeze_zero_norm
    · intro j
      simpa only [Real.norm_eq_abs] using hbound j
    · exact hhighZero
  have hsum := herrorZero.add hamplitude.abs
  simpa only [sub_add_cancel, zero_add, abs_of_pos hG] using hsum

/-- actual prescribed gradient norms along
BOTH phases converge to the same positive source amplitude limit. -/

theorem slowCurveFullGradientLimit (curve : DFP.TwoLeg.SlowCurve) :
    ∃ εbar ∈ Set.Ioo (0 : ℝ) (1 / 4), ∀ ε₀ ∈ Set.Ioc 0 εbar,
      let orbit := DFP.TwoPhaseOrbit.ofSlowCurve curve.shape curve.high ε₀
      ∀ G > 0, Tendsto (fun j ↦ (orbit.state j).amplitude) atTop (𝓝 G) →
        Tendsto (fun k ↦ ‖orbit.endpointGradient k‖) atTop (𝓝 G) := by
  obtain ⟨ηGradient, hηGradient, hgradient⟩ :=
    DFP.TwoPhaseOrbit.slowCurveEndpointGradientNormTendsto curve.shape curve.high
      curve.isInvariant curve.shapeRemainder curve.highRemainder
  obtain ⟨ηGraph, hηGraph, hgraph⟩ := slowCurveStateOnGraph curve
  obtain ⟨ηScale, hηScale, hscale⟩ := slowCurveScaleAsymptotic curve
  have heighth : (1 / 8 : ℝ) ∈ Set.Ioo 0 (1 / 4) := by norm_num
  obtain ⟨ηValid, hηValid, hvalid⟩ := DFP.TwoPhaseOrbit.ofSlowCurve_phaseValidity
    curve.shape curve.high curve.isInvariant curve.shapeRemainder curve.highRemainder
    (1 / 8) heighth
  let εbar := min ηGradient (min ηGraph (min ηScale ηValid))
  have hεbarPos : 0 < εbar :=
    lt_min hηGradient (lt_min hηGraph.1 (lt_min hηScale hηValid.1))
  have hεbarLt : εbar < 1 / 4 :=
    ((min_le_right _ _).trans (min_le_left _ _)).trans_lt hηGraph.2
  refine ⟨εbar, ⟨hεbarPos, hεbarLt⟩, ?_⟩
  intro ε₀ hε₀
  dsimp only
  let orbit := DFP.TwoPhaseOrbit.ofSlowCurve curve.shape curve.high ε₀
  have hsmall : ε₀ ≤ ηGradient ∧ ε₀ ≤ ηGraph ∧ ε₀ ≤ ηScale ∧ ε₀ ≤ ηValid := by
    simpa only [εbar, le_min_iff] using hε₀.2
  have hεGradient : ε₀ ∈ Set.Ioc 0 ηGradient := ⟨hε₀.1, hsmall.1⟩
  have hεGraph : ε₀ ∈ Set.Ioc 0 ηGraph := ⟨hε₀.1, hsmall.2.1⟩
  have hεScale : ε₀ ∈ Set.Ioc 0 ηScale := ⟨hε₀.1, hsmall.2.2.1⟩
  have hεValid : ε₀ ∈ Set.Ioc 0 ηValid := ⟨hε₀.1, hsmall.2.2.2⟩
  intro G hG hamplitude
  have hscaleZero : Tendsto (fun j ↦ (orbit.state j).ε) atTop (𝓝 0) :=
    (hscale ε₀ hεScale).symm.tendsto_nhds inverseCubicScale_tendsto_zero
  have hshapeZero : Tendsto curve.shape (𝓝 0) (𝓝 2) := by
    have hproject : Continuous (fun x : ℝ × ℝ × ℝ ↦ x.2.1) := by fun_prop
    have hlimit := (hproject.tendsto ((0, 2, 1) : ℝ × ℝ × ℝ)).comp
      curve.toSlowGraph.path_tendsto
    simpa only [Function.comp_def, DFP.TwoLeg.SlowGraph.path_apply] using hlimit
  have hshape : Tendsto (fun j ↦ (orbit.state j).p) atTop (𝓝 2) := by
    apply (hshapeZero.comp hscaleZero).congr'
    filter_upwards [] with j
    exact (congrArg Prod.fst (hgraph ε₀ hεGraph j).1).symm
  have hboundary := boundaryGradientNormLimit orbit G hG
    (fun j ↦ (hvalid ε₀ hεValid j).frame_specialOrthogonal) hscaleZero hshape hamplitude
  obtain ⟨G', _, hfull⟩ := hgradient ε₀ hεGradient
  have hevenMono : StrictMono (fun j : ℕ ↦ 2 * j) := by
    intro i j hij
    exact Nat.mul_lt_mul_of_pos_left hij Nat.two_pos
  have hfullEven : Tendsto (fun j ↦ ‖(orbit.state j).gradient‖) atTop (𝓝 G') := by
    simpa only [Function.comp_def, DFP.TwoPhaseOrbit.endpointGradient_even, orbit] using
      hfull.comp hevenMono.tendsto_atTop
  have hlimitEq : G' = G := tendsto_nhds_unique hfullEven hboundary
  rwa [hlimitEq] at hfull

/-- a source SlowCurve with C⁷ regularity,
the prescribed base, and zero tangent exists by the ACTUAL source graph transform. -/

theorem existsSourceSlowCurve :
    ∃ curve : DFP.TwoLeg.SlowCurve,
      ContDiffAt ℝ 7 (fun ε ↦ (curve.shape ε, curve.high ε)) 0 ∧
      (curve.shape 0, curve.high 0) = (2, 1) ∧
      HasFDerivAt (fun ε ↦ (curve.shape ε, curve.high ε))
        (0 : ℝ →L[ℝ] (ℝ × ℝ)) 0 := by
  obtain ⟨p, h, hsmooth, hbase, htangent, hinvariant⟩ := existsInvariantCenterGraph
  obtain ⟨curve, hshape, hhigh⟩ :=
    invariantGraphSlowCurve p h hsmooth hbase htangent hinvariant
  refine ⟨curve, ?_, ?_, ?_⟩
  · simpa only [hshape, hhigh] using hsmooth
  · simpa only [hshape, hhigh] using hbase
  · simpa only [hshape, hhigh] using htangent

/-- the ACTUAL Section 6 recurrence has
positive limiting gradient norm, the FULL `13/3` quadratic amplitude expansion,
uniform cubic center tails, unbounded source frame rotation, and the EXACT
limiting circle for both endpoint phases. The same C⁷ source graph is fixed
before the common threshold and every later initial scale. -/

theorem slowCurveRadialCoefficientBounds (curve : DFP.TwoLeg.SlowCurve) :
    ∃ εbar ∈ Set.Ioo (0 : ℝ) (1 / 4), ∃ cR > 0, ∃ CR > 0, ∃ Ca > 0,
      ∀ ε₀ ∈ Set.Ioc 0 εbar,
        let orbit := DFP.TwoPhaseOrbit.ofSlowCurve curve.shape curve.high ε₀
        ∃ Glim > 0, ∃ Clim : EuclideanSpace ℝ (Fin 2),
          Tendsto (fun j ↦ (orbit.state j).amplitude) atTop (𝓝 Glim) ∧
          Tendsto (fun j ↦ (orbit.state j).center) atTop (𝓝 Clim) ∧
          Tendsto (fun k ↦ (orbit.state (k / 2)).ε) atTop (𝓝 0) ∧
          {z : EuclideanSpace ℝ (Fin 2) | MapClusterPt z atTop orbit.endpoint} =
            DFP.TwoPhaseOrbit.limitCircle Clim Glim ∧
          ∀ k : ℕ, 0 < (orbit.state (k / 2)).ε ∧
            cR * (orbit.state (k / 2)).ε ≤ ‖orbit.endpoint k - Clim‖ - Glim ∧
            ‖orbit.endpoint k - Clim‖ - Glim ≤ CR * (orbit.state (k / 2)).ε ∧
            ‖orbit.endpointCorrection Clim k‖ ≤ Ca * (orbit.state (k / 2)).ε ^ 3 := by
  obtain ⟨ηCircle, hηCircle, hcircle⟩ := slowCurveCircleGeometry curve
  obtain ⟨ηQuadratic, hηQuadratic, K, hK, hquadratic⟩ := slowCurveAmplitudeQuadraticTail curve
  obtain ⟨ηGraph, hηGraph, hgraph⟩ := slowCurveStateOnGraph curve
  obtain ⟨ηScale, hηScale, hscale⟩ := slowCurveScaleAsymptotic curve
  obtain ⟨ηAmplitude, hηAmplitude, Gmin, hGmin, M, hGminM, hamplitude⟩ :=
    DFP.TwoPhaseOrbit.slowCurveAmplitudeUniformBounds curve.shape curve.high
      curve.isInvariant curve.shapeRemainder curve.highRemainder
  obtain ⟨ηRadius, hηRadius, ω, hω, hradius⟩ :=
    DFP.TwoPhaseOrbit.slowCurvePhaseRadiusErrorUniform curve.shape curve.high
      curve.isInvariant curve.shapeRemainder curve.highRemainder
  obtain ⟨ηCorrection, hηCorrection, Ca, hCa, hcorrection⟩ :=
    DFP.TwoPhaseOrbit.slowCurveEndpointCorrectionUniformBound curve.shape curve.high
      curve.isInvariant curve.shapeRemainder curve.highRemainder
  let ηBase := ηRadius / 2
  have hηBase : ηBase ∈ Set.Ioc 0 ηRadius :=
    ⟨half_pos hηRadius.1, half_le_self hηRadius.1.le⟩
  have hωBase : 0 ≤ ω ηBase := hω.1 ηBase hηBase
  let E := K + ω ηBase
  let cR := (13 / 6) * Gmin
  let CR := (13 / 3) * M + E
  have hE : 0 < E := add_pos_of_pos_of_nonneg hK hωBase
  have hcR : 0 < cR := by
    dsimp only [cR]
    positivity
  have hM : 0 < M := hGmin.trans_le hGminM
  have hCR : 0 < CR := by
    dsimp only [CR]
    positivity
  let εbar := min ηCircle (min ηQuadratic (min ηGraph (min ηScale
    (min ηAmplitude (min ηBase (min ηCorrection (min 1 (cR / (E + 1)))))))))
  have hden : 0 < E + 1 := by positivity
  have hεbarPos : 0 < εbar :=
    lt_min hηCircle.1 (lt_min hηQuadratic.1 (lt_min hηGraph.1 (lt_min hηScale
      (lt_min hηAmplitude.1 (lt_min hηBase.1 (lt_min hηCorrection.1
        (lt_min zero_lt_one (div_pos hcR hden))))))))
  have hεbarLt : εbar < 1 / 4 := (min_le_left _ _).trans_lt hηCircle.2
  refine ⟨εbar, ⟨hεbarPos, hεbarLt⟩, cR, hcR, CR, hCR, Ca, hCa, ?_⟩
  intro ε₀ hε₀
  dsimp only
  let orbit := DFP.TwoPhaseOrbit.ofSlowCurve curve.shape curve.high ε₀
  have hsmall : ε₀ ≤ ηCircle ∧ ε₀ ≤ ηQuadratic ∧ ε₀ ≤ ηGraph ∧ ε₀ ≤ ηScale ∧
      ε₀ ≤ ηAmplitude ∧ ε₀ ≤ ηBase ∧ ε₀ ≤ ηCorrection ∧ ε₀ ≤ 1 ∧ ε₀ ≤ cR / (E + 1) := by
    simpa only [εbar, le_min_iff] using hε₀.2
  have hεCircle : ε₀ ∈ Set.Ioc 0 ηCircle := ⟨hε₀.1, hsmall.1⟩
  have hεQuadratic : ε₀ ∈ Set.Ioc 0 ηQuadratic := ⟨hε₀.1, hsmall.2.1⟩
  have hεGraph : ε₀ ∈ Set.Ioc 0 ηGraph := ⟨hε₀.1, hsmall.2.2.1⟩
  have hεScale : ε₀ ∈ Set.Ioc 0 ηScale := ⟨hε₀.1, hsmall.2.2.2.1⟩
  have hεAmplitude : ε₀ ∈ Set.Ioc 0 ηAmplitude := ⟨hε₀.1, hsmall.2.2.2.2.1⟩
  have hεBase : ε₀ ∈ Set.Ioc 0 ηBase := ⟨hε₀.1, hsmall.2.2.2.2.2.1⟩
  have hεCorrection : ε₀ ∈ Set.Ioc 0 ηCorrection := ⟨hε₀.1, hsmall.2.2.2.2.2.2.1⟩
  obtain ⟨Glim, hGlim, Clim, hAmp, hCenter, _, hCluster⟩ := hcircle ε₀ hεCircle
  obtain ⟨G', hGRange, hGLimit, _⟩ := hamplitude ε₀ hεAmplitude
  have hGident : G' = Glim := tendsto_nhds_unique hGLimit hAmp
  rw [hGident] at hGRange
  obtain ⟨G'', _, hG''Limit, hQuadratic⟩ := hquadratic ε₀ hεQuadratic
  have hG''ident : G'' = Glim := tendsto_nhds_unique hG''Limit hAmp
  rw [hG''ident] at hQuadratic
  have hscaleZero : Tendsto (fun j ↦ (orbit.state j).ε) atTop (𝓝 0) :=
    (hscale ε₀ hεScale).symm.tendsto_nhds inverseCubicScale_tendsto_zero
  have hflatScale : Tendsto (fun k ↦ (orbit.state (k / 2)).ε) atTop (𝓝 0) :=
    hscaleZero.comp (Nat.tendsto_div_const_atTop (ne_of_gt Nat.two_pos))
  have hscalePositive (j : ℕ) : 0 < (orbit.state j).ε := (hgraph ε₀ hεGraph j).2.1
  have hscaleBound (j : ℕ) : (orbit.state j).ε ≤ ε₀ := (hgraph ε₀ hεGraph j).2.2
  have hradial (j : ℕ) (σ : Fin 2) :
      cR * (orbit.state j).ε ≤ ‖orbit.endpoint (2 * j + σ.val) - Clim‖ - Glim ∧
      ‖orbit.endpoint (2 * j + σ.val) - Clim‖ - Glim ≤ CR * (orbit.state j).ε := by
    have hRadius : |‖orbit.endpoint (2 * j + σ.val) - Clim‖ - (orbit.state j).amplitude| ≤
        ω ηBase * (orbit.state j).ε ^ 2 :=
      hradius ηBase hηBase ε₀ hεBase Clim hCenter j σ
    have hAmpError : |(orbit.state j).amplitude - Glim -
        (13 / 3) * Glim * (orbit.state j).ε| ≤ K * (orbit.state j).ε ^ 2 := hQuadratic j
    have hError : |‖orbit.endpoint (2 * j + σ.val) - Clim‖ - Glim -
        (13 / 3) * Glim * (orbit.state j).ε| ≤ E * (orbit.state j).ε ^ 2 := by
      calc
        _ = |(‖orbit.endpoint (2 * j + σ.val) - Clim‖ - (orbit.state j).amplitude) +
            ((orbit.state j).amplitude - Glim - (13 / 3) * Glim * (orbit.state j).ε)| := by
          congr 1
          ring
        _ ≤ |‖orbit.endpoint (2 * j + σ.val) - Clim‖ - (orbit.state j).amplitude| +
            |(orbit.state j).amplitude - Glim - (13 / 3) * Glim * (orbit.state j).ε| :=
          abs_add_le _ _
        _ ≤ ω ηBase * (orbit.state j).ε ^ 2 + K * (orbit.state j).ε ^ 2 :=
          add_le_add hRadius hAmpError
        _ = _ := by
          dsimp only [E]
          ring
    have hOne : (orbit.state j).ε ≤ 1 := (hscaleBound j).trans hsmall.2.2.2.2.2.2.2.1
    have hCap : (orbit.state j).ε ≤ cR / (E + 1) :=
      (hscaleBound j).trans hsmall.2.2.2.2.2.2.2.2
    have hCapMul : (orbit.state j).ε * (E + 1) ≤ cR := (le_div_iff₀ hden).mp hCap
    have hSmall : E * (orbit.state j).ε ≤ cR := by nlinarith [hscalePositive j]
    have hErrorLower : E * (orbit.state j).ε ^ 2 ≤ cR * (orbit.state j).ε := by
      calc
        _ = (E * (orbit.state j).ε) * (orbit.state j).ε := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hSmall (hscalePositive j).le
    have hErrorUpper : E * (orbit.state j).ε ^ 2 ≤ E * (orbit.state j).ε := by
      have hsquare : (orbit.state j).ε ^ 2 ≤ (orbit.state j).ε := by nlinarith [hscalePositive j]
      exact mul_le_mul_of_nonneg_left hsquare hE.le
    have hcoefficient : (0 : ℝ) ≤ 13 / 3 := by norm_num
    have hLeadingLower : (13 / 3) * Gmin * (orbit.state j).ε ≤
        (13 / 3) * Glim * (orbit.state j).ε :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hGRange.1 hcoefficient) (hscalePositive j).le
    have hLeadingUpper : (13 / 3) * Glim * (orbit.state j).ε ≤
        (13 / 3) * M * (orbit.state j).ε :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hGRange.2 hcoefficient) (hscalePositive j).le
    have hAbs := abs_le.mp hError
    constructor
    · dsimp only [cR] at hErrorLower ⊢
      linarith
    · dsimp only [CR]
      linarith
  refine ⟨Glim, hGlim, Clim, hAmp, hCenter, hflatScale, hCluster, ?_⟩
  intro k
  have hRadial : cR * (orbit.state (k / 2)).ε ≤ ‖orbit.endpoint k - Clim‖ - Glim ∧
      ‖orbit.endpoint k - Clim‖ - Glim ≤ CR * (orbit.state (k / 2)).ε := by
    rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
    · simpa using hradial j 0
    · have hdiv : (2 * j + 1) / 2 = j := by omega
      simpa [hdiv] using hradial j 1
  exact ⟨hscalePositive (k / 2), hRadial.1, hRadial.2,
    hcorrection ε₀ hεCorrection Clim hCenter k⟩

/-- removing a nonzero amplitude from a
normalized step remainder recovers the source physical step equivalence. -/

theorem stepEquivalentOfNormalizedRemainder (s a ε : ℕ → ℝ) (c : ℝ)
    (hc : c ≠ 0) (ha : ∀ j, a j ≠ 0)
    (hremainder : (fun j ↦ s j / a j - c * ε j ^ 2) =o[atTop]
      (fun j ↦ ε j ^ 2)) :
    s ~[atTop] (fun j ↦ c * a j * ε j ^ 2) := by
  have hproduct := (Asymptotics.isBigO_refl a atTop).mul_isLittleO hremainder
  have hscaled := Asymptotics.IsLittleO.const_mul_right hc hproduct
  have hdifference : (fun j ↦ s j - c * a j * ε j ^ 2) =o[atTop]
      (fun j ↦ c * a j * ε j ^ 2) := by
    apply hscaled.congr'
    · filter_upwards [] with j
      field_simp [ha j]
    · filter_upwards [] with j
      ring
  exact hdifference

/-- both physical source phase steps have
exact leading norms `2Gⱼεⱼ²` and `Gⱼεⱼ²`, uniformly on one initialization neighborhood. -/

theorem slowCurveStepAsymptotics (curve : DFP.TwoLeg.SlowCurve) :
    ∃ εbar ∈ Set.Ioo (0 : ℝ) (1 / 4), ∀ ε₀ ∈ Set.Ioc 0 εbar,
      let orbit := DFP.TwoPhaseOrbit.ofSlowCurve curve.shape curve.high ε₀
      (fun j ↦ ‖(orbit.state j).firstDisplacement‖) ~[atTop]
        (fun j ↦ 2 * (orbit.state j).amplitude * (orbit.state j).ε ^ 2) ∧
      (fun j ↦ ‖(orbit.state j).secondDisplacement‖) ~[atTop]
        (fun j ↦ (orbit.state j).amplitude * (orbit.state j).ε ^ 2) := by
  obtain ⟨ηFirst, hηFirst, hfirst⟩ := DFP.TwoPhaseOrbit.slowCurveFirstStepNormRemainder
    curve.shape curve.high curve.isInvariant curve.shapeRemainder curve.highRemainder
  obtain ⟨ηSecond, hηSecond, hsecond⟩ := DFP.TwoPhaseOrbit.slowCurveSecondStepNormRemainder
    curve.shape curve.high curve.isInvariant curve.shapeRemainder curve.highRemainder
  have heighth : (1 / 8 : ℝ) ∈ Set.Ioo 0 (1 / 4) := by norm_num
  obtain ⟨ηValid, hηValid, hvalid⟩ := DFP.TwoPhaseOrbit.ofSlowCurve_phaseValidity
    curve.shape curve.high curve.isInvariant curve.shapeRemainder curve.highRemainder
    (1 / 8) heighth
  let εbar := min ηValid (min ηFirst ηSecond)
  have hεbarPos : 0 < εbar := lt_min hηValid.1 (lt_min hηFirst hηSecond)
  have hεbarLt : εbar < 1 / 4 := ((min_le_left _ _).trans hηValid.2).trans_lt heighth.2
  refine ⟨εbar, ⟨hεbarPos, hεbarLt⟩, ?_⟩
  intro ε₀ hε₀
  dsimp only
  let orbit := DFP.TwoPhaseOrbit.ofSlowCurve curve.shape curve.high ε₀
  have hεValid : ε₀ ∈ Set.Ioc 0 ηValid := ⟨hε₀.1, hε₀.2.trans (min_le_left _ _)⟩
  have hεFirst : ε₀ ∈ Set.Ioc 0 ηFirst :=
    ⟨hε₀.1, hε₀.2.trans ((min_le_right _ _).trans (min_le_left _ _))⟩
  have hεSecond : ε₀ ∈ Set.Ioc 0 ηSecond :=
    ⟨hε₀.1, hε₀.2.trans ((min_le_right _ _).trans (min_le_right _ _))⟩
  have ha (j : ℕ) : (orbit.state j).amplitude ≠ 0 :=
    ne_of_gt (hvalid ε₀ hεValid j).amplitude_pos
  have htwo : (2 : ℝ) ≠ 0 := by norm_num
  constructor
  · exact stepEquivalentOfNormalizedRemainder _ _ _ 2 htwo ha (hfirst ε₀ hεFirst)
  · have hremainder :
        (fun j ↦ ‖(orbit.state j).secondDisplacement‖ / (orbit.state j).amplitude -
          1 * (orbit.state j).ε ^ 2) =o[atTop] (fun j ↦ (orbit.state j).ε ^ 2) := by
      simpa only [one_mul] using hsecond ε₀ hεSecond
    simpa only [one_mul] using
      stepEquivalentOfNormalizedRemainder _ _ _ 1 one_ne_zero ha hremainder

/-- actual flattened endpoint differences
are precisely the two physical displacements of the original recurrence. -/

theorem endpointDisplacements (orbit : DFP.TwoPhaseOrbit) (j : ℕ) :
    orbit.endpoint (2 * j + 1) - orbit.endpoint (2 * j) = (orbit.state j).firstDisplacement ∧
      orbit.endpoint (2 * j + 2) - orbit.endpoint (2 * j + 1) =
        (orbit.state j).secondDisplacement := by
  constructor
  · rw [DFP.TwoPhaseOrbit.endpoint_odd, DFP.TwoPhaseOrbit.endpoint_even,
      DFP.TwoPhaseOrbit.State.middlePoint_def]
    abel
  · have hindex : 2 * j + 2 = 2 * (j + 1) := by omega
    rw [hindex, DFP.TwoPhaseOrbit.endpoint_even, DFP.TwoPhaseOrbit.endpoint_odd,
      orbit.state_succ, DFP.TwoPhaseOrbit.State.next_point]
    abel

/-- a cluster point of centers cannot lie
inside ANY one of their pairwise disjoint positive-radius open balls. Early
balls are included; tangency at their boundary is allowed. -/

theorem clusterPoint_outside_disjointBalls {X : Type*} [PseudoMetricSpace X]
    (c : ℕ → X) (ρ : ℕ → ℝ) (hρ : ∀ i, 0 < ρ i)
    (hdisjoint : Pairwise (fun i j ↦ Disjoint (Metric.ball (c i) (ρ i))
      (Metric.ball (c j) (ρ j)))) (z : X) (hz : MapClusterPt z atTop c) (i : ℕ) :
    ρ i ≤ dist z (c i) := by
  by_contra hnot
  have hzball : z ∈ Metric.ball (c i) (ρ i) := lt_of_not_ge hnot
  obtain ⟨j, hj, hlimit⟩ := hz.tendsto_subseq
  have hmem : ∀ᶠ n in atTop, c (j n) ∈ Metric.ball (c i) (ρ i) :=
    hlimit.eventually (Metric.isOpen_ball.mem_nhds hzball)
  have hafter : ∀ᶠ n in atTop, i < j n := hj.tendsto_atTop.eventually (eventually_gt_atTop i)
  obtain ⟨n, hmemn, haftern⟩ := (hmem.and hafter).exists
  have hne : i ≠ j n := ne_of_lt haftern
  have hself : c (j n) ∈ Metric.ball (c (j n)) (ρ (j n)) := Metric.mem_ball_self (hρ _)
  exact Set.disjoint_left.mp (hdisjoint hne) hmemn hself

/-- the actual FULL-circle cluster property
and source disjointness exclude every early open interpolation ball from the
entire limiting circle, without any extra global support margin. -/

theorem limitingCircle_outside_disjointBalls (orbit : DFP.TwoPhaseOrbit)
    (C : EuclideanSpace ℝ (Fin 2)) (G : ℝ) (ρ : ℕ → ℝ)
    (hρ : ∀ i, 0 < ρ i)
    (hdisjoint : Pairwise (fun i j ↦ Disjoint (Metric.ball (orbit.endpoint i) (ρ i))
      (Metric.ball (orbit.endpoint j) (ρ j))))
    (hcluster : {z : EuclideanSpace ℝ (Fin 2) | MapClusterPt z atTop orbit.endpoint} =
      DFP.TwoPhaseOrbit.limitCircle C G) :
    ∀ i : ℕ, Disjoint (Metric.ball (orbit.endpoint i) (ρ i))
      (DFP.TwoPhaseOrbit.limitCircle C G) := by
  intro i
  apply Set.disjoint_left.mpr
  intro z hzball hzcircle
  have hz : MapClusterPt z atTop orbit.endpoint := by
    rw [← hcluster] at hzcircle
    exact hzcircle
  have hbound := clusterPoint_outside_disjointBalls orbit.endpoint ρ hρ hdisjoint z hz i
  exact not_lt_of_ge hbound hzball

end ReasLib.Optimization.DFP.CenterManifold
