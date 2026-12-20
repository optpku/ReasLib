/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.ProspectiveNeckSurvivalVariableThreshold

/-!
# Prospective necks at a fixed threshold

A fixed positive threshold divided by the neck scale tends to zero.
The varying-threshold results apply with the constant threshold sequence.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Function Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Neck DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology NNReal ENNReal

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u


attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

private local instance {Q : OrientedThreeStage.{u}} {a s : ℝ} (G : Q.IncomingSlab a s) :
    SigmaCompactSpace G.terminalRegularOpen :=
  isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen ThreeModel G.terminalRegularOpen.isOpen)

private local instance : Fact (Module.finrank ℝ ThreeSpace = 2 + 1) := ⟨by simp [ThreeSpace]⟩

theorem exists_selected_neck_traces_at_arbitrary_depth
    (D r eps a₀ : ℝ) (Ctime : ℝ≥0) (ha₀ : 0 < a₀)
    (heps : 0 < eps) (hepssmall : eps ≤ 1 / 1000)
    (hr : StandardCap.transitionEnd + eps⁻¹ + 1 < r)
    (hfit : 64 * (r + eps⁻¹) < D) :
    ∃ ε₀ δ₀ : ℝ, 0 < ε₀ ∧ 0 < δ₀ ∧
    ∀ (H : ℕ → ObservedHistory.{u}) (last : ∀ i, Fin ((H i).eventCount + 1))
    (s : ℕ → ℝ) (G : ∀ i, ((H i).stage (last i)).IncomingSlab ((H i).time (last i)) (s i))
    (L : ∀ i, (G i).TerminalLimitMetric),
    (∀ i, (G i).flow.base.metric ((H i).time (last i)) = (H i).initialMetric (last i)) →
    ∀ (eta : ℕ → ℝ) (m : ℕ → ℕ)
      (O : ∀ i, NormalizedNeck (L i).metric (eta i) (m i)),
    Tendsto eta atTop (𝓝 0) → Tendsto m atTop atTop →
    Tendsto (fun i => (O i).scale) atTop atTop →
    ∀ {a : ℝ}, 0 < a → (∀ i, a ≤ s i) →
      ∀ (parameters : ℕ → CutoffParameters)
      (records : ∀ i, ∀ j : Fin (H i).eventCount, GeometricCutoffRecord (H i) j (parameters i)),
    (∀ i y, InFixedHamiltonIveyRegion ((H i).initialMetric 0) a₀ y) →
    (∀ i y, -3 / a₀ ≤ metricScalarAt ((H i).initialMetric 0) y) →
    (∀ᶠ i in atTop, ∀ j : Fin (H i).eventCount, j.succ ≤ last i → ∀ b, (records i j).delta b ≤ δ₀) →
    (∀ᶠ i in atTop, (parameters i).modelAccuracy ≤ ε₀) →
    (∀ i, D + 1 ≤ (parameters i).modelRadius) →
    (∀ i, ⌈eps⁻¹⌉₊ + 2 ≤ (parameters i).modelOrder) →
    ∀ (q₀ : ℝ), 0 < q₀ →
    (∀ i (j : Fin (H i).eventCount), j.succ ≤ last i →
      ∀ y : ((H i).stage j.castSucc).Carrier,
      ∀ t ∈ Ioo ((H i).time j.castSucc) ((H i).time j.succ),
        q₀ < ((H i).event j).incoming.flow.scalar t y →
        |derivWithin (fun v => ((H i).event j).incoming.flow.scalar v y) (Iic t) t| ≤
          Ctime * ((H i).event j).incoming.flow.scalar t y ^ 2) →
    (∀ i y, ∀ t ∈ Ioo ((H i).time (last i)) (s i), q₀ < (G i).flow.scalar t y →
      |derivWithin (fun v => (G i).flow.scalar v y) (Iic t) t| ≤ Ctime * (G i).flow.scalar t y ^ 2) →
    ∀ {phi : ℝ → ℝ}, Perelman.AdmissiblePinchingFunction phi →
    (∀ i (j : Fin (H i).eventCount), j.succ ≤ last i →
      Perelman.PhiAlmostNonnegative ((H i).event j).incoming.flow
        (Ico ((H i).time j.castSucc) ((H i).time j.succ)) phi) →
    (∀ i, Perelman.PhiAlmostNonnegative (G i).flow
      (Ico ((H i).time (last i)) (s i)) phi) →
    (∀ i (j : Fin (H i).eventCount), j.succ ≤ last i →
      ∀ (b : ((H i).event j).RetainedBoundaryIndex) (z : ThreeBall),
        ((records i j).static b).neck.scale / 2 ≤ metricScalarAt ((records i j).static b).witness.metric
          (((records i j).static b).witness.cap z)) →
    ∀ (center : ∀ i (j : Fin (H i).eventCount), j.succ ≤ last i →
        ((H i).event j).RetainedBoundaryIndex → ((H i).event j).incoming.terminalRegularOpen)
      (precision : ∀ i (j : Fin (H i).eventCount), j.succ ≤ last i →
        ((H i).event j).RetainedBoundaryIndex → ℝ)
      (order : ∀ i (j : Fin (H i).eventCount), j.succ ≤ last i →
        ((H i).event j).RetainedBoundaryIndex → ℕ)
      (d : ∀ i (j : Fin (H i).eventCount) (hj : j.succ ≤ last i)
        (b : ((H i).event j).RetainedBoundaryIndex),
        normalizedDatum ((H i).event j).terminal.metric (center i j hj b) (precision i j hj b) (order i j hj b))
      (w : ∀ i (j : Fin (H i).eventCount) (hj : j.succ ≤ last i)
        (b : ((H i).event j).RetainedBoundaryIndex),
        StandardCap.CanonicalStaticInsertionWitness (d i j hj b)
          (parameters i).fixed.collarLength (parameters i).fixed.collar_pos (parameters i).modelRadius
          (parameters i).modelOrder (parameters i).modelAccuracy)
      (Jbig : ∀ i (j : Fin (H i).eventCount), j.succ ≤ last i →
        ((H i).event j).RetainedBoundaryIndex → standardCapWindow (parameters i).modelRadius → ((H i).stage j.succ).Carrier),
    (∀ i j hj b, IsSmoothEmbedding ThreeModel ThreeModel ∞ (Jbig i j hj b)) →
    (∀ i j hj b y (v z : TangentSpace ThreeModel y), (w i j hj b).windowMetric.inner y v z =
      ((records i j).static b).neck.scale * ((H i).initialMetric j.succ).inner (Jbig i j hj b y)
        (mfderiv ThreeModel ThreeModel (Jbig i j hj b) y v) (mfderiv ThreeModel ThreeModel (Jbig i j hj b) y z)) →
    (∀ i j hj b z, ∃ u : standardCapWindow (parameters i).modelRadius,
      ‖u.val‖ ≤ StandardCap.transitionEnd ∧
      Jbig i j hj b u = ((records i j).static b).inclusion (((records i j).static b).witness.cap z)) →
    ∀ target : ℝ, ∃ f : ℕ → ℕ, StrictMono f ∧
      ∀ n : ℕ, ∀ᶠ i in atTop,
        ∃ (first : Fin ((H (f i)).eventCount + 1)) (hle : first ≤ last (f i)),
          (H (f i)).time first ≤ s (f i) - target / (O (f i)).scale ∧
          ∀ x ∈ (O (f i)).chart '' {z | -(n : ℝ) ≤ z.val.2 ∧ z.val.2 ≤ (n : ℝ)},
            Nonempty (BackwardPointTrace (H (f i)) first (last (f i)) hle x.val) := by
  obtain ⟨ε₀, δ₀, hε₀, hδ₀, h⟩ :=
    exists_selected_neck_traces_at_arbitrary_depth_of_threshold_ratio
      D r eps a₀ Ctime ha₀ heps hepssmall hr hfit
  refine ⟨ε₀, δ₀, hε₀, hδ₀, ?_⟩
  intro H last s G L hinit eta m O heta hm hscale a ha hsa
    parameters records hfixed hlower hdelta haccuracy hmargin horder q₀ hq₀
  exact h H last s G L hinit eta m O heta hm hscale ha hsa
    parameters records hfixed hlower hdelta haccuracy hmargin horder
    (fun _ => q₀) (fun _ => hq₀) (tendsto_const_nhds.div_atTop hscale)

theorem exists_prospective_neck_convergence_of_improving_necks
    (D r eps a₀ : ℝ) (Ctime : ℝ≥0) (ha₀ : 0 < a₀)
    (heps : 0 < eps) (hepssmall : eps ≤ 1 / 1000)
    (hr : StandardCap.transitionEnd + eps⁻¹ + 1 < r)
    (hfit : 64 * (r + eps⁻¹) < D) :
    ∃ ε₀ δ₀ : ℝ, 0 < ε₀ ∧ 0 < δ₀ ∧
    ∀ (H : ℕ → ObservedHistory.{u}) (last : ∀ i, Fin ((H i).eventCount + 1))
    (s : ℕ → ℝ) (G : ∀ i, ((H i).stage (last i)).IncomingSlab ((H i).time (last i)) (s i))
    (L : ∀ i, (G i).TerminalLimitMetric),
    (∀ i, (G i).flow.base.metric ((H i).time (last i)) = (H i).initialMetric (last i)) →
    ∀ (eta : ℕ → ℝ) (m : ℕ → ℕ)
      (O : ∀ i, NormalizedNeck (L i).metric (eta i) (m i)),
    Tendsto eta atTop (𝓝 0) → Tendsto m atTop atTop →
    Tendsto (fun i => (O i).scale) atTop atTop →
    ∀ {a : ℝ}, 0 < a → (∀ i, a ≤ s i) →
      ∀ (parameters : ℕ → CutoffParameters)
      (records : ∀ i, ∀ j : Fin (H i).eventCount, GeometricCutoffRecord (H i) j (parameters i)),
    (∀ i y, InFixedHamiltonIveyRegion ((H i).initialMetric 0) a₀ y) →
    (∀ i y, -3 / a₀ ≤ metricScalarAt ((H i).initialMetric 0) y) →
    (∀ᶠ i in atTop, ∀ j : Fin (H i).eventCount, j.succ ≤ last i → ∀ b, (records i j).delta b ≤ δ₀) →
    (∀ᶠ i in atTop, (parameters i).modelAccuracy ≤ ε₀) →
    (∀ i, D + 1 ≤ (parameters i).modelRadius) →
    (∀ i, ⌈eps⁻¹⌉₊ + 2 ≤ (parameters i).modelOrder) →
    ∀ (q₀ : ℝ), 0 < q₀ →
    (∀ i (j : Fin (H i).eventCount), j.succ ≤ last i →
      ∀ y : ((H i).stage j.castSucc).Carrier,
      ∀ t ∈ Ioo ((H i).time j.castSucc) ((H i).time j.succ),
        q₀ < ((H i).event j).incoming.flow.scalar t y →
        |derivWithin (fun v => ((H i).event j).incoming.flow.scalar v y) (Iic t) t| ≤
          Ctime * ((H i).event j).incoming.flow.scalar t y ^ 2) →
    (∀ i y, ∀ t ∈ Ioo ((H i).time (last i)) (s i), q₀ < (G i).flow.scalar t y →
      |derivWithin (fun v => (G i).flow.scalar v y) (Iic t) t| ≤ Ctime * (G i).flow.scalar t y ^ 2) →
    ∀ {phi : ℝ → ℝ}, Perelman.AdmissiblePinchingFunction phi →
    (∀ i (j : Fin (H i).eventCount), j.succ ≤ last i →
      Perelman.PhiAlmostNonnegative ((H i).event j).incoming.flow
        (Ico ((H i).time j.castSucc) ((H i).time j.succ)) phi) →
    (∀ i, Perelman.PhiAlmostNonnegative (G i).flow
      (Ico ((H i).time (last i)) (s i)) phi) →
    (∀ i (j : Fin (H i).eventCount), j.succ ≤ last i →
      ∀ (b : ((H i).event j).RetainedBoundaryIndex) (z : ThreeBall),
        ((records i j).static b).neck.scale / 2 ≤ metricScalarAt ((records i j).static b).witness.metric
          (((records i j).static b).witness.cap z)) →
    ∀ (center : ∀ i (j : Fin (H i).eventCount), j.succ ≤ last i →
        ((H i).event j).RetainedBoundaryIndex → ((H i).event j).incoming.terminalRegularOpen)
      (precision : ∀ i (j : Fin (H i).eventCount), j.succ ≤ last i →
        ((H i).event j).RetainedBoundaryIndex → ℝ)
      (order : ∀ i (j : Fin (H i).eventCount), j.succ ≤ last i →
        ((H i).event j).RetainedBoundaryIndex → ℕ)
      (d : ∀ i (j : Fin (H i).eventCount) (hj : j.succ ≤ last i)
        (b : ((H i).event j).RetainedBoundaryIndex),
        normalizedDatum ((H i).event j).terminal.metric (center i j hj b) (precision i j hj b) (order i j hj b))
      (w : ∀ i (j : Fin (H i).eventCount) (hj : j.succ ≤ last i)
        (b : ((H i).event j).RetainedBoundaryIndex),
        StandardCap.CanonicalStaticInsertionWitness (d i j hj b)
          (parameters i).fixed.collarLength (parameters i).fixed.collar_pos (parameters i).modelRadius
          (parameters i).modelOrder (parameters i).modelAccuracy)
      (Jbig : ∀ i (j : Fin (H i).eventCount), j.succ ≤ last i →
        ((H i).event j).RetainedBoundaryIndex → standardCapWindow (parameters i).modelRadius → ((H i).stage j.succ).Carrier),
    (∀ i j hj b, IsSmoothEmbedding ThreeModel ThreeModel ∞ (Jbig i j hj b)) →
    (∀ i j hj b y (v z : TangentSpace ThreeModel y), (w i j hj b).windowMetric.inner y v z =
      ((records i j).static b).neck.scale * ((H i).initialMetric j.succ).inner (Jbig i j hj b y)
        (mfderiv ThreeModel ThreeModel (Jbig i j hj b) y v) (mfderiv ThreeModel ThreeModel (Jbig i j hj b) y z)) →
    (∀ i j hj b z, ∃ u : standardCapWindow (parameters i).modelRadius,
      ‖u.val‖ ≤ StandardCap.transitionEnd ∧
      Jbig i j hj b u = ((records i j).static b).inclusion (((records i j).static b).witness.cap z)) →
    ∀ {δ : ℝ}, 0 < δ → ∀ hδ1 : δ < 1, ∀ k : ℕ,
    ∃ (ind : ℕ → ℕ), StrictMono ind ∧
    ∃ (first : ∀ i, Fin ((H (ind i)).eventCount + 1)) (hle : ∀ i, first i ≤ last (ind i))
      (hprecision : ∀ i, eta (ind i) ≤ δ) (horder : ∀ i, k ≤ m (ind i)),
    let N := fun i => ((O (ind i)).monoDelta (hprecision i) hδ1).lowerOrder (horder i)
    (∀ i, (H (ind i)).time (first i) ≤ s (ind i) - 2 / (O (ind i)).scale) ∧
    ∃ (K : ∀ i, Set (G (ind i)).terminalRegularOpen)
      (Phi : ∀ i, neckBuffer δ → (H (ind i)).backwardSurvivorIncomingFootprint
        (first i) (last (ind i)) (hle i) (G (ind i)) (K i))
      (hPhi : ∀ i, IsLocalDiffeomorph NeckCylinderModel ThreeModel ∞ (Phi i))
      (gflow : ∀ i, ℝ → SmoothRiemannianMetric ThreeModel
        ((H (ind i)).backwardSurvivorIncomingFootprint (first i) (last (ind i)) (hle i) (G (ind i)) (K i)))
      (S : ℕ → SolutionOn (I := NeckCylinderModel) (M := neckBuffer δ)
        (RealTimeInterval.closed (-2) 0 (by norm_num)))
      (rho : ℕ → ℕ),
      StrictMono rho ∧
      (∀ i, (H (ind i)).backwardSurvivorIncomingFootprintMap
        (first i) (last (ind i)) (hle i) (G (ind i)) (K i) ∘ Phi i = (N i).chart) ∧
      (∀ i, IsSolutionOn (S i)) ∧
      (∀ i, (S i).base.metric 0 = (N i).normalizedMetric) ∧
      (∀ i t, (S i).base.metric t = localPullMetric
        (scaleMetric (N i).scale (N i).scale_pos (gflow i (s (ind i) + t / (N i).scale)))
        (Phi i) (hPhi i)) ∧
      (∀ i (j : Fin (H (ind i)).eventCount) (hf : first i ≤ j.castSucc) (hl : j.succ ≤ last (ind i)),
        ∀ t ∈ Icc ((H (ind i)).time j.castSucc) ((H (ind i)).time j.succ),
          gflow i t = (((H (ind i)).backwardSurvivorSlabMetric (first i) (last (ind i))
            (hle i) j hf hl t).restrictOpen
            ((H (ind i)).backwardSurvivorIncomingDomain (first i) (last (ind i)) (hle i) (G (ind i)))).restrictOpen
              ((H (ind i)).backwardSurvivorIncomingFootprint (first i) (last (ind i)) (hle i) (G (ind i)) (K i))) ∧
      (∀ i t, t ∈ Icc ((H (ind i)).time (last (ind i))) (s (ind i)) →
        gflow i t = ((H (ind i)).backwardSurvivorIncomingMetric
          (first i) (last (ind i)) (hle i) (G (ind i)) (L (ind i)) t).restrictOpen
          ((H (ind i)).backwardSurvivorIncomingFootprint (first i) (last (ind i)) (hle i) (G (ind i)) (K i))) ∧
      (∀ A : Set (neckBuffer δ), IsCompact A → ∀ p : ℕ, ∀ η : ℝ, 0 < η →
        ∃ j : ℕ, ∀ i ≥ j, ∀ t ∈ Icc (-(3 / 2 : ℝ)) 0,
          metricDerivNormSupOn A p ((S (rho i)).base.metric t)
            ((PDE.RicciFlow.shrinkingCylinderMetric (E := ThreeSpace) t).restrictOpen
              (neckBuffer δ)) (roundCylinderMetric.restrictOpen (neckBuffer δ)) < η) ∧
      ∀ᶠ i in atTop,
        ∃ Z : (b : ℕ) → Icc (-1 : ℝ) 0 →
          Tensor0SField (I := NeckCylinderModel) (M := neckBuffer δ) ∞ 2,
          (∀ b v x, Z b v x = iteratedDerivWithin b (fun t =>
            metricTensorField ((S (rho i)).base.metric t) x -
              metricTensorField ((shrinkingCylinderMetric
                ⟨min t 0, (min_le_right t 0).trans_lt zero_lt_one⟩).restrictOpen
                  (neckBuffer δ)) x) (Icc (-1 : ℝ) 0) v.1) ∧
          ∃ η : ℝ, η < δ ∧ ∀ r q : ℕ, r + 2 * q ≤ k →
            ∀ v : Icc (-1 : ℝ) 0, ∀ x ∈ neckClosedTest δ,
              let g := (shrinkingCylinderMetric
                ⟨v.1, v.2.2.trans_lt zero_lt_one⟩).restrictOpen (neckBuffer δ)
              Real.sqrt (normSq0S g x (r + 2)
                (cylinderTensorCovDeriv g (Z q v) r x)) ≤ η := by
  obtain ⟨ε₀, δ₀, hε₀, hδ₀, h⟩ :=
    exists_prospective_neck_convergence_of_improving_necks_of_threshold_ratio
      D r eps a₀ Ctime ha₀ heps hepssmall hr hfit
  refine ⟨ε₀, δ₀, hε₀, hδ₀, ?_⟩
  intro H last s G L hinit eta m O heta hm hscale a ha hsa
    parameters records hfixed hlower hdelta haccuracy hmargin horder q₀ hq₀
  exact h H last s G L hinit eta m O heta hm hscale ha hsa
    parameters records hfixed hlower hdelta haccuracy hmargin horder
    (fun _ => q₀) (fun _ => hq₀) (tendsto_const_nhds.div_atTop hscale)

theorem exists_uniform_selected_neck_append_backward
    (D r tol a₀ : ℝ) (Ctime : ℝ≥0) (ha₀ : 0 < a₀)
    (htol : 0 < tol) (htolsmall : tol ≤ 1 / 1000)
    (hr : StandardCap.transitionEnd + tol⁻¹ + 1 < r)
    (hfit : 64 * (r + tol⁻¹) < D) :
    ∃ ε₀ δ₀ : ℝ, 0 < ε₀ ∧ 0 < δ₀ ∧
    ∀ {δ : ℝ}, 0 < δ → ∀ hδ1 : δ < 1, ∀ k : ℕ,
    ∀ (a q₀ : ℝ), 0 < a → 0 < q₀ →
    ∀ phi : ℝ → ℝ, Perelman.AdmissiblePinchingFunction phi →
    ∃ (ηstar : ℝ) (mstar : ℕ) (Qmin : ℝ)
      (hηδ : ηstar ≤ δ) (hkm : k ≤ mstar),
      0 < ηstar ∧ 0 < Qmin ∧
    ∀ (H : ObservedHistory.{u}) (s : ℝ) (Qstage : OrientedThreeStage.{u})
      (E : MetricCutCapEvent (H.stage (Fin.last H.eventCount)) Qstage
        (H.time (Fin.last H.eventCount)) s)
      (hinit : E.incoming.flow.base.metric (H.time (Fin.last H.eventCount)) =
        H.initialMetric (Fin.last H.eventCount)),
    a ≤ s →
    ∀ (parameters : CutoffParameters) (records : ∀ j : Fin H.eventCount,
      GeometricCutoffRecord H j parameters),
    (∀ y, InFixedHamiltonIveyRegion (H.initialMetric 0) a₀ y) →
    (∀ y, -3 / a₀ ≤ metricScalarAt (H.initialMetric 0) y) →
    (∀ j b, (records j).delta b ≤ δ₀) → parameters.modelAccuracy ≤ ε₀ →
    D + 1 ≤ parameters.modelRadius → ⌈tol⁻¹⌉₊ + 2 ≤ parameters.modelOrder →
    (∀ j : Fin H.eventCount, ∀ y : (H.stage j.castSucc).Carrier,
      ∀ t ∈ Ioo (H.time j.castSucc) (H.time j.succ),
        q₀ < (H.event j).incoming.flow.scalar t y →
        |derivWithin (fun v => (H.event j).incoming.flow.scalar v y) (Iic t) t| ≤
          Ctime * (H.event j).incoming.flow.scalar t y ^ 2) →
    (∀ y, ∀ t ∈ Ioo (H.time (Fin.last H.eventCount)) s, q₀ < E.incoming.flow.scalar t y →
      |derivWithin (fun v => E.incoming.flow.scalar v y) (Iic t) t| ≤ Ctime * E.incoming.flow.scalar t y ^ 2) →
    (∀ j : Fin H.eventCount, Perelman.PhiAlmostNonnegative (H.event j).incoming.flow
      (Ico (H.time j.castSucc) (H.time j.succ)) phi) →
    Perelman.PhiAlmostNonnegative E.incoming.flow (Ico (H.time (Fin.last H.eventCount)) s) phi →
    (∀ (j : Fin H.eventCount) (b : (H.event j).RetainedBoundaryIndex) (z : ThreeBall),
      ((records j).static b).neck.scale / 2 ≤ metricScalarAt ((records j).static b).witness.metric
        (((records j).static b).witness.cap z)) →
    ∀ (center : ∀ j : Fin H.eventCount, (H.event j).RetainedBoundaryIndex →
        (H.event j).incoming.terminalRegularOpen)
      (precision : ∀ j : Fin H.eventCount, (H.event j).RetainedBoundaryIndex → ℝ)
      (order : ∀ j : Fin H.eventCount, (H.event j).RetainedBoundaryIndex → ℕ)
      (d : ∀ (j : Fin H.eventCount) (b : (H.event j).RetainedBoundaryIndex),
        normalizedDatum (H.event j).terminal.metric (center j b) (precision j b) (order j b))
      (w : ∀ (j : Fin H.eventCount) (b : (H.event j).RetainedBoundaryIndex),
        StandardCap.CanonicalStaticInsertionWitness (d j b)
          parameters.fixed.collarLength parameters.fixed.collar_pos parameters.modelRadius
          parameters.modelOrder parameters.modelAccuracy)
      (Jbig : ∀ j : Fin H.eventCount, (H.event j).RetainedBoundaryIndex →
        standardCapWindow parameters.modelRadius → (H.stage j.succ).Carrier),
    (∀ j b, IsSmoothEmbedding ThreeModel ThreeModel ∞ (Jbig j b)) →
    (∀ j b y (v z : TangentSpace ThreeModel y), (w j b).windowMetric.inner y v z =
      ((records j).static b).neck.scale * (H.initialMetric j.succ).inner (Jbig j b y)
        (mfderiv ThreeModel ThreeModel (Jbig j b) y v) (mfderiv ThreeModel ThreeModel (Jbig j b) y z)) →
    (∀ j b z, ∃ u : standardCapWindow parameters.modelRadius,
      ‖u.val‖ ≤ StandardCap.transitionEnd ∧
      Jbig j b u = ((records j).static b).inclusion (((records j).static b).witness.cap z)) →
    ∀ (η : ℝ) (m : ℕ) (O : NormalizedNeck E.terminal.metric η m),
    ∀ (hη : η ≤ ηstar) (hm : mstar ≤ m), Qmin ≤ O.scale →
    let N := (O.monoDelta (hη.trans hηδ) hδ1).lowerOrder (hkm.trans hm)
    ∃ N' : NormalizedNeck ((H.appendEvent E.incoming.lt E hinit).event
      (Fin.last H.eventCount)).terminal.metric δ k,
      HEq N' N ∧ Nonempty (IncomingBackwardNeck (H.appendEvent E.incoming.lt E hinit)
        (Fin.last H.eventCount) N' (Real.sqrt N.scale⁻¹)) := by
  obtain ⟨ε₀, δ₀, hε₀, hδ₀, h⟩ :=
    exists_threshold_uniform_selected_neck_append_backward D r tol a₀ Ctime ha₀ htol
      htolsmall hr hfit
  refine ⟨ε₀, δ₀, hε₀, hδ₀, ?_⟩
  intro δ hδ hδ1 k a q₀ ha hq₀ phi hphi
  obtain ⟨ηstar, mstar, Λ, hηδ, hkm, hηstar, hΛ, hmain⟩ := h hδ hδ1 k a ha phi hphi
  exact ⟨ηstar, mstar, Λ * max q₀ 1, hηδ, hkm, hηstar,
    mul_pos hΛ (lt_max_of_lt_right one_pos), hmain q₀ hq₀⟩

theorem exists_uniform_selected_neck_append_backward_of_initialIdentification
    (P : OrientedThreeStage.{u}) (g : P.Metric)
    (D Dbig r tol : ℝ) (Ctime : ℝ≥0)
    (hmargin : D + 1 ≤ Dbig) (htol : 0 < tol) (htolsmall : tol ≤ 1 / 1000)
    (hr : StandardCap.transitionEnd + tol⁻¹ + 1 < r)
    (hfit : 64 * (r + tol⁻¹) < D) :
    ∃ ε₀ δ₀ : ℝ, 0 < ε₀ ∧ 0 < δ₀ ∧
    ∀ {δ : ℝ}, 0 < δ → ∀ hδ1 : δ < 1, ∀ k : ℕ,
    ∀ q₀ : ℝ, 0 < q₀ →
    ∃ (ηstar : ℝ) (mstar : ℕ) (Qmin : ℝ)
      (hηδ : ηstar ≤ δ) (hkm : k ≤ mstar),
      0 < ηstar ∧ 0 < Qmin ∧
    ∀ (p₀ : CutoffParameters), p₀.modelRadius = Dbig →
      ⌈tol⁻¹⌉₊ + 2 ≤ p₀.modelOrder → p₀.modelAccuracy ≤ ε₀ →
    ∀ (H : RetainedCoreHistory.{u}), InitialIdentification P g H.toHistory →
    ∀ ρ : ℝ, H.hasCanonicalCutoffRecords p₀ δ₀ ρ →
    ∀ (s : ℝ) (Qstage : OrientedThreeStage.{u})
      (E : MetricCutCapEvent (H.stage (Fin.last H.eventCount)) Qstage
        (H.time (Fin.last H.eventCount)) s)
      (hinit : E.incoming.flow.base.metric (H.time (Fin.last H.eventCount)) =
        H.initialMetric (Fin.last H.eventCount)),
    E.incoming.SingularEndpoint →
    (∀ j : Fin H.eventCount, ∀ y : (H.stage j.castSucc).Carrier,
      ∀ t ∈ Ioo (H.time j.castSucc) (H.time j.succ),
        q₀ < (H.toHistory.event j).incoming.flow.scalar t y →
        |derivWithin (fun v => (H.toHistory.event j).incoming.flow.scalar v y) (Iic t) t| ≤
          Ctime * (H.toHistory.event j).incoming.flow.scalar t y ^ 2) →
    (∀ y, ∀ t ∈ Ioo (H.time (Fin.last H.eventCount)) s, q₀ < E.incoming.flow.scalar t y →
      |derivWithin (fun v => E.incoming.flow.scalar v y) (Iic t) t| ≤ Ctime * E.incoming.flow.scalar t y ^ 2) →
    ∀ (η : ℝ) (m : ℕ) (O : NormalizedNeck E.terminal.metric η m),
    ∀ (hη : η ≤ ηstar) (hm : mstar ≤ m), Qmin ≤ O.scale →
    let N := (O.monoDelta (hη.trans hηδ) hδ1).lowerOrder (hkm.trans hm)
    ∃ N' : NormalizedNeck ((H.toHistory.appendEvent E.incoming.lt E hinit).event
      (Fin.last H.eventCount)).terminal.metric δ k,
      HEq N' N ∧ Nonempty (IncomingBackwardNeck (H.toHistory.appendEvent E.incoming.lt E hinit)
        (Fin.last H.eventCount) N' (Real.sqrt N.scale⁻¹)) := by
  classical
  obtain ⟨a₀, ha₀, hinitial⟩ := exists_pos_fixedHamiltonIveyRegion_for_identified_histories P g
  obtain ⟨Phi, hPhi, hpinch⟩ := Perelman.exists_admissiblePinchingFunction_for_identified_incomingSlabs P g
  obtain ⟨a, ha, htime⟩ := exists_pos_le_singular_incoming_time_of_initialIdentification P g
  obtain ⟨εback, δ₀, hεback, hδ₀, hback⟩ := exists_uniform_selected_neck_append_backward
    D r tol a₀ Ctime ha₀ htol htolsmall hr hfit
  have hDbig : StandardCap.transitionEnd < Dbig := by
    have := StandardCap.transitionEnd_pos
    have := inv_pos.mpr htol
    linarith
  obtain ⟨εscalar, hεscalar, hscalar⟩ := exists_presented_cap_scalar_lower_bound_of_canonical_window Dbig hDbig
  refine ⟨min εback εscalar, δ₀, lt_min hεback hεscalar, hδ₀, ?_⟩
  intro δ hδ hδ1 k q₀ hq₀
  obtain ⟨ηstar,mstar,Qmin,hηδ,hkm,hηstar,hQmin,hmain⟩ := hback hδ hδ1 k a q₀ ha hq₀ Phi hPhi
  refine ⟨ηstar,mstar,Qmin,hηδ,hkm,hηstar,hQmin,?_⟩
  intro p₀ hpD hpm hpε H A ρ hInv s Qstage E hinit hsing hderiv hfinal η m O hη hm hscale
  obtain ⟨p,_,hmodel,horder,haccuracy,_,records,hcanonical,hδold,_⟩ := hInv
  have hstart := hinitial H.toHistory A
  have hs := htime H.toHistory A (fun j => (records j).singular) (Fin.last H.eventCount) s E.incoming hinit hsing
  have hcap : ∀ (j : Fin H.eventCount) (b : (H.toHistory.event j).RetainedBoundaryIndex) (z : ThreeBall),
      ((records j).static b).neck.scale / 2 ≤
        metricScalarAt ((records j).static b).witness.metric (((records j).static b).witness.cap z) := by
    intro j b z
    have hh := hscalar (H.toHistory.event j) (fixed := p.fixed) (m := p.modelOrder) (ε := p.modelAccuracy)
    rw [← hpD, ← hmodel] at hh
    exact hh (haccuracy.trans_le (hpε.trans (min_le_right _ _))) (by omega) ((records j).static b)
      (hcanonical j b) z
  choose center precision order datum w hdatum hmetric hmark using hcanonical
  have hzero (j : Fin H.eventCount) (b : (H.toHistory.event j).RetainedBoundaryIndex)
      (y : standardCapWindow p.modelRadius) (v z : TangentSpace ThreeModel y) :
      (w j b).windowMetric.inner y v z = ((records j).static b).neck.scale *
        (H.initialMetric j.succ).inner (((records j).static b).window y)
          (mfderiv ThreeModel ThreeModel ((records j).static b).window y v)
          (mfderiv ThreeModel ThreeModel ((records j).static b).window y z) := by
    have he : (H.toHistory.event j).outputMetric = H.initialMetric j.succ := H.event_output j
    have hh := hmetric j b y v z
    rw [he] at hh
    exact hh
  exact hmain H.toHistory s Qstage E hinit hs p records hstart.1 hstart.2
    (fun j b => ((records j).delta_le b).trans (hδold j))
    (haccuracy.trans_le (hpε.trans (min_le_left _ _)))
    (by rw [hmodel,hpD]; exact hmargin) (by omega) hderiv hfinal
    (fun j => hpinch H.toHistory A p records j.castSucc (H.time j.succ)
      (H.toHistory.event j).incoming (H.toHistory.event_initial j))
    (hpinch H.toHistory A p records (Fin.last H.eventCount) s E.incoming hinit)
    hcap center precision order datum w (fun j b => ((records j).static b).window)
    (fun j b => ((records j).static b).window_smooth) hzero hmark η m O hη hm hscale

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
