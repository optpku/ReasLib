/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.AsymptoticShrinker.Inputs
import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.CompactnessFrontierReduction
import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.AsymptoticShrinkerBlowdown
import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.AsymptoticShrinkerNormalization
import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.Splitting.NegativeTimeExtension

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

open Bundle Filter Set
open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian.Topology
open DifferentialGeometry.CheegerGromovCompactness
open CanonicalNeighborhood
open scoped _root_.Manifold ContDiff _root_.Topology

universe u uE uH

section MetricCompactnessAtBase

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

def SubsequenceStaircaseCompactnessFrontier
    (X : PointedRiemannianSeq.{u, uE, uH} (I := I))
    (hcomplete : SeqMetricComplete (I := I) X)
    (hconnected : ∀ i : ℕ,
      let _ : TopologicalSpace (X.obj i).M := (X.obj i).topology
      ConnectedSpace (X.obj i).M)
    (_hinj : BaseInjBound (I := I) X) : Prop :=
  ∀ φ : ℕ → ℕ, StrictMono φ → Nonempty (SeqBallGeometry (I := I) (X.subseq φ)) →
    HasSubsequencePairwiseApproximateIsometries (I := I) (X.subseq φ)
      (fun k => properMetricOn (I := I) ((X.subseq φ).obj k)
        ((hcomplete.subseq φ).complete k)
        ((PointedRiemannianSeq.connected_subseq hconnected φ) k))

theorem subsequenceStaircaseCompactnessFrontier_of_localStaircaseCompactnessFrontier
    (X : PointedRiemannianSeq.{u, uE, uH} (I := I))
    (hcomplete : SeqMetricComplete (I := I) X)
    (hconnected : ∀ i : ℕ,
      let _ : TopologicalSpace (X.obj i).M := (X.obj i).topology
      ConnectedSpace (X.obj i).M)
    (hinj : BaseInjBound (I := I) X)
    (h : LocalStaircaseCompactnessFrontier (I := I) X) :
    SubsequenceStaircaseCompactnessFrontier (I := I) X hcomplete hconnected hinj := by
  intro φ hφ hball
  obtain ⟨ψ, hψ, b, hd⟩ := h φ hφ (hcomplete.subseq φ)
    (PointedRiemannianSeq.connected_subseq hconnected φ) (hinj.subseq φ) hball
  obtain ⟨σ, hσ, hpair⟩ :=
    b.exists_pairwise_approximate_isometry_subsequence_of_bounded_geometry (Classical.choice hd)
      (hcomplete.subseq (φ ∘ ψ))
      (PointedRiemannianSeq.connected_subseq hconnected (φ ∘ ψ))
  exact ⟨ψ ∘ σ, hψ.comp hσ, hpair⟩

theorem subsequenceStaircaseCompactnessFrontier_of_seqBoundedGeometry
    (X : PointedRiemannianSeq.{u, uE, uH} (I := I))
    (hcomplete : SeqMetricComplete (I := I) X)
    (hconnected : ∀ i : ℕ,
      let _ : TopologicalSpace (X.obj i).M := (X.obj i).topology
      ConnectedSpace (X.obj i).M)
    (hinj : BaseInjBound (I := I) X)
    (hgeom : SeqBoundedGeometry (I := I) X) :
    SubsequenceStaircaseCompactnessFrontier (I := I) X hcomplete hconnected hinj := by
  intro φ hφ hball
  exact staircaseApproximateIsometryFrontier_of_seqBoundedGeometry (I := I) (X.subseq φ)
    (hgeom.subseq φ) (hcomplete.subseq φ)
    (PointedRiemannianSeq.connected_subseq hconnected φ) (hinj.subseq φ) hball

theorem exists_local_pointed_metric_compactness_of_subsequenceStaircaseFrontier
    (X : PointedRiemannianSeq.{u, uE, uH} (I := I))
    (hcomplete : SeqMetricComplete (I := I) X)
    (hconnected : ∀ i : ℕ,
      let _ : TopologicalSpace (X.obj i).M := (X.obj i).topology
      ConnectedSpace (X.obj i).M)
    (hinj : BaseInjBound (I := I) X)
    (hjets : ∀ A : ℝ, 0 < A → ∀ p : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ᶠ i in atTop,
        let _ : TopologicalSpace (X.obj i).M := (X.obj i).topology
        let _ : ChartedSpace H (X.obj i).M := (X.obj i).charted
        let _ : IsManifold I ∞ (X.obj i).M := (X.obj i).smooth
        let _ : T2Space (X.obj i).M := (X.obj i).t2
        let _ : SigmaCompactSpace (X.obj i).M := (X.obj i).sigmaCompact
        ∀ x : (X.obj i).M,
          riemannianEDistOf (I := I) (X.obj i).metric (X.obj i).basepoint x ≤
            ENNReal.ofReal A → curvDerivNorm (I := I) p (X.obj i).metric x ≤ C)
    (hfrontier : SubsequenceStaircaseCompactnessFrontier (I := I) X hcomplete hconnected hinj) :
    ∃ P : MetricCompactLimit (I := I) X,
      (∀ k : ℕ, P.convergence.metrics.domain k =
        CanonicalMetricCompactness.canonicalSourceData (I := I) P.maps k) ∧
      (∀ k : ℕ,
        let D := P.convergence.metrics.domain k
        let _ : TopologicalSpace (MetricSourceDomain (I := I) P.maps k) := D.topology
        let _ : ChartedSpace H (MetricSourceDomain (I := I) P.maps k) := D.charted
        let _ : IsManifold I ∞ (MetricSourceDomain (I := I) P.maps k) := D.smooth
        D.referenceMetric = D.limitMetric) ∧
      (let _ : TopologicalSpace P.limit.M := P.limit.topology
       ConnectedSpace P.limit.M) := by
  obtain ⟨φ, hφ, hball⟩ := exists_subseq_seqBallGeometry_of_local_jets (I := I) X hjets
  obtain ⟨σ, hσ, hpair⟩ := hfrontier φ hφ hball
  have hpairX : HasPairwiseApproximateIsometries (I := I) (X := X.subseq (φ ∘ σ))
      (fun k => properMetricOn (I := I) (X.obj ((φ ∘ σ) k))
        (hcomplete.complete ((φ ∘ σ) k)) (hconnected ((φ ∘ σ) k))) := hpair
  obtain ⟨C⟩ :=
    exists_connectedCanonicalMetricCompactness_of_hasSubsequencePairwiseApproximateIsometries
      (I := I) X hcomplete hconnected ⟨φ ∘ σ, hφ.comp hσ, hpairX⟩
  exact ⟨C.canonical.compactness, C.canonical.domain_eq_canonical,
    C.canonical.reference_eq_limit, C.connected⟩

end MetricCompactnessAtBase

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

section ReducedVolumeSlab

variable (F : PointedFlowData.{u, uE, uH} (I := I) ancientTimeInterval)

attribute [local instance] DifferentialGeometry.CheegerGromovCompactness.PointedFlowData.topology
attribute [local instance] DifferentialGeometry.CheegerGromovCompactness.PointedFlowData.charted
attribute [local instance] DifferentialGeometry.CheegerGromovCompactness.PointedFlowData.smooth
attribute [local instance] DifferentialGeometry.CheegerGromovCompactness.PointedFlowData.t2
attribute [local instance] DifferentialGeometry.CheegerGromovCompactness.PointedFlowData.sigmaCompact
attribute [local instance] DifferentialGeometry.CheegerGromovCompactness.PointedFlowData.t2TangentBundle

omit [I.Boundaryless] in
theorem ancient_reducedVolume_antitone_of_slabAntitone
    (h : redVolumeIcoSlabAntitone (I := I) (D := ancientTimeInterval) F.S) (p : F.M) :
    AntitoneOn (intrinsicReducedVolume F.S 0 p) (Set.Ioi 0) := by
  intro tau1 h1 tau2 h2 h12
  have hle := h 0 p F.isSolution h1 h12 (by simp)
    (fun t ht => by
      simp only [ancientTimeInterval_regular, Set.mem_Iio]
      exact ht.2)
  simpa only [intrinsicReducedVolume_eq_redVolume] using hle

omit [I.Boundaryless] in
theorem not_Icc_neg_one_zero_subset_ancientTimeInterval_regular :
    ¬ (Set.Icc (-1 : ℝ) 0 ⊆ ancientTimeInterval.regular) := by
  intro h
  have h0 := h (Set.mem_Icc.mpr ⟨by norm_num, le_rfl⟩)
  simp only [ancientTimeInterval_regular, Set.mem_Iio] at h0
  exact absurd h0 (lt_irrefl (0 : ℝ))

omit [I.Boundaryless] in
theorem Ico_neg_one_zero_subset_ancientTimeInterval_regular :
    Set.Ico (-1 : ℝ) 0 ⊆ ancientTimeInterval.regular := by
  intro t ht
  simp only [ancientTimeInterval_regular, Set.mem_Iio]
  exact ht.2

end ReducedVolumeSlab

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

end
