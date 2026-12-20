/-
Project repository: https://github.com/optpku/ReasLib
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.TensorHilbert.MetricPerturbation.JetBounds
import ReasLib.Geometry.DifferentialGeometry.Analysis.Parabolic.RicciLinearization.MetricPerturbationPath.Basic
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Embedding.SmoothCore
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.TensorHilbert.CovariantJet.Basic
import ReasLib.Geometry.DifferentialGeometry.Analysis.Estimates.QuarticInterpolation
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.TensorHilbert.CovariantJet.Interpolation

/-!
# Jet bounds for coefficients along metric perturbations

A single squared estimate for the second jet gives two kinds of difference
estimate. At third order we add the two differences after taking square
roots. At fourth order we first interpolate the input jets so that the
highest derivative enters linearly.
-/

noncomputable section

open Manifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral
open DifferentialGeometry.Analysis (quartic_product_sum_le_interpolation_square
  sq_add_sq_le_sq_add_of_nonneg)
open DifferentialGeometry.Analysis.Spectral (ccOperatorFieldComp ccTensorToHs ccTensorToHs_smul)
open ContinuousLinearMap
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.PDE.DeTurck.RicciLinearization
open DifferentialGeometry.Analysis.Spectral.MetricRealization

variable
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
      [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

/-- A tensor coefficient evaluated along the segment from the background
metric to a perturbation. Both endpoints use the same fibre bound. -/
abbrev MetricPathCoefficient (g : SmoothRiemannianMetric I M) (p q : ℕ) :=
  ∀ (T : SmoothCcTensor g 0 2) {δ : ℝ},
    gFibreOpBound g (ccTensorBilinSymm g T) δ →
    gFibreOpBound g (ccTensorBilinSymm g (0 : SmoothCcTensor g 0 2)) δ →
    ℝ → SmoothCcTensor g p q

namespace MetricPathCoefficient

variable {g : SmoothRiemannianMetric I M} {p q : ℕ}
  (F : MetricPathCoefficient g p q)

/-- Evaluate a metric-dependent coefficient along each radial path. -/
abbrev along (g : SmoothRiemannianMetric I M)
    (A : SmoothRiemannianMetric I M → SmoothCcTensor g p q) : MetricPathCoefficient g p q :=
  fun T _ hT hZ s => A (metricPerturbationPath g T 0 hT hZ s)

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [BoundarylessManifold I M] in
/-- Scaling along the unit interval contracts every covariant jet. -/
theorem radial_jet_le {m : ℕ} {s C : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1)
    {T : SmoothCcTensor g p q} (h : covariantJetNormSq g m T ≤ C) :
    covariantJetNormSq g m (s • T) ≤ C := by
  exact covariantJetNormSq_smul_le (by rw [abs_of_nonneg hs.1]; exact hs.2) h

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [BoundarylessManifold I M] in
/-- The contraction holds for each individual derivative as well as their sum. -/
theorem radial_iteratedCovGrad_le (T : SmoothCcTensor g p q) {s : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) (k : ℕ) :
    ‖iteratedCovGrad g p q k (s • T)‖ ^ 2 ≤
      ‖iteratedCovGrad g p q k T‖ ^ 2 := by
  rw [DifferentialGeometry.Analysis.Spectral.iteratedCovGrad_smul, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg hs.1]
  exact pow_le_pow_left₀ (mul_nonneg hs.1 (norm_nonneg _))
    (mul_le_of_le_one_left (norm_nonneg _) hs.2) 2

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [BoundarylessManifold I M] in
/-- Any nonnegative integer power of the inhomogeneous jet weight is
nonincreasing when a tensor is contracted along a radius. -/
theorem radial_jet_weight_le (T : SmoothCcTensor g p q) (m : ℕ)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) :
    (1 + covariantJetNormSq g m (s • T)) ^ n ≤ (1 + covariantJetNormSq g m T) ^ n :=
  pow_le_pow_left₀ (add_nonneg zero_le_one (covariantJetNormSq_nonneg g _))
    (add_le_add le_rfl (radial_jet_le hs le_rfl)) n

/-- For the spectral embedding the same contraction works at all real orders. -/
theorem radial_sobolev_le {σ s C : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1)
    {T : SmoothCcTensor g 0 q} (h : ‖ccTensorToHs g q σ T‖ ≤ C) :
    ‖ccTensorToHs g q σ (s • T)‖ ≤ C := by
  rw [ccTensorToHs_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans h

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] [SigmaCompactSpace M] in
/-- Along a radius, the metric uses the scaled tensor and satisfies the endpoint fibre bound. -/
theorem radial_metric (g : SmoothRiemannianMetric I M) (T : SmoothCcTensor g 0 2)
    {δ : ℝ} (hδ : δ < 1)
    (hT : gFibreOpBound g (ccTensorBilinSymm g T) δ)
    (hZ : gFibreOpBound g (ccTensorBilinSymm g (0 : SmoothCcTensor g 0 2)) δ)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    (∀ (x : M) (u v : TangentSpace I x),
      (metricPerturbationPath g T 0 hT hZ s).inner x u v =
        g.inner x u v + ccTensorBilinSymm g (s • T) x u v) ∧
    gFibreOpBound g (ccTensorBilinSymm g (s • T)) δ := by
  constructor
  · intro x u v
    simpa only [convexPerturbation, smul_zero, zero_add] using
      metricPerturbationPath_inner_of_mem g T 0 hT hZ
        (Icc_subset_metricPerturbationPathDomain hδ hδ hs) x u v
  · have hweight : |1 - s| * δ + |s| * δ = δ := by
      rw [abs_of_nonneg (sub_nonneg.mpr hs.2), abs_of_nonneg hs.1]
      ring
    simpa only [convexPerturbation, smul_zero, zero_add, hweight] using
      convexPerturbation_gFibreOpBound_abs g T 0 hT hZ s

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] [SigmaCompactSpace M] in
/-- Scaling a symmetric radial perturbation preserves symmetry and the fibre bound. -/
theorem radial_geometry (g : SmoothRiemannianMetric I M) (T : SmoothCcTensor g 0 2)
    (hsym : ∀ (x : M) (u v : TangentSpace I x), ccTensorBilin g T x u v = ccTensorBilin g T x v u)
    {δ : ℝ} (hδ : δ < 1)
    (hT : gFibreOpBound g (ccTensorBilinSymm g T) δ)
    (hZ : gFibreOpBound g (ccTensorBilinSymm g (0 : SmoothCcTensor g 0 2)) δ)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    (∀ (x : M) (u v : TangentSpace I x),
      ccTensorBilin g (s • T) x u v = ccTensorBilin g (s • T) x v u) ∧
    (∀ (x : M) (u v : TangentSpace I x),
      (metricPerturbationPath g T 0 hT hZ s).inner x u v =
        g.inner x u v + ccTensorBilinSymm g (s • T) x u v) ∧
    gFibreOpBound g (ccTensorBilinSymm g (s • T)) δ := by
  refine ⟨?_, radial_metric g T hδ hT hZ hs⟩
  intro x u v
  simp only [ccTensorBilin_apply, ccTensorModel_smul, smul_apply, smul_eq_mul]
  apply congrArg (fun z : ℝ => s * z)
  simpa only [ccTensorBilin_apply] using hsym x u v

/-- The scaled tensor is a symmetric perturbation giving the metric on the
segment. The same fibre bound and both prescribed jet bounds remain valid. -/
theorem radial_bounds (g : SmoothRiemannianMetric I M) (T : SmoothCcTensor g 0 2)
    (hsym : ∀ (x : M) (u v : TangentSpace I x), ccTensorBilin g T x u v = ccTensorBilin g T x v u)
    {δ : ℝ} (hδ : δ < 1)
    (hT : gFibreOpBound g (ccTensorBilinSymm g T) δ)
    (hZ : gFibreOpBound g (ccTensorBilinSymm g (0 : SmoothCcTensor g 0 2)) δ)
    {j k : ℕ} {σ R A ρ s : ℝ}
    (hj : covariantJetNormSq g j T ≤ R) (hk : covariantJetNormSq g k T ≤ A)
    (hn : ‖ccTensorToHs g 2 σ T‖ ≤ ρ) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    (∀ (x : M) (u v : TangentSpace I x),
      ccTensorBilin g (s • T) x u v = ccTensorBilin g (s • T) x v u) ∧
    (∀ (x : M) (u v : TangentSpace I x),
      (metricPerturbationPath g T 0 hT hZ s).inner x u v =
        g.inner x u v + ccTensorBilinSymm g (s • T) x u v) ∧
    gFibreOpBound g (ccTensorBilinSymm g (s • T)) δ ∧
    covariantJetNormSq g j (s • T) ≤ R ∧ covariantJetNormSq g k (s • T) ≤ A ∧
    ‖ccTensorToHs g 2 σ (s • T)‖ ≤ ρ := by
  obtain ⟨hsym', hinner, hbound⟩ := radial_geometry g T hsym hδ hT hZ hs
  exact ⟨hsym', hinner, hbound, radial_jet_le hs hj, radial_jet_le hs hk, radial_sobolev_le hs hn⟩

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [BoundarylessManifold I M] in
/-- The jet of a radial difference contracts at every order. -/
theorem radial_sub_jet_le {m : ℕ} {s D : ℝ} {T U : SmoothCcTensor g p q}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) (h : covariantJetNormSq g m (T - U) ≤ D) :
    covariantJetNormSq g m (s • T - s • U) ≤ D := by
  rw [← smul_sub]
  exact radial_jet_le hs h

/-- Radial differences contract in every spectral Sobolev norm. -/
theorem radial_sub_sobolev_le {σ s N : ℝ} {T U : SmoothCcTensor g 0 q}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) (h : ‖ccTensorToHs g q σ (T - U)‖ ≤ N) :
    ‖ccTensorToHs g q σ (s • T - s • U)‖ ≤ N := by
  rw [← smul_sub]
  exact radial_sobolev_le hs h

/-- A metric coefficient with a Sobolev Lipschitz estimate retains the same
constants on two radial paths at a common time. The coefficient may depend
on the tensor as well as on the perturbed metric. -/
theorem radial_pair_le {m : ℕ} {σ ρ C B N s δ : ℝ}
    {F : SmoothRiemannianMetric I M → SmoothCcTensor g 0 2 → SmoothCcTensor g p q}
    (hop : MetricCoefficientJetBounds g σ m F ρ C B) {T U : SmoothCcTensor g 0 2}
    (hδ : δ < 1) (hT : gFibreOpBound g (ccTensorBilinSymm g T) δ)
    (hU : gFibreOpBound g (ccTensorBilinSymm g U) δ)
    (hZ : gFibreOpBound g (ccTensorBilinSymm g (0 : SmoothCcTensor g 0 2)) δ)
    (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (ht : ‖ccTensorToHs g 2 σ T‖ ≤ ρ) (hu : ‖ccTensorToHs g 2 σ U‖ ≤ ρ)
    (hd : ‖ccTensorToHs g 2 σ (T - U)‖ ≤ N) :
    let X := F (metricPerturbationPath g T 0 hT hZ s) (s • T)
    let Y := F (metricPerturbationPath g U 0 hU hZ s) (s • U)
    covariantJetNormSq g m (X - Y) ≤ (C * N) ^ 2 ∧
      covariantJetNormSq g m X ≤ B ^ 2 ∧ covariantJetNormSq g m Y ≤ B ^ 2 := by
  dsimp only
  rw [mul_pow]
  exact hop.pair_le _ _ _ _
    (radial_metric g T hδ hT hZ hs).1 (radial_metric g U hδ hU hZ hs).1
    (radial_sobolev_le hs ht) (radial_sobolev_le hs hu)
    (pow_le_pow_left₀ (norm_nonneg _) (radial_sub_sobolev_le hs hd) 2)

/-- Transport a jet difference and a Sobolev difference to the same point
of the two radial paths. -/
theorem radial_sub_bounds {m : ℕ} {σ D N s : ℝ}
    {T U : SmoothCcTensor g 0 q} (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (hD : covariantJetNormSq g m (T - U) ≤ D)
    (hN : ‖ccTensorToHs g q σ (T - U)‖ ≤ N) :
    covariantJetNormSq g m (s • T - s • U) ≤ D ∧
      ‖ccTensorToHs g q σ (s • T - s • U)‖ ≤ N :=
  ⟨radial_sub_jet_le hs hD, radial_sub_sobolev_le hs hN⟩

/-- A common radius and scalar estimate for the pair of radial paths.
The final predicate can estimate a single coefficient or a family uniformly. -/
abbrev DifferenceEstimate (g : SmoothRiemannianMetric I M) (m : ℕ)
    (weight : ℝ → ℝ → ℝ → ℝ → ℝ)
    (P : ∀ (T U : SmoothCcTensor g 0 2) {δ : ℝ},
      gFibreOpBound g (ccTensorBilinSymm g T) δ →
      gFibreOpBound g (ccTensorBilinSymm g U) δ →
      gFibreOpBound g (ccTensorBilinSymm g (0 : SmoothCcTensor g 0 2)) δ →
      ℝ → ℝ → Prop) : Prop :=
  ∃ ρ : ℝ, ∃ B : ℝ → ℝ,
      0 < ρ ∧ (∀ R : ℝ, 0 ≤ R → 0 ≤ B R) ∧
      ∀ (T U : SmoothCcTensor g 0 2)
        (_hT : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin g T x u v =
            ccTensorBilin g T x v u)
        (_hU : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin g U x u v =
            ccTensorBilin g U x v u)
        {δ : ℝ} (_hδ_le : δ ≤ 1 / 3) (_hδ0 : 0 ≤ δ)
        (hδT : gFibreOpBound g
          (ccTensorBilinSymm g T) δ)
        (hδU : gFibreOpBound g
          (ccTensorBilinSymm g U) δ)
        (hδZ : gFibreOpBound g
          (ccTensorBilinSymm g
            (0 : SmoothCcTensor g 0 2)) δ)
        (R A D N : ℝ),
        0 ≤ R → 0 ≤ A → 0 ≤ D → 0 ≤ N →
        covariantJetNormSq g 2 T ≤ R ^ 2 →
        covariantJetNormSq g 2 U ≤ R ^ 2 →
        covariantJetNormSq g 3 T ≤ A ^ 2 →
        covariantJetNormSq g 3 U ≤ A ^ 2 →
        covariantJetNormSq g (m + 1) (T - U) ≤ D ^ 2 →
        ‖ccTensorToHs g 2 (2 : ℝ) T‖ ≤ ρ →
        ‖ccTensorToHs g 2 (2 : ℝ) U‖ ≤ ρ →
        ‖ccTensorToHs g 2 (2 : ℝ) (T - U)‖ ≤ N →
        ∀ {s : ℝ}, s ∈ Set.Icc (0 : ℝ) 1 →
      P T U hδT hδU hδZ s (weight (B R) A D N)

/-- Transfer a jet difference estimate from order m + 1 to order m. -/
abbrev HasJetDifferenceBound (m : ℕ) (weight : ℝ → ℝ → ℝ → ℝ → ℝ) : Prop :=
  DifferenceEstimate g m weight fun T U {_} hT hU hZ s C =>
    covariantJetNormSq g m (F T hT hZ s - F U hU hZ s) ≤ C

/-- Growth of a pointwise coefficient as a function of the higher input jet.
The constant is allowed to depend on the lower jet radius. -/
abbrev HasJetGrowthBound (m : ℕ) (weight : ℝ → ℝ) : Prop :=
  ∃ D : ℝ → ℝ, (∀ R, 0 ≤ R → 0 ≤ D R) ∧
    ∀ (T : SmoothCcTensor g 0 2)
      (_ : ∀ (x : M) (u v : TangentSpace I x), ccTensorBilin g T x u v = ccTensorBilin g T x v u)
      {δ : ℝ} (_ : δ ≤ 1 / 3) (_ : 0 ≤ δ)
      (hT : gFibreOpBound g (ccTensorBilinSymm g T) δ)
      (hZ : gFibreOpBound g (ccTensorBilinSymm g (0 : SmoothCcTensor g 0 2)) δ)
      (R A : ℝ), 0 ≤ R → 0 ≤ A →
      covariantJetNormSq g 2 T ≤ R ^ 2 → covariantJetNormSq g 3 T ≤ A ^ 2 →
      ∀ {s : ℝ}, s ∈ Set.Icc (0 : ℝ) 1 →
        covariantJetNormSq g m (F T hT hZ s) ≤ D R * weight A

/-- The corresponding increment estimate before multiplication by an
operator that depends on the metric. No Sobolev smallness is required. -/
abbrev HasJetIncrementBound (m : ℕ) (weight : ℝ → ℝ) : Prop :=
  ∃ C : ℝ → ℝ, (∀ R, 0 ≤ R → 0 ≤ C R) ∧
    ∀ (T U : SmoothCcTensor g 0 2)
      (_ : ∀ (x : M) (u v : TangentSpace I x), ccTensorBilin g T x u v = ccTensorBilin g T x v u)
      (_ : ∀ (x : M) (u v : TangentSpace I x), ccTensorBilin g U x u v = ccTensorBilin g U x v u)
      {δ : ℝ} (_ : δ ≤ 1 / 3) (_ : 0 ≤ δ)
      (hT : gFibreOpBound g (ccTensorBilinSymm g T) δ)
      (hU : gFibreOpBound g (ccTensorBilinSymm g U) δ)
      (hZ : gFibreOpBound g (ccTensorBilinSymm g (0 : SmoothCcTensor g 0 2)) δ)
      (R A D : ℝ), 0 ≤ R → 0 ≤ A → 0 ≤ D →
      covariantJetNormSq g 2 T ≤ R ^ 2 → covariantJetNormSq g 2 U ≤ R ^ 2 →
      covariantJetNormSq g 3 T ≤ A ^ 2 → covariantJetNormSq g 3 U ≤ A ^ 2 →
      covariantJetNormSq g (m + 1) (T - U) ≤ D ^ 2 →
      ∀ {s : ℝ}, s ∈ Set.Icc (0 : ℝ) 1 →
        covariantJetNormSq g m (F T hT hZ s - F U hU hZ s) ≤ C R * (weight A * D ^ 2)

/-- Contract an arbitrary permutation of an extended coefficient with a
metric-dependent operator. The Sobolev radius is inherited from the operator,
and each extra slot costs one factor of the dimension in the squared bound. -/
theorem HasJetIncrementBound.contract {m k c : ℕ} {weight : ℝ → ℝ}
    (hX : F.HasJetGrowthBound m weight) (hXd : F.HasJetIncrementBound m weight)
    (hw : ∀ A, 0 ≤ A → 0 ≤ weight A)
    (G : SmoothRiemannianMetric I M → SmoothCcTensor g (q + k) c)
    (hG : ∃ ρ C B : ℝ, 0 < ρ ∧ 0 ≤ C ∧ 0 ≤ B ∧
      MetricCoefficientJetBounds g 2 2 (fun t _ => G t) ρ C B)
    (hprod : ∃ K : ℝ, 0 ≤ K ∧ ∀ (Φ : SmoothCcTensor g (q + k) c)
        (X : SmoothCcTensor g (p + k) (q + k)),
      covariantJetNormSq g m (ccOperatorFieldComp g (p + k) (q + k) c Φ X) ≤
        K * covariantJetNormSq g 2 Φ * covariantJetNormSq g m X)
    (σ : Equiv.Perm (Fin (q + k))) (a : ℝ) (Y : MetricPathCoefficient g (p + k) c)
    (heq : ∀ (T : SmoothCcTensor g 0 2)
      (_ : ∀ (x : M) (u v : TangentSpace I x), ccTensorBilin g T x u v = ccTensorBilin g T x v u)
      {δ : ℝ} (_ : δ < 1)
      (hT : gFibreOpBound g (ccTensorBilinSymm g T) δ)
      (hZ : gFibreOpBound g (ccTensorBilinSymm g (0 : SmoothCcTensor g 0 2)) δ)
      {s : ℝ}, s ∈ Set.Icc (0 : ℝ) 1 →
        Y T hT hZ s = a • ccOperatorFieldComp g (p + k) (q + k) c
          (G (metricPerturbationPath g T 0 hT hZ s))
          (permutedSlotExtension g p q k σ (F T hT hZ s))) :
    Y.HasJetDifferenceBound m (fun b A D N => b * (weight A * (D ^ 2 + N ^ 2))) := by
  obtain ⟨ρ, C, B, hρ, _, _, hop⟩ := hG
  obtain ⟨K, hK, hcomp⟩ := hprod
  obtain ⟨L, hL, hsize⟩ := hX
  obtain ⟨J, hJ, hinc⟩ := hXd
  let d := (Module.finrank ℝ E : ℝ) ^ k
  have hd : 0 ≤ d := by unfold d; positivity
  refine ⟨ρ, fun R => a ^ 2 * (2 * (K * C ^ 2 * (d * L R) + K * B ^ 2 * (d * J R))),
    hρ, ?_, ?_⟩
  · intro R hR
    have := hL R hR
    have := hJ R hR
    positivity
  intro T U hT hU δ hδ_le hδ0 hδT hδU hδZ
    R A D N hR hA hD hN hT2 hU2 hT3 hU3 hTU hTn hUn hTUn s hs
  have hδ := lt_of_le_of_lt hδ_le (by norm_num : (1 : ℝ) / 3 < 1)
  obtain ⟨hDiff, _, hb⟩ := radial_pair_le hop hδ hδT hδU hδZ hs hTn hUn hTUn
  have h₁ := hsize T hT hδ_le hδ0 hδT hδZ R A hR hA hT2 hT3 hs
  have h₂ := hinc T U hT hU hδ_le hδ0 hδT hδU hδZ R A D hR hA hD
    hT2 hU2 hT3 hU3 hTU hs
  have h₁' := (covariantJetNormSq_permutedSlotExtension_le g p q k m σ _).trans
    (mul_le_mul_of_nonneg_left h₁ hd)
  have h₂' := (covariantJetNormSq_permutedSlotExtension_le g p q k m σ _).trans
    (mul_le_mul_of_nonneg_left h₂ hd)
  rw [permutedSlotExtension_sub] at h₂'
  rw [← mul_assoc d] at h₁' h₂'
  dsimp only
  rw [heq T hT hδ hδT hδZ hs, heq U hU hδ hδU hδZ hs, ← smul_sub,
    covariantJetNormSq_smul, mul_assoc (a ^ 2)]
  exact mul_le_mul_of_nonneg_left (covariantJetNormSq_operatorFieldComposition_sub_le_weighted
    hK (mul_nonneg hd (hL R hR)) (mul_nonneg hd (hJ R hR)) (hw A hA)
    hcomp hDiff h₁' hb h₂') (sq_nonneg _)

/-- A uniform estimate over an arbitrary parameter type. -/
abbrev HasUniformJetDifferenceBound {ι : Type*} (A : ι → MetricPathCoefficient g p q)
    (m : ℕ) (weight : ℝ → ℝ → ℝ → ℝ) : Prop :=
  DifferenceEstimate g m (fun b a d n => b * weight a d n) fun T U {_} hT hU hZ s C =>
    ∀ i, covariantJetNormSq g m (A i T hT hZ s - A i U hU hZ s) ≤ C

/-- A uniform bound is stable under taking two terms, adding them and
rescaling. The radius and the dependence on input differences are unchanged. -/
theorem HasUniformJetDifferenceBound.smul_add {ι : Type*} {A : ι → MetricPathCoefficient g p q}
    {m : ℕ} {weight : ℝ → ℝ → ℝ → ℝ} (h : HasUniformJetDifferenceBound A m weight)
    (a : ℝ) (i j : ι)
    (hF : ∀ (T : SmoothCcTensor g 0 2) {δ : ℝ}
      (hT : gFibreOpBound g (ccTensorBilinSymm g T) δ)
      (hZ : gFibreOpBound g (ccTensorBilinSymm g (0 : SmoothCcTensor g 0 2)) δ)
      (s : ℝ), F T hT hZ s = a • (A i T hT hZ s + A j T hT hZ s)) :
    F.HasJetDifferenceBound m (fun b x d n => b * weight x d n) := by
  obtain ⟨ρ, B, hρ, hB, hA⟩ := h
  refine ⟨ρ, fun R => 4 * a ^ 2 * B R, hρ,
    fun R hR => mul_nonneg (by positivity) (hB R hR), ?_⟩
  intro T U hT hU δ hδ_le hδ0 hδT hδU hδZ
    R A₀ D N hR hA₀ hD hN hT2 hU2 hT3 hU3 hTU hTn hUn hTUn s hs
  have hb := hA T U hT hU hδ_le hδ0 hδT hδU hδZ R A₀ D N hR hA₀ hD hN
    hT2 hU2 hT3 hU3 hTU hTn hUn hTUn hs
  rw [hF, hF, ← smul_sub, add_sub_add_comm, covariantJetNormSq_smul]
  refine (mul_le_mul_of_nonneg_left (covariantJetNormSq_add_le g m _ _) (sq_nonneg _)).trans ?_
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (add_le_add (hb i) (hb j)) (by norm_num)) (sq_nonneg _)).trans ?_
  exact le_of_eq (by ring)

/-- First-jet stability controlled by the second jet of the input difference. -/
abbrev HasFirstOrderDifferenceBound : Prop :=
  F.HasJetDifferenceBound 1 fun b A D N => b * ((1 + A + A ^ 2) ^ 4 * (D ^ 2 + N ^ 2))

/-- The estimate prior to interpolation and taking square roots. -/
abbrev HasSquaredDifferenceBound : Prop :=
  F.HasJetDifferenceBound 2 fun b A D N => b * (((1 + A) ^ 2 * (1 + A) ^ 2) * (D ^ 2 + N ^ 2))

/-- The difference estimate in terms of the third jets of the inputs. -/
abbrev HasThirdOrderDifferenceBound : Prop :=
  F.HasJetDifferenceBound 2 fun b A D N => (b * (1 + A) ^ 2 * (D + N)) ^ 2

/-- The tame estimate in which the fourth jets occur at most linearly
before squaring. -/
abbrev HasTameDifferenceBound : Prop :=
  ∃ ρ : ℝ, ∃ B0 B1 : ℝ → ℝ,
      0 < ρ ∧ (∀ R : ℝ, 0 ≤ R → 0 ≤ B0 R) ∧
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B1 R) ∧
      ∀ (T U : SmoothCcTensor g 0 2)
        (_hT : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin g T x u v =
            ccTensorBilin g T x v u)
        (_hU : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin g U x u v =
            ccTensorBilin g U x v u)
        {δ : ℝ} (_hδ_le : δ ≤ 1 / 3) (_hδ0 : 0 ≤ δ)
        (hδT : gFibreOpBound g
          (ccTensorBilinSymm g T) δ)
        (hδU : gFibreOpBound g
          (ccTensorBilinSymm g U) δ)
        (hδZ : gFibreOpBound g
          (ccTensorBilinSymm g
            (0 : SmoothCcTensor g 0 2)) δ)
        (R A A4 D2 D3 D4 N : ℝ),
        0 ≤ R → 0 ≤ A → 0 ≤ A4 → 0 ≤ D2 → 0 ≤ D3 → 0 ≤ D4 → 0 ≤ N →
        covariantJetNormSq g 2 T ≤ R ^ 2 →
        covariantJetNormSq g 2 U ≤ R ^ 2 →
        covariantJetNormSq g 3 T ≤ A ^ 2 →
        covariantJetNormSq g 3 U ≤ A ^ 2 →
        covariantJetNormSq g 4 T ≤ A4 ^ 2 →
        covariantJetNormSq g 4 U ≤ A4 ^ 2 →
        covariantJetNormSq g 2 (T - U) ≤ D2 ^ 2 →
        covariantJetNormSq g 3 (T - U) ≤ D3 ^ 2 →
        covariantJetNormSq g 4 (T - U) ≤ D4 ^ 2 →
        ‖ccTensorToHs g 2 (2 : ℝ) T‖ ≤ ρ →
        ‖ccTensorToHs g 2 (2 : ℝ) U‖ ≤ ρ →
        ‖ccTensorToHs g 2 (2 : ℝ) (T - U)‖ ≤ N →
        ∀ {s : ℝ}, s ∈ Set.Icc (0 : ℝ) 1 →
      covariantJetNormSq g 2 (F T hδT hδZ s - F U hδU hδZ s) ≤
        (B0 R * (1 + A) * (D4 + D3 + D2 + N) + B1 R * A4 * (D3 + N)) ^ 2

variable {F}

theorem HasSquaredDifferenceBound.thirdOrder (h : F.HasSquaredDifferenceBound) :
    F.HasThirdOrderDifferenceBound := by
  obtain ⟨ρ, B, hρ, hB, hb⟩ := h
  refine ⟨ρ, fun R => Real.sqrt (B R), hρ, fun _ _ => Real.sqrt_nonneg _, ?_⟩
  intro T U hT hU δ hδ_le hδ0 hδT hδU hδZ
    R A D3 N hR hA hD3 hN hT2 hU2 hT3 hU3 hTU3 hTn hUn hTUn s hs
  refine (hb T U hT hU hδ_le hδ0 hδT hδU hδZ
    R A D3 N hR hA hD3 hN hT2 hU2 hT3 hU3 hTU3 hTn hUn hTUn hs).trans ?_
  dsimp only
  rw [mul_pow, mul_pow, Real.sq_sqrt (hB R hR), mul_assoc (B R), sq ((1 + A) ^ 2)]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (sq_add_sq_le_sq_add_of_nonneg hD3 hN)
      (mul_nonneg (sq_nonneg _) (sq_nonneg _))) (hB R hR)

theorem HasSquaredDifferenceBound.tame (h : F.HasSquaredDifferenceBound) :
    F.HasTameDifferenceBound := by
  obtain ⟨ρ, B, hρ, hB, hb⟩ := h
  obtain ⟨C, hC, hinterp⟩ := covariantJetNormSq_three_interpolation g 2
  refine ⟨ρ, fun R => Real.sqrt (8 * B R), fun R => Real.sqrt (8 * B R) * C * R,
    hρ, fun _ _ => Real.sqrt_nonneg _,
    fun R hR => mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hC) hR, ?_⟩
  intro T U hT hU δ hδ_le hδ0 hδT hδU hδZ R A A4 D2 D3 D4 N
    hR hA hA4 hD2 hD3 hD4 hN hT2 hU2 _ _ hT4 hU4 _ hTU3 _ hTn hUn hTUn s hs
  let a := Real.sqrt (C * (R * A4))
  have ha : a ^ 2 = C * (R * A4) := Real.sq_sqrt (mul_nonneg hC (mul_nonneg hR hA4))
  have h := hb T U hT hU hδ_le hδ0 hδT hδU hδZ R a D3 N hR
    (Real.sqrt_nonneg _) hD3 hN hT2 hU2
    ((hinterp T R A4 hR hA4 hT2 hT4).trans_eq ha.symm)
    ((hinterp U R A4 hR hA4 hU2 hU4).trans_eq ha.symm) hTU3 hTn hUn hTUn hs
  exact h.trans (quartic_product_sum_le_interpolation_square (hB R hR) hC hR hA hA4
    hD2 hD3 hD4 hN ha)

end MetricPathCoefficient

end DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral
