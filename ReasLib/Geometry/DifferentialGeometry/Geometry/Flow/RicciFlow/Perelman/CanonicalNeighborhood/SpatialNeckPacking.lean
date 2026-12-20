/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.MeasureTheory.Measure.Haar.Packing
import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.NeckRegionBall
import ReasLib.Geometry.DifferentialGeometry.Geometry.Metric.Distance.Topology

set_option autoImplicit false
noncomputable section
open Set
open scoped Manifold ContDiff Topology ENNReal Bundle

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

private instance neckPackingSphereDimension : Fact (Module.finrank ℝ ThreeSpace = 2 + 1) :=
  ⟨by simp [ThreeSpace]⟩

/-- After scaling, the central slice has intrinsic Lipschitz constant at most two. -/
theorem central_sphere_edist_le_round
    {M : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M] [IsManifold I3 ∞ M]
    {g : SmoothRiemannianMetric I3 M} {eps : ℝ} {x : M}
    (nk : SpatialNeck g eps x) (p q : Sphere 2) :
    riemannianEDistOf (scaleMetric (metricScalarAt g x) nk.Q_pos g)
      (nk.map (p, 0)) (nk.map (q, 0)) ≤ ENNReal.ofReal 2 *
        riemannianEDistOf (roundMetric (E := ThreeSpace) (n := 2)) p q := by
  refine le_mul_edistOf _ (by norm_num) ENNReal.ofReal_ne_top ?_
  intro gamma hstart hend hgamma
  have hcyl : ContMDiffOn 𝓘(ℝ, ℝ) IC 1 (fun s => (gamma s, (0 : ℝ))) (Icc (0 : ℝ) 1) :=
    hgamma.prodMk contMDiffOn_const
  have hinside : ∀ s ∈ Icc (0 : ℝ) 1,
      (gamma s, (0 : ℝ)) ∈ univ ×ˢ Ioo (-eps⁻¹) eps⁻¹ := by
    intro s _
    exact ⟨mem_univ _, neg_lt_zero.mpr (inv_pos.mpr nk.eps_pos), inv_pos.mpr nk.eps_pos⟩
  have hcomp : ContMDiffOn 𝓘(ℝ, ℝ) I3 1
      ((nk.map : Cylinder → M) ∘ (fun s => (gamma s, (0 : ℝ)))) (Icc (0 : ℝ) 1) :=
    (nk.map.contMDiffOn_toFun.of_le (by simp)).comp hcyl (fun s hs => nk.domain (hinside s hs))
  have hdist := edistOf_le_metricPathELength
    (scaleMetric (metricScalarAt g x) nk.Q_pos g) (by norm_num : (0 : ℝ) ≤ 1) hcomp
  simp only [Function.comp_apply, hstart, hend] at hdist
  have hupper := (collar_pathELength_bounds nk.cylinder _ nk.map nk.comparison rfl
    nk.eps_pos.le (by linarith [nk.eps_small]) (by norm_num) nk.domain hcyl hinside).2
  have htrans := nk.cylinder.transverse_length_le 0 hgamma
  calc
    _ ≤ ENNReal.ofReal (Real.sqrt (1 + eps)) *
        (ENNReal.ofReal (Real.sqrt 2) *
          metricPathELength (roundMetric (E := ThreeSpace) (n := 2)) gamma 0 1) :=
      hdist.trans (hupper.trans (mul_le_mul' le_rfl htrans))
    _ ≤ _ := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _),
        ← Real.sqrt_mul (by linarith [nk.eps_pos] : 0 ≤ 1 + eps)]
      exact mul_le_mul' (ENNReal.ofReal_le_ofReal
        (Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith [nk.eps_small]⟩)) le_rfl

/-- The ambient chord on the unit sphere controls the scaled neck metric. -/
theorem central_sphere_edist_le_chord
    {M : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M] [IsManifold I3 ∞ M]
    {g : SmoothRiemannianMetric I3 M} {eps : ℝ} {x : M}
    (nk : SpatialNeck g eps x) (p q : Sphere 2) :
    riemannianEDistOf (scaleMetric (metricScalarAt g x) nk.Q_pos g)
      (nk.map (p, 0)) (nk.map (q, 0)) ≤ ENNReal.ofReal (Real.pi * dist p q) := by
  refine (central_sphere_edist_le_round nk p q).trans
    ((mul_le_mul' le_rfl (riemannianEDistOf_roundMetric_le_chord (n := 2) le_rfl p q)).trans ?_)
  rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
  change _ ≤ ENNReal.ofReal (Real.pi * dist (p : ThreeSpace) (q : ThreeSpace))
  rw [dist_eq_norm, ← mul_assoc, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]

/-- Uniform internal cover of all scaled central slices with a quadratic cardinal bound. -/
theorem exists_uniform_central_sphere_cover_card_le {eta : ℝ} (heta : 0 < eta) :
    ∃ A : Finset (Sphere 2), A.card ≤ ⌊2 + 6 * (4 * Real.pi / eta) ^ 2⌋₊ ∧
      ∀ {M : Type*} [TopologicalSpace M]
      [ChartedSpace ThreeSpace M] [IsManifold I3 ∞ M]
      {g : SmoothRiemannianMetric I3 M} {eps : ℝ} {x : M}
      (nk : SpatialNeck g eps x) (p : Sphere 2), ∃ q ∈ A,
        riemannianEDistOf (scaleMetric (metricScalarAt g x) nk.Q_pos g)
          (nk.map (p, 0)) (nk.map (q, 0)) < ENNReal.ofReal eta := by
  obtain ⟨A, hcard, hA⟩ := Metric.exists_finset_cover_sphere_three
    (by simp [ThreeSpace] : Module.finrank ℝ ThreeSpace = 3)
    0 (R := 1) zero_le_one (by positivity : 0 < eta / (4 * Real.pi))
  refine ⟨A, by simpa [one_div] using hcard, fun {_} _ _ _ {_} {_} {_} nk p => ?_⟩
  obtain ⟨q, hqA, hpq⟩ := hA p
  refine ⟨q, hqA, (central_sphere_edist_le_chord nk p q).trans_lt
    ((ENNReal.ofReal_lt_ofReal_iff heta).mpr ?_)⟩
  calc
    _ ≤ Real.pi * (2 * (eta / (4 * Real.pi))) := mul_le_mul_of_nonneg_left hpq Real.pi_pos.le
    _ = eta / 2 := by field_simp; ring
    _ < eta := half_lt_self heta

theorem exists_uniform_central_sphere_cover {eta : ℝ} (heta : 0 < eta) :
    ∃ A : Finset (Sphere 2), ∀ {M : Type*} [TopologicalSpace M]
      [ChartedSpace ThreeSpace M] [IsManifold I3 ∞ M]
      {g : SmoothRiemannianMetric I3 M} {eps : ℝ} {x : M}
      (nk : SpatialNeck g eps x) (p : Sphere 2), ∃ q ∈ A,
        riemannianEDistOf (scaleMetric (metricScalarAt g x) nk.Q_pos g)
          (nk.map (p, 0)) (nk.map (q, 0)) < ENNReal.ofReal eta := by
  obtain ⟨A, _, hA⟩ := exists_uniform_central_sphere_cover_card_le heta
  exact ⟨A, hA⟩

/-- The shell estimate counts arbitrary separated families directly, even if a
choice of points was made independently on each radial segment. -/
theorem card_le_of_separated_central_sphere {eta : ℝ} (heta : 0 < eta)
    {M : Type*} [MetricSpace M] [ChartedSpace ThreeSpace M] [IsManifold I3 ∞ M]
    {g : SmoothRiemannianMetric I3 M} {eps : ℝ} {x : M}
    (nk : SpatialNeck g eps x) (hmetric : ∀ y z : M, edist y z = riemannianEDistOf g y z)
    {ι : Type*} [Finite ι] (y : ι → M)
    (hy : ∀ i, y i ∈ nk.map '' (univ ×ˢ {(0 : ℝ)}))
    (hsep : Pairwise fun i j => eta ≤ Real.sqrt (metricScalarAt g x) * dist (y i) (y j)) :
    Nat.card ι ≤ ⌊2 + 6 * (2 * Real.pi / eta) ^ 2⌋₊ := by
  have hrep (i : ι) : ∃ p : Sphere 2, nk.map (p, 0) = y i := by
    obtain ⟨⟨p, t⟩, ⟨_, ht⟩, he⟩ := hy i
    have ht0 : t = 0 := ht
    subst t
    exact ⟨p, he⟩
  choose p hp using hrep
  have hdist : Pairwise fun i j => 2 * (eta / (2 * Real.pi)) ≤
      dist (p i : ThreeSpace) (p j : ThreeSpace) := by
    intro i j hij
    have h := central_sphere_edist_le_chord nk (p i) (p j)
    rw [edistOf_scale, ← hmetric, edist_dist, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _),
      hp i, hp j] at h
    have he := (hsep hij).trans ((ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h)
    change _ ≤ dist (p i) (p j)
    rw [show 2 * (eta / (2 * Real.pi)) = eta / Real.pi by field_simp]
    exact (div_le_iff₀' Real.pi_pos).mpr he
  have h := Metric.card_le_of_separated_sphere_three
    (by simp [ThreeSpace] : Module.finrank ℝ ThreeSpace = 3)
    (by positivity : 0 < eta / (2 * Real.pi)) zero_le_one hdist
    (c := 0) (fun i => Metric.mem_sphere.mp (p i).property)
  simpa [one_div] using h

theorem exists_uniform_central_sphere_packing_bound {eta : ℝ} (heta : 0 < eta) :
    ∃ N : ℕ, ∀ {M : Type*} [MetricSpace M] [ChartedSpace ThreeSpace M] [IsManifold I3 ∞ M]
      {g : SmoothRiemannianMetric I3 M} {eps : ℝ} {x : M}
      (nk : SpatialNeck g eps x),
      (∀ y z : M, edist y z = riemannianEDistOf g y z) →
      ∀ S : Finset M, (S : Set M) ⊆ nk.map '' (univ ×ˢ {(0 : ℝ)}) →
        (S : Set M).Pairwise (fun y z => eta ≤ Real.sqrt (metricScalarAt g x) * dist y z) →
        S.card ≤ N := by
  refine ⟨⌊2 + 6 * (2 * Real.pi / eta) ^ 2⌋₊, fun {_} _ _ _ {_} {_} {_} nk hmetric S hS hsep => ?_⟩
  simpa using card_le_of_separated_central_sphere heta nk hmetric
    (fun y : S => y.val) (fun i => hS i.property) hsep.subtype

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
