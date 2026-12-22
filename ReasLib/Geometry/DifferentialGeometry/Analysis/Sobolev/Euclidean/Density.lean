/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Analysis.Calculus.ContDiff.Support
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.Euclidean.ZeroExtension
import ReasLib.MeasureTheory.Function.LpSeminorm.Affine
import ReasLib.Geometry.DifferentialGeometry.External.DeGiorgi.SobolevSpace.Approximation
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.Euclidean.WeakDerivative.Closedness
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.Tools.FrechetKolmogorov
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.Euclidean.Embedding.Rellich.Basic
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.Tools.Mollification.Kernel
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.Euclidean.Mollification.WeakDerivative

noncomputable section

open MeasureTheory Set Filter Topology Metric Function
open scoped ENNReal NNReal Convolution Pointwise

namespace DifferentialGeometry
namespace Analysis
namespace Sobolev
namespace Euclidean

variable {d : ℕ} [NeZero d]

local notation "E" => EuclideanSpace ℝ (Fin d)

omit [NeZero d] in
theorem tsupport_convolution_subset_thickening
    {f η : E → ℝ} {δ : ℝ}
    (hη_support : Function.support η ⊆ Metric.closedBall (0 : E) δ) :
    tsupport (f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] η) ⊆
      Metric.cthickening δ (tsupport f) := by
  classical
  have hsupp_convergence :
      Function.support (f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] η) ⊆
        Function.support f + Function.support η :=
    support_convolution_subset (L := ContinuousLinearMap.lsmul ℝ ℝ) (μ := volume)
  have hsupp_f : Function.support f ⊆ tsupport f := subset_tsupport f
  have hsum_subset :
      Function.support f + Function.support η ⊆
        tsupport f + Metric.closedBall (0 : E) δ :=
    Set.add_subset_add hsupp_f hη_support
  have hadd_subset :
      tsupport f + Metric.closedBall (0 : E) δ ⊆
        Metric.cthickening δ (tsupport f) := by
    intro x hx
    rcases Set.mem_add.mp hx with ⟨a, ha, b, hb, rfl⟩
    refine Metric.mem_cthickening_of_dist_le (x := a + b) (y := a) (δ := δ)
      (tsupport f) ha ?_
    rw [Metric.mem_closedBall, dist_zero_right] at hb
    rw [dist_eq_norm]
    have heq : a + b - a = b := by abel
    rw [heq]
    exact hb
  have hclosed : IsClosed (Metric.cthickening δ (tsupport f)) :=
    Metric.isClosed_cthickening
  exact closure_minimal (hsupp_convergence.trans (hsum_subset.trans hadd_subset)) hclosed

omit [NeZero d] in
theorem tsupport_convolution_mollifierEps_subset_thickening
    {f : E → ℝ}
    {ε : ℝ} (hε : 0 < ε) :
    tsupport (f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] mollifierEps (d := d) hε) ⊆
      Metric.cthickening ε (tsupport f) :=
  tsupport_convolution_subset_thickening
    (mollifierEps_support_subset_closedBall_eps hε)

omit [NeZero d] in
theorem contDiff_convolution_mollifierEps
    {u : E → ℝ} (hu_local : LocallyIntegrable u volume)
    {ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ (⊤ : ℕ∞)
      (u ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] mollifierEps (d := d) hε) := by
  have h1 : HasCompactSupport (mollifierEps (d := d) hε) :=
    mollifierEps_compactSupport hε
  exact h1.contDiff_convolution_right (L := ContinuousLinearMap.lsmul ℝ ℝ) hu_local
    (mollifierEps_smooth hε)

omit [NeZero d] in
theorem hasCompactSupport_convolution_mollifierEps
    {u : E → ℝ} (hu_compact : HasCompactSupport u)
    {ε : ℝ} (hε : 0 < ε) :
    HasCompactSupport
      (u ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] mollifierEps (d := d) hε) := by
  classical
  have h_support_subset :
      tsupport (u ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] mollifierEps (d := d) hε) ⊆
        Metric.cthickening ε (tsupport u) :=
    tsupport_convolution_subset_thickening
      (mollifierEps_support_subset_closedBall_eps hε)
  refine HasCompactSupport.intro' (K := Metric.cthickening ε (tsupport u))
    (hu_compact.isCompact.cthickening (r := ε))
    Metric.isClosed_cthickening
    ?_
  intro x hx
  by_contra h_nonzero
  exact hx (h_support_subset (subset_tsupport _ (Function.mem_support.mpr h_nonzero)))

omit [NeZero d] in
theorem tsupport_convolution_mollifierEps_subset_of_small
    {Ω : Set E}
    {u : E → ℝ}
    {δ : ℝ} (hδ : 0 < δ)
    (hδ_subset : Metric.cthickening δ (tsupport u) ⊆ Ω) :
    tsupport (u ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
      mollifierEps (d := d) hδ) ⊆ Ω :=
  (tsupport_convolution_mollifierEps_subset_thickening (d := d) hδ).trans hδ_subset

omit [NeZero d] in
theorem exists_smooth_cutoff_with_neighborhood
    {K Ω : Set E} (hK : IsCompact K) (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω) :
    ∃ (δ : ℝ) (η : E → ℝ),
      0 < δ ∧
      Metric.cthickening δ K ⊆ Ω ∧
      ContDiff ℝ (⊤ : ℕ∞) η ∧
      HasCompactSupport η ∧
      Set.range η ⊆ Set.Icc (0 : ℝ) 1 ∧
      (∀ x ∈ Metric.cthickening δ K, η x = 1) ∧
      tsupport η ⊆ Ω := by
  obtain ⟨δ, hδ_pos, hδΩ⟩ := hK.exists_cthickening_subset_open hΩ hKΩ
  have hδ_half_pos : 0 < δ / 2 := by linarith
  have hδ_half_lt : δ / 2 < δ := by linarith
  have hcthick_half_subset : Metric.cthickening (δ / 2) K ⊆ Ω := by
    refine subset_trans ?_ hδΩ
    exact Metric.cthickening_mono (by linarith) K
  have h_subset : Metric.cthickening (δ / 2) K ⊆ Metric.thickening δ K :=
    Metric.cthickening_subset_thickening' hδ_pos hδ_half_lt K
  rcases exists_contMDiff_support_eq_eq_one_iff
      (I := modelWithCornersSelf ℝ E) (s := Metric.thickening δ K)
      (t := Metric.cthickening (δ / 2) K)
      isOpen_thickening Metric.isClosed_cthickening
      h_subset with
    ⟨η, hη_smooth, hη_range, hη_support, hη_one_iff⟩
  refine ⟨δ / 2, η, hδ_half_pos, hcthick_half_subset,
    contMDiff_iff_contDiff.mp hη_smooth, ?_, hη_range, ?_, ?_⟩
  · refine HasCompactSupport.intro' (K := Metric.cthickening δ K)
      (hK.cthickening (r := δ)) Metric.isClosed_cthickening ?_
    intro x hx
    have hxt : x ∉ tsupport η := by
      intro hxt
      have hx_closure : x ∈ closure (Metric.thickening δ K) := by
        rw [tsupport, hη_support] at hxt
        exact hxt
      exact hx ((Metric.closure_thickening_subset_cthickening δ K) hx_closure)
    exact image_eq_zero_of_notMem_tsupport hxt
  · intro x hx
    exact (hη_one_iff x).1 hx
  · rw [tsupport, hη_support]
    exact (Metric.closure_thickening_subset_cthickening δ K).trans hδΩ

omit [NeZero d] in
/-- Localize a smooth coefficient near a compact set without changing any
derivative there. The extended function is compactly supported in the open set. -/
theorem exists_smooth_extension_on_cthickening
    {K Ω : Set E} (hK : IsCompact K) (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω)
    {f : E → ℝ} (hf : ContDiffOn ℝ (⊤ : ℕ∞) f Ω) :
    ∃ (δ : ℝ) (F : E → ℝ), 0 < δ ∧ Metric.cthickening δ K ⊆ Ω ∧
      ContDiff ℝ (⊤ : ℕ∞) F ∧ HasCompactSupport F ∧ tsupport F ⊆ Ω ∧
      EqOn F f (Metric.cthickening δ K) := by
  obtain ⟨δ, χ, hδ, hd, hχ, hc, _, he, hs⟩ := exists_smooth_cutoff_with_neighborhood hK hΩ hKΩ
  have ht := (tsupport_mul_subset_left (f := χ) (g := f)).trans hs
  exact ⟨δ, fun x => χ x * f x, hδ, hd,
    (hχ.contDiffOn.mul hf).contDiff_of_tsupport_subset hΩ ht, hc.mul_right, ht,
    fun x hx => (congrArg (· * f x) (he x hx)).trans (one_mul _)⟩

omit [NeZero d] in
theorem fderiv_cutoff_apply_zero_on_cthickening
    {K : Set E} {δ : ℝ} (hδ : 0 < δ)
    {η : E → ℝ}
    (hη_one : ∀ x ∈ Metric.cthickening δ K, η x = 1)
    {x : E} (hx : x ∈ K) (i : Fin d) :
    (fderiv ℝ η x) (EuclideanSpace.single i 1) = 0 := by
  have hη_eq : η =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
    refine Filter.mem_of_superset (Metric.ball_mem_nhds x (by linarith : 0 < δ / 2)) ?_
    intro y hy
    rw [Metric.mem_ball] at hy
    have hy_closed : y ∈ Metric.closedBall x (δ / 2) := by
      rw [Metric.mem_closedBall]
      exact le_of_lt hy
    have hy_cthick_half : y ∈ Metric.cthickening (δ / 2) K :=
      Metric.closedBall_subset_cthickening hx (δ / 2) hy_closed
    have hy_cthick : y ∈ Metric.cthickening δ K :=
      Metric.cthickening_mono (by linarith : δ / 2 ≤ δ) K hy_cthick_half
    exact hη_one y hy_cthick
  rw [Filter.EventuallyEq.fderiv_eq hη_eq]
  simp

omit [NeZero d] in
theorem convolution_fderiv_eq_convolution_indicator_chosenWeakPartial
    {p : ℝ≥0∞} (hp : 1 ≤ p) {Ω : Set E} (hΩ_open : IsOpen Ω)
    {u : E → ℝ} (hu_W : DeGiorgi.MemW1p p u Ω)
    (hu_support : tsupport u ⊆ Ω)
    {φ : E → ℝ} (hφ_smooth : ContDiff ℝ (⊤ : ℕ∞) φ) (hφ_compact : HasCompactSupport φ)
    (i : Fin d) (x : E) :
    ((fun y => (fderiv ℝ φ y) (EuclideanSpace.single i 1))
      ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u) x =
      (φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
        Ω.indicator (chosenWeakPartialOrZero p i u Ω)) x :=
  convolution_fderiv_eq_convolution_weakPartial_univ
    (hasWeakPartialDeriv_indicator_chosenWeakPartial_univ
      (d := d) hp hΩ_open hu_W hu_support i)
    hφ_smooth hφ_compact x

noncomputable def iteratedZeroExtension (p : ℝ≥0∞) (Ω K : Set E) :
    ∀ (j : ℕ), (Fin j → Fin d) → (E → ℝ) → (E → ℝ)
  | 0,     _, u => u
  | j + 1, β, u =>
      iteratedZeroExtension p Ω K j (fun i : Fin j => β i.succ)
        (K.indicator (chosenWeakPartialOrZero p (β 0) u Ω))

omit [NeZero d] in
@[simp] lemma iteratedZeroExtension_zero
    (p : ℝ≥0∞) (Ω K : Set E) (β : Fin 0 → Fin d) (u : E → ℝ) :
    iteratedZeroExtension (d := d) p Ω K 0 β u = u := rfl

omit [NeZero d] in
lemma iteratedZeroExtension_succ
    (p : ℝ≥0∞) (Ω K : Set E) (j : ℕ) (β : Fin (j + 1) → Fin d) (u : E → ℝ) :
    iteratedZeroExtension (d := d) p Ω K (j + 1) β u =
      iteratedZeroExtension p Ω K j (fun i : Fin j => β i.succ)
        (K.indicator (chosenWeakPartialOrZero p (β 0) u Ω)) := rfl

omit [NeZero d] in
private lemma tsupport_indicator_chosenWeakPartial_subset
    {p : ℝ≥0∞} {Ω K : Set E} (hK_closed : IsClosed K)
    (v : E → ℝ) (i : Fin d) :
    tsupport (K.indicator (chosenWeakPartialOrZero p i v Ω)) ⊆ K := by
  classical
  have hsupp_subset :
      Function.support (K.indicator (chosenWeakPartialOrZero p i v Ω)) ⊆ K := by
    intro x hx
    by_contra hxK
    have h0 : K.indicator (chosenWeakPartialOrZero p i v Ω) x = 0 :=
      Set.indicator_of_notMem hxK _
    exact hx h0
  exact (closure_minimal hsupp_subset hK_closed)

omit [NeZero d] in
theorem tsupport_iteratedZeroExtension_subset
    {p : ℝ≥0∞} {Ω K : Set E} (hK_closed : IsClosed K)
    {u : E → ℝ} (hu_support : tsupport u ⊆ K)
    (j : ℕ) (β : Fin j → Fin d) :
    tsupport (iteratedZeroExtension (d := d) p Ω K j β u) ⊆ K := by
  induction j generalizing u with
  | zero =>
      simpa [iteratedZeroExtension_zero] using hu_support
  | succ j ih =>
      rw [iteratedZeroExtension_succ]
      refine ih ?_ (fun i : Fin j => β i.succ)
      exact tsupport_indicator_chosenWeakPartial_subset (d := d) hK_closed _ _

omit [NeZero d] in
theorem hasCompactSupport_iteratedZeroExtension
    {p : ℝ≥0∞} {Ω K : Set E} (hK_compact : IsCompact K) (hK_closed : IsClosed K)
    {u : E → ℝ} (hu_support : tsupport u ⊆ K)
    (j : ℕ) (β : Fin j → Fin d) :
    HasCompactSupport (iteratedZeroExtension (d := d) p Ω K j β u) :=
  hK_compact.of_isClosed_subset (isClosed_tsupport _)
    (tsupport_iteratedZeroExtension_subset (d := d) hK_closed hu_support j β)

omit [NeZero d] in
private theorem indicator_chosenWeakPartial_ae_eq
    {p : ℝ≥0∞} (hp : 1 ≤ p) {Ω K : Set E}
    (hΩ_open : IsOpen Ω) (hK_closed : IsClosed K)
    {v : E → ℝ} (hv_W : DeGiorgi.MemW1p p v Ω) (hv_support : tsupport v ⊆ K)
    (i : Fin d) :
    K.indicator (chosenWeakPartialOrZero p i v Ω)
      =ᵐ[volume.restrict Ω] chosenWeakPartialOrZero p i v Ω := by
  classical
  have h_zero_off : chosenWeakPartialOrZero p i v Ω
      =ᵐ[volume.restrict (Ω \ tsupport v)] (fun _ : E => (0 : ℝ)) :=
    chosenWeakPartialOrZero_ae_zero_on_sdiff_tsupport (d := d) hp hΩ_open hv_W i
  have hΩ_eq_union : Ω = (Ω ∩ K) ∪ (Ω \ K) := by
    ext x
    constructor
    · intro hx
      by_cases hxK : x ∈ K
      · left; exact ⟨hx, hxK⟩
      · right; exact ⟨hx, hxK⟩
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
  have h_on_K : K.indicator (chosenWeakPartialOrZero p i v Ω)
      =ᵐ[volume.restrict (Ω ∩ K)] chosenWeakPartialOrZero p i v Ω := by
    refine (ae_restrict_iff' (hΩ_open.measurableSet.inter hK_closed.measurableSet)).mpr ?_
    refine Filter.Eventually.of_forall ?_
    intro x hx
    rw [Set.indicator_of_mem hx.2]
  have hKc_meas : MeasurableSet (Ω \ K) :=
    hΩ_open.measurableSet.diff hK_closed.measurableSet
  have hsubset : (Ω \ K) ⊆ (Ω \ tsupport v) := by
    intro x hx
    refine ⟨hx.1, ?_⟩
    intro hxv
    exact hx.2 (hv_support hxv)
  have h_zero_off' : chosenWeakPartialOrZero p i v Ω
      =ᵐ[volume.restrict (Ω \ K)] (fun _ : E => (0 : ℝ)) := by
    have h := h_zero_off
    rw [Filter.EventuallyEq] at h ⊢
    have h_mono := ae_mono (Measure.restrict_mono_set volume hsubset) h
    exact h_mono
  have h_off_K : K.indicator (chosenWeakPartialOrZero p i v Ω)
      =ᵐ[volume.restrict (Ω \ K)] chosenWeakPartialOrZero p i v Ω := by
    have h_lhs_zero : K.indicator (chosenWeakPartialOrZero p i v Ω)
        =ᵐ[volume.restrict (Ω \ K)] (fun _ : E => (0 : ℝ)) := by
      refine (ae_restrict_iff' hKc_meas).mpr ?_
      refine Filter.Eventually.of_forall ?_
      intro x hx
      rw [Set.indicator_of_notMem hx.2]
    exact h_lhs_zero.trans h_zero_off'.symm
  rw [show volume.restrict Ω = volume.restrict ((Ω ∩ K) ∪ (Ω \ K)) by
    rw [← hΩ_eq_union]]
  exact (ae_restrict_union_iff (s := Ω ∩ K) (t := Ω \ K)
    (μ := (volume : Measure E))
    (p := fun x => K.indicator (chosenWeakPartialOrZero p i v Ω) x =
      chosenWeakPartialOrZero p i v Ω x)).mpr ⟨h_on_K, h_off_K⟩

omit [NeZero d] in
theorem iteratedZeroExtension_memWkp_and_ae
    {p : ℝ≥0∞} (hp : 1 ≤ p) {Ω K : Set E}
    (hΩ_open : IsOpen Ω) (hK_closed : IsClosed K) :
    ∀ (j k : ℕ), j ≤ k → ∀ (β : Fin j → Fin d) {u : E → ℝ},
      MemWkp (d := d) k p u Ω → tsupport u ⊆ K →
      MemWkp (d := d) (k - j) p (iteratedZeroExtension (d := d) p Ω K j β u) Ω ∧
      iteratedZeroExtension (d := d) p Ω K j β u
        =ᵐ[volume.restrict Ω] iterWeakPartial (d := d) p j β u Ω := by
  intro j
  induction j with
  | zero =>
      intro k _ β u hu_W _
      refine ⟨?_, ?_⟩
      · simpa [iteratedZeroExtension_zero, Nat.sub_zero] using hu_W
      · simp [iteratedZeroExtension_zero, iterWeakPartial_zero]
  | succ j ih =>
      intro k hjk β u hu_W hu_support
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := by
        cases k with
        | zero => exact absurd hjk (by simp)
        | succ k' => exact ⟨k', rfl⟩
      have hjk' : j ≤ k' := Nat.succ_le_succ_iff.mp hjk
      have h_chosen_mem : MemWkp (d := d) k' p (chosenWeakPartialOrZero p (β 0) u Ω) Ω :=
        hu_W.chosenWeakPartial_mem (β 0)
      have hu_W1p : DeGiorgi.MemW1p p u Ω := hu_W.memW1p
      have h_ind_ae : K.indicator (chosenWeakPartialOrZero p (β 0) u Ω)
          =ᵐ[volume.restrict Ω] chosenWeakPartialOrZero p (β 0) u Ω :=
        indicator_chosenWeakPartial_ae_eq (d := d) hp hΩ_open hK_closed hu_W1p hu_support (β 0)
      have h_ind_mem :
          MemWkp (d := d) k' p (K.indicator (chosenWeakPartialOrZero p (β 0) u Ω)) Ω :=
        (MemWkp_congr_ae (d := d) hp hΩ_open h_ind_ae).mpr h_chosen_mem
      have h_ind_support :
          tsupport (K.indicator (chosenWeakPartialOrZero p (β 0) u Ω)) ⊆ K :=
        tsupport_indicator_chosenWeakPartial_subset (d := d) hK_closed _ _
      obtain ⟨h_iter_mem, h_iter_ae⟩ :=
        ih k' hjk' (fun i : Fin j => β i.succ) h_ind_mem h_ind_support
      rw [iteratedZeroExtension_succ]
      refine ⟨?_, ?_⟩
      · have hsub : (k' + 1) - (j + 1) = k' - j := Nat.succ_sub_succ_eq_sub k' j
        rw [hsub]
        exact h_iter_mem
      · have h_iter_succ : iterWeakPartial (d := d) p (j + 1) β u Ω =
            iterWeakPartial (d := d) p j (fun i : Fin j => β i.succ)
              (chosenWeakPartialOrZero p (β 0) u Ω) Ω :=
          iterWeakPartial_succ p j β u Ω
        rw [h_iter_succ]
        have h_iter_congr : iterWeakPartial (d := d) p j (fun i : Fin j => β i.succ)
              (K.indicator (chosenWeakPartialOrZero p (β 0) u Ω)) Ω
            =ᵐ[volume.restrict Ω]
            iterWeakPartial (d := d) p j (fun i : Fin j => β i.succ)
              (chosenWeakPartialOrZero p (β 0) u Ω) Ω :=
          iterWeakPartial_ae_congr (d := d) hp hΩ_open j _ h_ind_ae
        exact h_iter_ae.trans h_iter_congr

omit [NeZero d] in
theorem iteratedZeroExtension_memWkp
    {p : ℝ≥0∞} (hp : 1 ≤ p) {Ω K : Set E}
    (hΩ_open : IsOpen Ω) (hK_closed : IsClosed K)
    (j k : ℕ) (hjk : j ≤ k) (β : Fin j → Fin d)
    {u : E → ℝ} (hu_W : MemWkp (d := d) k p u Ω) (hu_support : tsupport u ⊆ K) :
    MemWkp (d := d) (k - j) p (iteratedZeroExtension (d := d) p Ω K j β u) Ω :=
  (iteratedZeroExtension_memWkp_and_ae (d := d) hp hΩ_open hK_closed
    j k hjk β hu_W hu_support).1

omit [NeZero d] in
theorem iteratedZeroExtension_ae_eq_iterWeakPartial
    {p : ℝ≥0∞} (hp : 1 ≤ p) {Ω K : Set E}
    (hΩ_open : IsOpen Ω) (hK_closed : IsClosed K)
    (j k : ℕ) (hjk : j ≤ k) (β : Fin j → Fin d)
    {u : E → ℝ} (hu_W : MemWkp (d := d) k p u Ω) (hu_support : tsupport u ⊆ K) :
    iteratedZeroExtension (d := d) p Ω K j β u
      =ᵐ[volume.restrict Ω] iterWeakPartial (d := d) p j β u Ω :=
  (iteratedZeroExtension_memWkp_and_ae (d := d) hp hΩ_open hK_closed
    j k hjk β hu_W hu_support).2

omit [NeZero d] in
lemma iteratedZeroExtension_one
    (p : ℝ≥0∞) (Ω K : Set E) (i : Fin d) (u : E → ℝ) :
    iteratedZeroExtension (d := d) p Ω K 1 (fun _ : Fin 1 => i) u =
      K.indicator (chosenWeakPartialOrZero p i u Ω) := by
  rw [iteratedZeroExtension_succ]
  simp [iteratedZeroExtension_zero]

noncomputable def iterClassicalPartial :
    ∀ (j : ℕ), (Fin j → Fin d) → (E → ℝ) → (E → ℝ)
  | 0,     _, f => f
  | j + 1, β, f =>
      iterClassicalPartial j (fun i : Fin j => β i.succ)
        (fun x => (fderiv ℝ f x) (EuclideanSpace.single (β 0) 1))

omit [NeZero d] in
@[simp] lemma iterClassicalPartial_zero (β : Fin 0 → Fin d) (f : E → ℝ) :
    iterClassicalPartial (d := d) 0 β f = f := rfl

omit [NeZero d] in
lemma iterClassicalPartial_succ
    (j : ℕ) (β : Fin (j + 1) → Fin d) (f : E → ℝ) :
    iterClassicalPartial (d := d) (j + 1) β f =
      iterClassicalPartial j (fun i : Fin j => β i.succ)
        (fun x => (fderiv ℝ f x) (EuclideanSpace.single (β 0) 1)) := rfl

omit [NeZero d] in
/-- Differentiate in the final direction after taking the preceding partials. -/
theorem iterClassicalPartial_succ_last (j : ℕ) (β : Fin (j + 1) → Fin d) (f : E → ℝ) :
    iterClassicalPartial (j + 1) β f = fun x =>
      fderiv ℝ (iterClassicalPartial j (Fin.init β) f) x
        (EuclideanSpace.single (β (Fin.last j)) 1) := by
  induction j generalizing f with
  | zero => rfl
  | succ j ih =>
    rw [iterClassicalPartial_succ, ih, iterClassicalPartial_succ]
    rfl

omit [NeZero d] in
theorem contDiffOn_iterClassicalPartial {Ω : Set E} (hΩ : IsOpen Ω)
    {j : ℕ} (β : Fin j → Fin d) {f : E → ℝ}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f Ω) :
    ContDiffOn ℝ (⊤ : ℕ∞) (iterClassicalPartial j β f) Ω := by
  induction j generalizing f with
  | zero => exact hf
  | succ j ih =>
    rw [iterClassicalPartial_succ]
    exact ih _ (((contDiffOn_infty_iff_fderiv_of_isOpen hΩ).mp hf).2.clm_apply contDiffOn_const)

omit [NeZero d] in
theorem iterClassicalPartial_bounded_on_compact {Ω K : Set E} (hΩ : IsOpen Ω)
    {j : ℕ} (β : Fin j → Fin d) {f : E → ℝ} (hf : ContDiffOn ℝ (⊤ : ℕ∞) f Ω)
    (hc : IsCompact K) (hs : K ⊆ Ω) :
    ∃ C : ℝ, ∀ y ∈ K, |iterClassicalPartial j β f y| ≤ C :=
  hc.exists_bound_of_continuousOn ((contDiffOn_iterClassicalPartial hΩ β hf).continuousOn.mono hs)

omit [NeZero d] in
theorem contDiff_iterClassicalPartial :
    ∀ (j : ℕ) (β : Fin j → Fin d) {f : E → ℝ},
      ContDiff ℝ (⊤ : ℕ∞) f →
      ContDiff ℝ (⊤ : ℕ∞) (iterClassicalPartial (d := d) j β f) := by
  intro j β f hf
  exact contDiffOn_univ.mp (contDiffOn_iterClassicalPartial isOpen_univ β hf.contDiffOn)

omit [NeZero d] in
theorem hasCompactSupport_iterClassicalPartial :
    ∀ (j : ℕ) (β : Fin j → Fin d) {f : E → ℝ},
      HasCompactSupport f →
      HasCompactSupport (iterClassicalPartial (d := d) j β f) := by
  intro j
  induction j with
  | zero =>
      intro β f hf_compact
      simpa [iterClassicalPartial_zero] using hf_compact
  | succ j ih =>
      intro β f hf_compact
      rw [iterClassicalPartial_succ]
      refine ih (fun i : Fin j => β i.succ) ?_
      exact hf_compact.fderiv_apply (𝕜 := ℝ) (EuclideanSpace.single (β 0) 1)

omit [NeZero d] in
private theorem fderiv_convolution_eq_convolution_weakPartial_indicator
    {p : ℝ≥0∞} (hp : 1 ≤ p) {Ω : Set E} (hΩ_open : IsOpen Ω)
    {u : E → ℝ} (hu_W : DeGiorgi.MemW1p p u Ω)
    (hu_support : tsupport u ⊆ Ω)
    {η : E → ℝ} (hη_smooth : ContDiff ℝ (⊤ : ℕ∞) η)
    (hη_compact : HasCompactSupport η) (i : Fin d) (x : E) :
    (fderiv ℝ (u ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] η) x)
        (EuclideanSpace.single i 1) =
      (Ω.indicator (chosenWeakPartialOrZero p i u Ω)
          ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] η) x := by
  classical
  have hu_local : LocallyIntegrable u volume := by
    have h_aemeas : AEStronglyMeasurable u volume := by
      have h1 : AEStronglyMeasurable u (volume.restrict Ω) :=
        hu_W.1.aestronglyMeasurable
      have h_zero_off : ∀ x : E, x ∉ Ω → u x = 0 := fun x hx =>
        DeGiorgi.zero_outside_of_tsupport_subset (Ω := Ω) hu_support hx
      have h_ae : u =ᵐ[volume] Ω.indicator u := by
        refine Filter.Eventually.of_forall ?_
        intro x
        by_cases hx : x ∈ Ω
        · rw [Set.indicator_of_mem hx]
        · rw [Set.indicator_of_notMem hx, h_zero_off x hx]
      have hΩ_meas : MeasurableSet Ω := hΩ_open.measurableSet
      have h_ind : AEStronglyMeasurable (Ω.indicator u) volume :=
        (aestronglyMeasurable_indicator_iff (μ := volume) hΩ_meas).mpr h1
      exact h_ind.congr h_ae.symm
    have h_uLp : MemLp u p volume := by
      rw [show u = Ω.indicator u from ?_]
      · rw [memLp_indicator_iff_restrict hΩ_open.measurableSet.nullMeasurableSet]
        exact hu_W.1
      · funext x
        by_cases hx : x ∈ Ω
        · rw [Set.indicator_of_mem hx]
        · rw [Set.indicator_of_notMem hx,
            DeGiorgi.zero_outside_of_tsupport_subset (Ω := Ω) hu_support hx]
    exact h_uLp.locallyIntegrable hp
  have hη_C1 : ContDiff ℝ 1 η := hη_smooth.of_le (by norm_cast)
  have hderiv : HasFDerivAt
      (u ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] η)
      ((u ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).precompR E, volume] fderiv ℝ η) x) x :=
    hη_compact.hasFDerivAt_convolution_right (L := ContinuousLinearMap.lsmul ℝ ℝ)
      hu_local hη_C1 x
  have hpartial :
      (fderiv ℝ (u ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] η) x)
          (EuclideanSpace.single i 1) =
        (u ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
          (fun y => (fderiv ℝ η y) (EuclideanSpace.single i 1))) x := by
    rw [hderiv.fderiv]
    exact convolution_precompR_apply (𝕜 := ℝ) (L := ContinuousLinearMap.lsmul ℝ ℝ)
      hu_local (hη_compact.fderiv ℝ) (hη_smooth.continuous_fderiv (by simp)) x
        (EuclideanSpace.single i 1)
  rw [hpartial]
  set dη : E → ℝ := fun y => (fderiv ℝ η y) (EuclideanSpace.single i 1) with hdη_def
  have hdη_smooth : ContDiff ℝ (⊤ : ℕ∞) dη :=
    (hη_smooth.fderiv_right (m := (⊤ : ℕ∞))
        (by simp : ((⊤ : ℕ∞) : WithTop ℕ∞) + 1 ≤ ((⊤ : ℕ∞) : WithTop ℕ∞))).clm_apply
      contDiff_const
  have hdη_compact : HasCompactSupport dη :=
    hη_compact.fderiv_apply (𝕜 := ℝ) (EuclideanSpace.single i 1)
  have hcomm1 :
      (u ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] dη) x =
        (dη ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u) x := by
    rw [convolution_lsmul, convolution_lsmul_swap]
    refine integral_congr_ae ?_
    filter_upwards with t
    rw [smul_eq_mul, smul_eq_mul, mul_comm]
  rw [hcomm1]
  have hexisting :
      ((fun y => (fderiv ℝ η y) (EuclideanSpace.single i 1))
          ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u) x =
        (η ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
          Ω.indicator (chosenWeakPartialOrZero p i u Ω)) x :=
    convolution_fderiv_eq_convolution_indicator_chosenWeakPartial
      (d := d) hp hΩ_open hu_W hu_support hη_smooth hη_compact i x
  rw [hexisting]
  rw [convolution_lsmul, convolution_lsmul_swap]
  refine integral_congr_ae ?_
  filter_upwards with t
  rw [smul_eq_mul, smul_eq_mul, mul_comm]

omit [NeZero d] in
private lemma convolution_lsmul_ae_eq
    {f g η : E → ℝ} (hfg : f =ᵐ[(volume : Measure E)] g) (x : E) :
    (f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] η) x =
      (g ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] η) x := by
  classical
  rw [convolution_lsmul, convolution_lsmul]
  refine integral_congr_ae ?_
  filter_upwards [hfg] with t ht
  rw [ht]

omit [NeZero d] in
private lemma K_indicator_ae_eq_Ω_indicator
    {p : ℝ≥0∞} (hp : 1 ≤ p) {Ω K : Set E}
    (hΩ_open : IsOpen Ω) (hK_closed : IsClosed K) (hKΩ : K ⊆ Ω)
    {u : E → ℝ} (hu_W : DeGiorgi.MemW1p p u Ω) (hu_support : tsupport u ⊆ K)
    (i : Fin d) :
    K.indicator (chosenWeakPartialOrZero p i u Ω)
      =ᵐ[(volume : Measure E)] Ω.indicator (chosenWeakPartialOrZero p i u Ω) := by
  classical
  have hΩ_meas : MeasurableSet Ω := hΩ_open.measurableSet
  have hK_meas : MeasurableSet K := hK_closed.measurableSet
  have hKc_meas : MeasurableSet (Ω \ K) := hΩ_meas.diff hK_meas
  have h_zero_off : chosenWeakPartialOrZero p i u Ω
      =ᵐ[volume.restrict (Ω \ tsupport u)] (fun _ : E => (0 : ℝ)) :=
    chosenWeakPartialOrZero_ae_zero_on_sdiff_tsupport (d := d) hp hΩ_open hu_W i
  have hsubset : (Ω \ K) ⊆ (Ω \ tsupport u) := fun x hx =>
    ⟨hx.1, fun hxv => hx.2 (hu_support hxv)⟩
  have h_zero_on_diff : chosenWeakPartialOrZero p i u Ω
      =ᵐ[volume.restrict (Ω \ K)] (fun _ : E => (0 : ℝ)) :=
    ae_mono (Measure.restrict_mono_set volume hsubset) h_zero_off
  have h_on_K : K.indicator (chosenWeakPartialOrZero p i u Ω)
      =ᵐ[volume.restrict K] Ω.indicator (chosenWeakPartialOrZero p i u Ω) := by
    refine (ae_restrict_iff' hK_meas).mpr ?_
    refine Filter.Eventually.of_forall ?_
    intro x hx
    rw [Set.indicator_of_mem hx, Set.indicator_of_mem (hKΩ hx)]
  have h_on_Ωc : K.indicator (chosenWeakPartialOrZero p i u Ω)
      =ᵐ[volume.restrict (Ωᶜ)] Ω.indicator (chosenWeakPartialOrZero p i u Ω) := by
    refine (ae_restrict_iff' hΩ_meas.compl).mpr ?_
    refine Filter.Eventually.of_forall ?_
    intro x hx
    have hxK : x ∉ K := fun hxK => hx (hKΩ hxK)
    rw [Set.indicator_of_notMem hxK, Set.indicator_of_notMem hx]
  have h_on_diff : K.indicator (chosenWeakPartialOrZero p i u Ω)
      =ᵐ[volume.restrict (Ω \ K)] Ω.indicator (chosenWeakPartialOrZero p i u Ω) := by
    filter_upwards [h_zero_on_diff, (ae_restrict_iff' hKc_meas).mpr
      (Filter.Eventually.of_forall (fun x hx => hx))] with x hx hx_in
    have hxK : x ∉ K := hx_in.2
    have hxΩ : x ∈ Ω := hx_in.1
    rw [Set.indicator_of_notMem hxK, Set.indicator_of_mem hxΩ, hx]
  have hE_eq_union : (Set.univ : Set E) = K ∪ (Ω \ K) ∪ Ωᶜ := by
    ext x
    simp only [Set.mem_univ, Set.mem_union, Set.mem_sdiff, Set.mem_compl_iff, true_iff]
    by_cases hxK : x ∈ K
    · left; left; exact hxK
    · by_cases hxΩ : x ∈ Ω
      · left; right; exact ⟨hxΩ, hxK⟩
      · right; exact hxΩ
  have h_restrict_univ : (volume : Measure E).restrict Set.univ = volume :=
    Measure.restrict_univ
  rw [show (volume : Measure E) = volume.restrict Set.univ from h_restrict_univ.symm]
  rw [hE_eq_union]
  refine (ae_restrict_union_iff (s := K ∪ (Ω \ K)) (t := Ωᶜ)
    (μ := (volume : Measure E))
    (p := fun x => K.indicator (chosenWeakPartialOrZero p i u Ω) x =
      Ω.indicator (chosenWeakPartialOrZero p i u Ω) x)).mpr ⟨?_, h_on_Ωc⟩
  refine (ae_restrict_union_iff (s := K) (t := Ω \ K)
    (μ := (volume : Measure E))
    (p := fun x => K.indicator (chosenWeakPartialOrZero p i u Ω) x =
      Ω.indicator (chosenWeakPartialOrZero p i u Ω) x)).mpr ⟨h_on_K, h_on_diff⟩

omit [NeZero d] in
private theorem fderiv_convolution_eq_convolution_K_indicator
    {p : ℝ≥0∞} (hp : 1 ≤ p) {Ω K : Set E}
    (hΩ_open : IsOpen Ω) (hK_closed : IsClosed K) (hKΩ : K ⊆ Ω)
    {u : E → ℝ} (hu_W : DeGiorgi.MemW1p p u Ω)
    (hu_support : tsupport u ⊆ K)
    {η : E → ℝ} (hη_smooth : ContDiff ℝ (⊤ : ℕ∞) η)
    (hη_compact : HasCompactSupport η) (i : Fin d) (x : E) :
    (fderiv ℝ (u ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] η) x)
        (EuclideanSpace.single i 1) =
      (K.indicator (chosenWeakPartialOrZero p i u Ω)
          ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] η) x := by
  classical
  have hu_support_Ω : tsupport u ⊆ Ω := hu_support.trans hKΩ
  rw [fderiv_convolution_eq_convolution_weakPartial_indicator (d := d)
    hp hΩ_open hu_W hu_support_Ω hη_smooth hη_compact i x]
  exact (convolution_lsmul_ae_eq
    (K_indicator_ae_eq_Ω_indicator (d := d) hp hΩ_open hK_closed hKΩ
      hu_W hu_support i) x).symm

omit [NeZero d] in
theorem iterClassicalPartial_convolution_eq_convolution_iteratedZeroExtension
    {p : ℝ≥0∞} (hp : 1 ≤ p) {Ω K : Set E}
    (hΩ_open : IsOpen Ω) (hK_compact : IsCompact K) (hK_closed : IsClosed K)
    (hKΩ : K ⊆ Ω)
    {η : E → ℝ} (hη_smooth : ContDiff ℝ (⊤ : ℕ∞) η)
    (hη_compact : HasCompactSupport η) :
    ∀ (j k : ℕ), j ≤ k → ∀ (β : Fin j → Fin d) {u : E → ℝ},
      MemWkp (d := d) k p u Ω → HasCompactSupport u → tsupport u ⊆ K →
      ∀ (x : E),
        iterClassicalPartial (d := d) j β
            (u ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] η) x =
          (iteratedZeroExtension (d := d) p Ω K j β u
              ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] η) x := by
  intro j
  induction j with
  | zero =>
      intro k _ β u _ _ _ x
      simp [iterClassicalPartial_zero, iteratedZeroExtension_zero]
  | succ j ih =>
      intro k hjk β u hu_W hu_compact hu_support x
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := by
        cases k with
        | zero => exact absurd hjk (by simp)
        | succ k' => exact ⟨k', rfl⟩
      have hjk' : j ≤ k' := Nat.succ_le_succ_iff.mp hjk
      set u_K : E → ℝ := K.indicator (chosenWeakPartialOrZero p (β 0) u Ω) with hu_K_def
      have hu_W1p : DeGiorgi.MemW1p p u Ω := hu_W.memW1p
      have hu_K_support : tsupport u_K ⊆ K :=
        tsupport_indicator_chosenWeakPartial_subset (d := d) hK_closed _ _
      have hu_K_compact : HasCompactSupport u_K :=
        hK_compact.of_isClosed_subset (isClosed_tsupport _) hu_K_support
      have h_chosen_mem : MemWkp (d := d) k' p (chosenWeakPartialOrZero p (β 0) u Ω) Ω :=
        hu_W.chosenWeakPartial_mem (β 0)
      have h_ind_ae : K.indicator (chosenWeakPartialOrZero p (β 0) u Ω)
          =ᵐ[volume.restrict Ω] chosenWeakPartialOrZero p (β 0) u Ω :=
        indicator_chosenWeakPartial_ae_eq (d := d) hp hΩ_open hK_closed hu_W1p hu_support (β 0)
      have hu_K_W : MemWkp (d := d) k' p u_K Ω :=
        (MemWkp_congr_ae (d := d) hp hΩ_open h_ind_ae).mpr h_chosen_mem
      have h_step :
          ∀ y : E, (fderiv ℝ (u ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] η) y)
              (EuclideanSpace.single (β 0) 1) =
            (u_K ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] η) y := by
        intro y
        exact fderiv_convolution_eq_convolution_K_indicator (d := d) hp hΩ_open
          hK_closed hKΩ hu_W1p hu_support hη_smooth hη_compact (β 0) y
      have h_func_eq : (fun y => (fderiv ℝ
            (u ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] η) y)
              (EuclideanSpace.single (β 0) 1)) =
          (u_K ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] η) := by
        funext y; exact h_step y
      have h_lhs : iterClassicalPartial (d := d) (j + 1) β
            (u ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] η) x =
          iterClassicalPartial (d := d) j (fun i : Fin j => β i.succ)
              (u_K ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] η) x := by
        rw [iterClassicalPartial_succ, h_func_eq]
      rw [h_lhs]
      have h_ih_tail := ih k' hjk' (fun i : Fin j => β i.succ)
        (u := u_K) hu_K_W hu_K_compact hu_K_support x
      rw [h_ih_tail]
      rw [iteratedZeroExtension_succ]

omit [NeZero d] in
theorem tendsto_eLpNorm_translate_sub_of_memLp
    {p : ℝ≥0∞} (hp_one : 1 ≤ p) (hp_top : p ≠ ∞)
    {f : E → ℝ} (hf : MemLp f p (volume : Measure E)) :
    Filter.Tendsto (fun h : E => eLpNorm (fun x => f (x - h) - f x) p volume)
      (𝓝 0) (𝓝 0) := by
  exact hf.tendsto_eLpNorm_translate_sub hp_one hp_top

omit [NeZero d] in
private lemma convolution_lsmul_comm
    (f g : E → ℝ) (x : E) :
    (f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x =
      (g ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) x := by
  rw [convolution_lsmul, convolution_lsmul_swap]
  refine integral_congr_ae ?_
  filter_upwards with t
  rw [smul_eq_mul, smul_eq_mul, mul_comm]

omit [NeZero d] in
theorem MemWkp_of_smooth_compactSupport
    {Ω : Set E} (hΩ_open : IsOpen Ω)
    {ψ : E → ℝ} (hψ_smooth : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hψ_compact : HasCompactSupport ψ) (_hψ_support : tsupport ψ ⊆ Ω)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (k : ℕ) :
    MemWkp (d := d) k p ψ Ω := by
  exact MemWkp.of_contDiff_hasCompactSupport hp hΩ_open hψ_smooth hψ_compact k

omit [NeZero d] in
theorem iteratedZeroExtension_memLp_volume
    {p : ℝ≥0∞} (hp : 1 ≤ p) {Ω K : Set E}
    (hΩ_open : IsOpen Ω) (hK_closed : IsClosed K) (hKΩ : K ⊆ Ω)
    (j k : ℕ) (hjk : j ≤ k) (β : Fin j → Fin d)
    {u : E → ℝ} (hu_W : MemWkp (d := d) k p u Ω) (hu_support : tsupport u ⊆ K) :
    MemLp (iteratedZeroExtension (d := d) p Ω K j β u) p (volume : Measure E) := by
  classical
  have h_support : tsupport (iteratedZeroExtension (d := d) p Ω K j β u) ⊆ K :=
    tsupport_iteratedZeroExtension_subset (d := d) hK_closed hu_support j β
  have h_zero_off : ∀ x : E, x ∉ K →
      iteratedZeroExtension (d := d) p Ω K j β u x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport (fun hx_in => hx (h_support hx_in))
  have h_eq : iteratedZeroExtension (d := d) p Ω K j β u =
      K.indicator (iteratedZeroExtension (d := d) p Ω K j β u) := by
    funext x
    by_cases hxK : x ∈ K
    · rw [Set.indicator_of_mem hxK]
    · rw [Set.indicator_of_notMem hxK, h_zero_off x hxK]
  rw [h_eq]
  rw [memLp_indicator_iff_restrict hK_closed.measurableSet.nullMeasurableSet]
  have h_memLp_Ω : MemLp (iteratedZeroExtension (d := d) p Ω K j β u) p
      (volume.restrict Ω) :=
    (iteratedZeroExtension_memWkp (d := d) hp hΩ_open hK_closed
      j k hjk β hu_W hu_support).memLp
  refine h_memLp_Ω.mono_measure ?_
  exact Measure.restrict_mono_set volume hKΩ

omit [NeZero d] in
theorem exists_eLpNorm_convolution_mollifierEps_sub_le
    {p : ℝ≥0∞} (hp_one : 1 ≤ p) (hp_top : p ≠ ∞)
    {G : E → ℝ} (hG : MemLp G p (volume : Measure E))
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, ∀ hδ : 0 < δ, δ ≤ δ₀ →
      eLpNorm (fun x =>
        (G ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] mollifierEps (d := d) hδ) x - G x)
        p volume ≤ ε := by
  classical
  have hG_aem : AEStronglyMeasurable G volume := hG.aestronglyMeasurable
  set g : E → ℝ := hG_aem.mk G with hg_def
  have hg_sm : StronglyMeasurable g := hG_aem.stronglyMeasurable_mk
  have hg_meas : Measurable g := hg_sm.measurable
  have hG_eq_g : G =ᵐ[volume] g := hG_aem.ae_eq_mk
  have hg_memLp : MemLp g p (volume : Measure E) :=
    (memLp_congr_ae hG_eq_g).mp hG
  have hg_local : LocallyIntegrable g (volume : Measure E) := hg_memLp.locallyIntegrable hp_one
  have h_trans : Filter.Tendsto (fun h : E => eLpNorm
      (fun x => g (x - h) - g x) p volume) (𝓝 0) (𝓝 0) :=
    tendsto_eLpNorm_translate_sub_of_memLp (d := d) hp_one hp_top hg_memLp
  rw [ENNReal.tendsto_nhds_zero] at h_trans
  have h_event := h_trans ε hε
  rw [Metric.eventually_nhds_iff_ball] at h_event
  obtain ⟨δ₀, hδ₀_pos, hδ₀_event⟩ := h_event
  refine ⟨δ₀ / 2, by linarith, ?_⟩
  intro δ hδ_pos hδ_le
  have hδ_lt : δ < δ₀ := by linarith
  set η : E → ℝ := mollifierEps (d := d) hδ_pos with hη_def
  have h_FK := eLpNorm_convolution_sub_le_of_ae_translation_bound
    (η := η) (u := g) (T := ε) (p := p) hp_one hp_top
    (mollifierEps_continuous (d := d) hδ_pos)
    (mollifierEps_compactSupport (d := d) hδ_pos)
    (mollifierEps_nonneg (d := d) hδ_pos)
    (mollifierEps_integral_eq_one (d := d) hδ_pos)
    hg_meas hg_local
    (hT_le := by
      refine Filter.Eventually.of_forall ?_
      intro s hs_ne_zero
      have hs_support : s ∈ Function.support η := Function.mem_support.mpr hs_ne_zero
      have hs_ball : s ∈ Metric.closedBall (0 : E) δ :=
        mollifierEps_support_subset_closedBall_eps hδ_pos hs_support
      have hs_norm : ‖s‖ ≤ δ := by
        rw [Metric.mem_closedBall, dist_zero_right] at hs_ball
        exact hs_ball
      have hs_lt : ‖s‖ < δ₀ := lt_of_le_of_lt hs_norm hδ_lt
      have hs_in_ball : s ∈ Metric.ball (0 : E) δ₀ := by
        rw [Metric.mem_ball, dist_zero_right]
        exact hs_lt
      exact hδ₀_event s hs_in_ball)
  have h_trans_convergence : (fun x => (G ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] η) x - G x)
      =ᵐ[(volume : Measure E)]
      (fun x => (η ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x - g x) := by
    have h_pointwise_left : ∀ x, (G ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] η) x =
        (η ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] G) x :=
      fun x => convolution_lsmul_comm (d := d) G η x
    have h_pointwise_left_g : ∀ x, (g ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] η) x =
        (η ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x :=
      fun x => convolution_lsmul_comm (d := d) g η x
    have h_ae_convergence : ∀ x : E, (G ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] η) x =
        (g ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] η) x :=
      fun x => convolution_lsmul_ae_eq hG_eq_g x
    filter_upwards [hG_eq_g] with x hx
    rw [h_ae_convergence x, h_pointwise_left_g x, hx]
  rw [eLpNorm_congr_ae h_trans_convergence]
  exact h_FK

omit [NeZero d] in
theorem iterWeakPartial_smooth_ae_eq_iterClassicalPartial
    {p : ℝ≥0∞} (hp : 1 ≤ p) {Ω : Set E} (hΩ_open : IsOpen Ω) :
    ∀ (j : ℕ) (β : Fin j → Fin d) {ψ : E → ℝ},
      ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ω →
      iterWeakPartial (d := d) p j β ψ Ω
        =ᵐ[volume.restrict Ω] iterClassicalPartial (d := d) j β ψ := by
  intro j
  induction j with
  | zero =>
      intro β ψ _ _ _
      simp [iterWeakPartial_zero, iterClassicalPartial_zero]
  | succ j ih =>
      intro β ψ hψ_smooth hψ_compact hψ_support
      rw [iterWeakPartial_succ, iterClassicalPartial_succ]
      have h_ae := chosenWeakPartial_smooth_compact_ae_eq hp hΩ_open hψ_smooth hψ_compact (β 0)
      have h_classical_smooth : ContDiff ℝ (⊤ : ℕ∞)
          (fun x => (fderiv ℝ ψ x) (EuclideanSpace.single (β 0) 1)) :=
        (hψ_smooth.fderiv_right (m := (⊤ : ℕ∞))
          (by simp : ((⊤ : ℕ∞) : WithTop ℕ∞) + 1 ≤ ((⊤ : ℕ∞) : WithTop ℕ∞))).clm_apply
            contDiff_const
      have h_classical_compact : HasCompactSupport
          (fun x => (fderiv ℝ ψ x) (EuclideanSpace.single (β 0) 1)) :=
        hψ_compact.fderiv_apply (𝕜 := ℝ) (EuclideanSpace.single (β 0) 1)
      have h_classical_support :
          tsupport (fun x => (fderiv ℝ ψ x) (EuclideanSpace.single (β 0) 1)) ⊆ Ω :=
        (tsupport_fderiv_apply_subset (𝕜 := ℝ) (EuclideanSpace.single (β 0) 1)).trans hψ_support
      have h_ih := ih (fun i : Fin j => β i.succ)
        h_classical_smooth h_classical_compact h_classical_support
      have h_iter_congr := iterWeakPartial_ae_congr (d := d) hp hΩ_open j
        (fun i : Fin j => β i.succ) h_ae
      exact h_iter_congr.trans h_ih

omit [NeZero d] in
theorem MemWkp.exists_smooth_compactSupport_approx
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_open : IsOpen Ω)
    (k : ℕ) (p : ℝ≥0∞) (hp_one : 1 ≤ p) (hp_top : p ≠ ∞)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : MemWkp k p u Ω)
    (hu_compactSupport : HasCompactSupport u) (hu_support : tsupport u ⊆ Ω)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ φ : EuclideanSpace ℝ (Fin d) → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Ω ∧
      iteratedWeakSobolevNorm k p (fun x => u x - φ x) Ω ≤ ENNReal.ofReal ε := by
  classical
  set K : Set E := tsupport u with hK_def
  have hK_compact : IsCompact K := hu_compactSupport
  have hK_closed : IsClosed K := isClosed_tsupport u
  have hKΩ : K ⊆ Ω := hu_support
  have hu_support_K : tsupport u ⊆ K := subset_refl _
  obtain ⟨δ_max, hδ_max_pos, hδ_max_subset⟩ :=
    hK_compact.exists_cthickening_subset_open hΩ_open hKΩ
  set N : ℕ := ∑ j ∈ Finset.range (k + 1), (Fintype.card (Fin j → Fin d)) with hN_def
  have hN_pos : 0 < N + 1 := by simp [hN_def]
  set εPer : ℝ := ε / (N + 1) with hεPer_def
  have hεPer_pos : 0 < εPer := by
    refine div_pos hε ?_
    exact_mod_cast hN_pos
  have h_pick : ∀ (j : ℕ) (hjk : j ≤ k) (β : Fin j → Fin d),
      ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, ∀ hδ : 0 < δ, δ ≤ δ₀ →
        eLpNorm (fun x =>
          (iteratedZeroExtension (d := d) p Ω K j β u
              ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] mollifierEps (d := d) hδ) x
            - iteratedZeroExtension (d := d) p Ω K j β u x) p volume
          ≤ ENNReal.ofReal εPer := by
    intro j hjk β
    have h_memLp : MemLp (iteratedZeroExtension (d := d) p Ω K j β u) p
        (volume : Measure E) :=
      iteratedZeroExtension_memLp_volume (d := d) hp_one hΩ_open hK_closed hKΩ
        j k hjk β hu hu_support_K
    exact exists_eLpNorm_convolution_mollifierEps_sub_le (d := d) hp_one hp_top
      h_memLp (ENNReal.ofReal_pos.mpr hεPer_pos)
  let Idx : Type := Σ j : Fin (k + 1), Fin (j.val) → Fin d
  have : Fintype Idx := inferInstance
  let i₀ : Idx := ⟨⟨0, Nat.zero_lt_succ k⟩, fun i => i.elim0⟩
  have huniv : (Finset.univ : Finset Idx).Nonempty := ⟨i₀, Finset.mem_univ _⟩
  let δ_fun : Idx → ℝ := fun i =>
    Classical.choose (h_pick i.1.val (Nat.le_of_lt_succ i.1.isLt) i.2)
  have hδ_fun_pos : ∀ i, 0 < δ_fun i := fun i =>
    (Classical.choose_spec (h_pick i.1.val (Nat.le_of_lt_succ i.1.isLt) i.2)).1
  have hδ_fun_spec : ∀ (i : Idx) (δ : ℝ) (hδ : 0 < δ), δ ≤ δ_fun i →
      eLpNorm (fun x =>
        (iteratedZeroExtension (d := d) p Ω K i.1.val i.2 u
            ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] mollifierEps (d := d) hδ) x
          - iteratedZeroExtension (d := d) p Ω K i.1.val i.2 u x) p volume
        ≤ ENNReal.ofReal εPer := fun i δ hδ h_le =>
    (Classical.choose_spec (h_pick i.1.val (Nat.le_of_lt_succ i.1.isLt) i.2)).2 δ hδ h_le
  let δ : ℝ := (Finset.univ : Finset Idx).inf' huniv
    (fun i => min (δ_fun i) (δ_max / 2))
  have hδ_pos : 0 < δ := by
    rw [show δ = (Finset.univ : Finset Idx).inf'
      huniv
      (fun i => min (δ_fun i) (δ_max / 2)) from rfl]
    apply (Finset.lt_inf'_iff huniv).2
    intro i _
    exact lt_min (hδ_fun_pos i) (by linarith)
  have hδ_le_fun : ∀ i : Idx, δ ≤ δ_fun i := by
    intro i
    refine le_trans (Finset.inf'_le _ ?_) (min_le_left _ _)
    exact Finset.mem_univ _
  have hδ_le_half : δ ≤ δ_max / 2 := by
    have h_some : (⟨⟨0, Nat.zero_lt_succ k⟩, fun i => i.elim0⟩ : Idx) ∈
        (Finset.univ : Finset Idx) := Finset.mem_univ _
    refine le_trans (Finset.inf'_le _ h_some) (min_le_right _ _)
  have hδ_lt_max : δ < δ_max := by
    refine lt_of_le_of_lt hδ_le_half ?_
    linarith
  set η : E → ℝ := mollifierEps (d := d) hδ_pos with hη_def
  set φ : E → ℝ := u ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] η with hφ_def
  have hφ_smooth : ContDiff ℝ (⊤ : ℕ∞) φ := by
    have h_local : LocallyIntegrable u (volume : Measure E) := by
      have h_uLp : MemLp u p volume := by
        have heq : u = Ω.indicator u := by
          funext x
          by_cases hx : x ∈ Ω
          · rw [Set.indicator_of_mem hx]
          · rw [Set.indicator_of_notMem hx,
              DeGiorgi.zero_outside_of_tsupport_subset (Ω := Ω) hu_support hx]
        rw [heq, memLp_indicator_iff_restrict hΩ_open.measurableSet.nullMeasurableSet]
        exact hu.memLp
      exact h_uLp.locallyIntegrable hp_one
    exact contDiff_convolution_mollifierEps (d := d) h_local hδ_pos
  have hφ_compact : HasCompactSupport φ :=
    hasCompactSupport_convolution_mollifierEps (d := d) hu_compactSupport hδ_pos
  have hφ_support : tsupport φ ⊆ Ω := by
    refine subset_trans ?_ hδ_max_subset
    have : tsupport φ ⊆ Metric.cthickening δ K :=
      tsupport_convolution_mollifierEps_subset_thickening (d := d) hδ_pos
    refine subset_trans this ?_
    exact Metric.cthickening_mono (le_of_lt hδ_lt_max) K
  have hφ_W : MemWkp (d := d) k p φ Ω :=
    MemWkp_of_smooth_compactSupport (d := d) hΩ_open hφ_smooth hφ_compact hφ_support hp_one k
  refine ⟨φ, hφ_smooth, hφ_compact, hφ_support, ?_⟩
  have huφ_W : MemWkp (d := d) k p (fun x => u x - φ x) Ω :=
    MemWkp.sub (d := d) hp_one hΩ_open hu hφ_W
  unfold iteratedWeakSobolevNorm
  refine (Finset.sum_le_sum (g := fun j =>
    ∑ _β : Fin j → Fin d, (ENNReal.ofReal εPer : ℝ≥0∞))
    (fun j hj => ?_)).trans ?_
  · have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    refine Finset.sum_le_sum (fun β _ => ?_)
    have hjβ_le : eLpNorm (iterWeakPartial (d := d) p j β
        (fun x => u x - φ x) Ω) p (volume.restrict Ω) ≤ ENNReal.ofReal εPer := by
      have h_uWj : MemWkp (d := d) j p u Ω := MemWkp.le_of_le hjk hu
      have h_φWj : MemWkp (d := d) j p φ Ω := MemWkp.le_of_le hjk hφ_W
      have h_sub_ae := iterWeakPartial_sub_ae (d := d) hp_one hΩ_open β h_uWj h_φWj
      have hG_ae := iteratedZeroExtension_ae_eq_iterWeakPartial (d := d) hp_one hΩ_open
        hK_closed j k hjk β hu hu_support_K
      have h_classical_ae := iterWeakPartial_smooth_ae_eq_iterClassicalPartial (d := d)
        hp_one hΩ_open j β hφ_smooth hφ_compact hφ_support
      have h_step_b :
          ∀ x : E,
            iterClassicalPartial (d := d) j β φ x =
              (iteratedZeroExtension (d := d) p Ω K j β u
                ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] η) x := fun x =>
        iterClassicalPartial_convolution_eq_convolution_iteratedZeroExtension
          (d := d) hp_one hΩ_open hK_compact hK_closed hKΩ
          (mollifierEps_smooth (d := d) hδ_pos)
          (mollifierEps_compactSupport (d := d) hδ_pos)
          j k hjk β hu hu_compactSupport hu_support_K x
      have h_combined : iterWeakPartial (d := d) p j β
            (fun x => u x - φ x) Ω
          =ᵐ[volume.restrict Ω]
          (fun x => iteratedZeroExtension (d := d) p Ω K j β u x -
              (iteratedZeroExtension (d := d) p Ω K j β u
                ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] η) x) := by
        refine h_sub_ae.trans ?_
        filter_upwards [hG_ae, h_classical_ae] with x hG hC
        rw [hG, hC, h_step_b]
      rw [eLpNorm_congr_ae h_combined]
      refine le_trans (eLpNorm_mono_measure (μ := volume) _ Measure.restrict_le_self) ?_
      have h_neg :
          (fun x => iteratedZeroExtension (d := d) p Ω K j β u x -
              (iteratedZeroExtension (d := d) p Ω K j β u
                ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] η) x) =
            -(fun x => (iteratedZeroExtension (d := d) p Ω K j β u
                ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] η) x -
              iteratedZeroExtension (d := d) p Ω K j β u x) := by
        funext x
        simp only [Pi.neg_apply]
        ring
      rw [h_neg, eLpNorm_neg]
      have h_idx := hδ_fun_spec ⟨⟨j, Nat.lt_succ_of_le hjk⟩, β⟩ δ hδ_pos
        (hδ_le_fun ⟨⟨j, Nat.lt_succ_of_le hjk⟩, β⟩)
      exact h_idx
    exact hjβ_le
  · have h_card_sum : ∑ j ∈ Finset.range (k + 1), ∑ _β : Fin j → Fin d,
        (ENNReal.ofReal εPer : ℝ≥0∞) = (N : ℝ≥0∞) * ENNReal.ofReal εPer := by
      have h_inner : ∀ j ∈ Finset.range (k + 1),
          (∑ _β : Fin j → Fin d, (ENNReal.ofReal εPer : ℝ≥0∞)) =
            (Fintype.card (Fin j → Fin d) : ℝ≥0∞) * ENNReal.ofReal εPer := by
        intro j _
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [Finset.sum_congr rfl h_inner]
      rw [← Finset.sum_mul]
      congr 1
      rw [hN_def]
      push_cast
      rfl
    rw [h_card_sum]
    have h_real_eq : (N : ℝ≥0∞) * ENNReal.ofReal εPer =
        ENNReal.ofReal (N * εPer) := by
      rw [show (N : ℝ≥0∞) = ENNReal.ofReal N from
        (ENNReal.ofReal_natCast N).symm]
      rw [← ENNReal.ofReal_mul (Nat.cast_nonneg N)]
    rw [h_real_eq]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [hεPer_def]
    have h_eq_div : (N : ℝ) * (ε / ((N : ℝ) + 1)) = (N : ℝ) * ε / ((N : ℝ) + 1) := by
      ring
    rw [h_eq_div]
    have hN1_pos : (0 : ℝ) < (N : ℝ) + 1 := by exact_mod_cast hN_pos
    rw [div_le_iff₀ hN1_pos]
    nlinarith [hε.le, Nat.cast_nonneg N (α := ℝ)]

omit [NeZero d] in
/-- A function supported almost everywhere in a compact set admits
smooth approximants supported in any prescribed open neighbourhood.
The error is measured in the original domain. -/
theorem MemWkp.exists_smooth_approx_supported
    {k : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ∞)
    {Ω V K : Set E} (hΩ : IsOpen Ω) (hV : IsOpen V) (hVΩ : V ⊆ Ω)
    (hK : IsCompact K) (hKV : K ⊆ V) {u : E → ℝ} (hu : MemWkp k p u Ω)
    (hz : u =ᵐ[volume.restrict (Ω \ K)] 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ V ∧
      iteratedWeakSobolevNorm k p (fun x => u x - φ x) Ω ≤ ENNReal.ofReal ε := by
  have he := indicator_ae_eq_of_ae_zero_on_sdiff hK.measurableSet hz
  have hw := (MemWkp_congr_ae hp hΩ he).mpr hu
  have hs : tsupport (K.indicator u) ⊆ K :=
    closure_minimal (support_indicator_subset ..) hK.isClosed
  have hc : HasCompactSupport (K.indicator u) := hK.of_isClosed_subset (isClosed_tsupport _) hs
  obtain ⟨φ, hφ, hcφ, hsφ, hclose⟩ :=
    (hw.mono_set hp hV hVΩ).exists_smooth_compactSupport_approx hV k p hp hp' hc (hs.trans hKV) ε hε
  refine ⟨φ, hφ, hcφ, hsφ, ?_⟩
  have hd := hw.sub hp hΩ (MemWkp.of_contDiff_hasCompactSupport hp hΩ hφ hcφ k)
  have ht := (tsupport_sub (K.indicator u) φ).trans (union_subset (hs.trans hKV) hsφ)
  have hd' : (fun x => K.indicator u x - φ x) =ᵐ[volume.restrict Ω] (fun x => u x - φ x) :=
    he.sub EventuallyEq.rfl
  rw [← wkpNorm_congr_ae hp hΩ hd', (hd.restrict_of_tsupport_subset hp hV hΩ hVΩ ht).2]
  exact hclose

end Euclidean
end Sobolev
end Analysis
end DifferentialGeometry

namespace DifferentialGeometry.Analysis.Sobolev

open scoped ContDiff ENNReal

variable {d : ℕ}

local notation "EuN" => EuclideanSpace ℝ (Fin d)

namespace Chart.EuclideanSubcritical

protected lemma Internal.classical_partial_ae_eq_chosenWeakPartial_of_smooth
    {p : ℝ≥0∞} (hp_one : 1 ≤ p) {Ω : Set EuN} (hΩ_open : IsOpen Ω)
    {f : EuN → ℝ} (hf_smooth : ContDiff ℝ (⊤ : ℕ∞) f)
    (hf_compact : HasCompactSupport f) (hf_support : tsupport f ⊆ Ω) (i : Fin d) :
    (fun x => (fderiv ℝ f x) (EuclideanSpace.single i 1))
      =ᵐ[volume.restrict Ω]
      DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero p i f Ω := by
  have hf_mem : DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp (d := d) 1 p f Ω :=
    DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp_of_smooth_compactSupport
      (d := d) hΩ_open hf_smooth hf_compact hf_support hp_one 1
  have hf_W1p : DeGiorgi.MemW1p (d := d) p f Ω :=
    DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp.one_iff_memW1p.mp hf_mem
  have h_classical_isWeak :
      DeGiorgi.HasWeakPartialDeriv (d := d) i
        (fun x => (fderiv ℝ f x) (EuclideanSpace.single i 1)) f Ω :=
    DeGiorgi.HasWeakPartialDeriv.of_contDiff (Ω := Ω) (i := i) (f := f)
      hΩ_open (hf_smooth.of_le (by norm_cast))
  have h_chosen_isWeak :
      DeGiorgi.HasWeakPartialDeriv (d := d) i
        (DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero p i f Ω) f Ω :=
    DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero_isWeakPartial_of_mem
      hf_W1p i
  have h_classical_local : LocallyIntegrable
      (fun x : EuN => (fderiv ℝ f x) (EuclideanSpace.single i 1))
      (volume.restrict Ω) := by
    have h_cont : Continuous (fun x : EuN => (fderiv ℝ f x) (EuclideanSpace.single i 1)) :=
      ((hf_smooth.continuous_fderiv (by simp)).clm_apply continuous_const)
    exact h_cont.locallyIntegrable.mono_measure Measure.restrict_le_self
  have h_chosen_local : LocallyIntegrable
      (DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero p i f Ω)
      (volume.restrict Ω) :=
    (DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero_memLp_of_mem
      hf_W1p i).locallyIntegrable hp_one
  exact DeGiorgi.HasWeakPartialDeriv.ae_eq (Ω := Ω) hΩ_open
    h_classical_isWeak h_chosen_isWeak h_classical_local h_chosen_local

end Chart.EuclideanSubcritical

namespace Euclidean

protected lemma Internal.norm_fderiv_le_sum_norm_partials
    (f : EuN → ℝ) (x : EuN) :
    ‖fderiv ℝ f x‖ ≤ ∑ i : Fin d, ‖(fderiv ℝ f x) (EuclideanSpace.single i 1)‖ := by
  classical
  set v : EuN := (InnerProductSpace.toDual ℝ EuN).symm (fderiv ℝ f x) with hv_def
  have hv_map : (InnerProductSpace.toDual ℝ EuN) v = fderiv ℝ f x := by simp [v]
  have h_fderiv_norm_eq_v : ‖fderiv ℝ f x‖ = ‖v‖ := by simp [v]
  have h_v_eq_components : v =
      WithLp.toLp 2 (fun i : Fin d => (fderiv ℝ f x) (EuclideanSpace.single i 1)) := by
    ext i
    calc
      v i = inner ℝ v (EuclideanSpace.single i (1 : ℝ)) := by
        simpa using
          (EuclideanSpace.inner_single_right (i := i) (a := (1 : ℝ)) v).symm
      _ = ((InnerProductSpace.toDual ℝ EuN) v) (EuclideanSpace.single i (1 : ℝ)) := by
        rw [InnerProductSpace.toDual_apply_apply]
      _ = (fderiv ℝ f x) (EuclideanSpace.single i (1 : ℝ)) := by rw [hv_map]
      _ = (WithLp.toLp 2
            (fun j : Fin d => (fderiv ℝ f x) (EuclideanSpace.single j 1))) i := by simp
  have h_v_sum :
      v = ∑ i : Fin d, EuclideanSpace.single i ((fderiv ℝ f x) (EuclideanSpace.single i 1)) := by
    ext j
    rw [h_v_eq_components]
    simp [Finset.sum_apply]
  rw [h_fderiv_norm_eq_v, h_v_sum]
  refine (norm_sum_le _ _).trans ?_
  apply Finset.sum_le_sum
  intro i _
  simp

protected lemma Internal.eLpNorm_norm_fderiv_le_sum_eLpNorm_partials
    {q : ℝ≥0∞} (hq_one : 1 ≤ q) {μ : Measure EuN}
    {ψ : EuN → ℝ} (hψ_smooth : ContDiff ℝ (⊤ : ℕ∞) ψ) :
    eLpNorm (fun y : EuN => ‖fderiv ℝ ψ y‖) q μ ≤
      ∑ i : Fin d,
        eLpNorm (fun y : EuN =>
          (fderiv ℝ ψ y) (EuclideanSpace.single i 1)) q μ := by
  classical
  have h_aesm_comp : ∀ i : Fin d,
      AEStronglyMeasurable
        (fun y : EuN => (fderiv ℝ ψ y) (EuclideanSpace.single i 1)) μ := by
    intro i
    have h_cont : Continuous
        (fun y : EuN => (fderiv ℝ ψ y) (EuclideanSpace.single i 1)) :=
      ((hψ_smooth.continuous_fderiv (by simp)).clm_apply continuous_const)
    exact h_cont.aestronglyMeasurable
  have h_pt : ∀ y : EuN,
      ‖fderiv ℝ ψ y‖ ≤ ∑ i : Fin d,
        ‖(fderiv ℝ ψ y) (EuclideanSpace.single i 1)‖ :=
    fun y => Internal.norm_fderiv_le_sum_norm_partials (d := d) ψ y
  have h_grad_aesm : AEStronglyMeasurable
      (fun y : EuN => ‖fderiv ℝ ψ y‖) μ := by
    have h_cont : Continuous (fun y : EuN => ‖fderiv ℝ ψ y‖) :=
      (hψ_smooth.continuous_fderiv (by simp)).norm
    exact h_cont.aestronglyMeasurable
  have h_step1 : eLpNorm (fun y : EuN => ‖fderiv ℝ ψ y‖) q μ ≤
      eLpNorm (fun y : EuN =>
        ∑ i : Fin d,
          ‖(fderiv ℝ ψ y) (EuclideanSpace.single i 1)‖) q μ := by
    apply eLpNorm_mono_real h_grad_aesm
    intro y
    have hh := h_pt y
    have h_norm : ‖‖fderiv ℝ ψ y‖‖ = ‖fderiv ℝ ψ y‖ :=
      Real.norm_of_nonneg (norm_nonneg _)
    rw [h_norm]
    exact hh
  refine h_step1.trans ?_
  have h_sum_le := eLpNorm_sum_le (μ := μ) (p := q)
    (s := (Finset.univ : Finset (Fin d)))
    (f := fun i => fun y : EuN => ‖(fderiv ℝ ψ y) (EuclideanSpace.single i 1)‖)
    hq_one
  have h_lhs_eq :
      (fun y : EuN =>
        ∑ i : Fin d,
          ‖(fderiv ℝ ψ y) (EuclideanSpace.single i 1)‖) =
        ∑ i : Fin d,
          fun y : EuN => ‖(fderiv ℝ ψ y) (EuclideanSpace.single i 1)‖ := by
    funext y
    simp [Finset.sum_apply]
  rw [h_lhs_eq]
  refine h_sum_le.trans ?_
  apply Finset.sum_le_sum
  intro i _
  rw [eLpNorm_norm _ (h_aesm_comp i)]

end Euclidean

end DifferentialGeometry.Analysis.Sobolev
