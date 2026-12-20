/-
Integration reference: https://github.com/qinz1yang/differential-geometry
Project repository: https://github.com/optpku/ReasLib
-/

import ReasLib.Geometry.Manifold.ContMDiff.Extension
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Extensions with bounded derivative near compact sets

A single smooth cutoff extends a map without changing its germ near the compact set.
For retractions one can preserve the image constraint on a smaller neighbourhood.
-/

open Set Filter Metric
open scoped Topology ContDiff Manifold

namespace ContDiffOn

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ∞} {K U : Set E} {f : E → F}

/-- The extension agrees on a neighbourhood, so it preserves derivatives of every order there. -/
theorem exists_compactSupport_extension (hf : ContDiffOn ℝ n f U)
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ g, ContDiff ℝ n g ∧ HasCompactSupport g ∧ tsupport g ⊆ U ∧ g =ᶠ[𝓝ˢ K] f := by
  obtain ⟨g, hg, hc, ht, he⟩ := hf.contMDiffOn.exists_compactSupport_extension hK hU hKU
  exact ⟨g, hg.contDiff, hc, ht, he⟩

theorem exists_extension_fderiv_le (hf : ContDiffOn ℝ n f U)
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) (hn : 1 ≤ n) :
    ∃ g, ContDiff ℝ n g ∧ HasCompactSupport g ∧ g =ᶠ[𝓝ˢ K] f ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ y, ‖fderiv ℝ g y‖ ≤ C := by
  obtain ⟨R, hR, hRc, _, hReq⟩ := hf.exists_compactSupport_extension hK hU hKU
  obtain ⟨C, hC⟩ := (hR.continuous_fderiv (by exact_mod_cast (zero_lt_one.trans_le hn).ne')).bounded_above_of_compact_support
    (hRc.fderiv (𝕜 := ℝ))
  exact ⟨R, hR, hRc, hReq, max C 0, le_max_right _ _, fun y =>
    (hC y).trans (le_max_left _ _)⟩

variable {r : E → E}

/-- Extend a retraction onto a compact set and keep it a retraction on an open neighbourhood. -/
theorem exists_retraction_extension (hr : ContDiffOn ℝ ∞ r U)
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (hmap : MapsTo r U K) (hfix : ∀ y ∈ K, r y = y) :
    ∃ (V : Set E) (R : E → E) (C : ℝ),
      IsOpen V ∧ K ⊆ V ∧ V ⊆ U ∧ EqOn R r V ∧
      ContDiff ℝ ∞ R ∧ HasCompactSupport R ∧
      0 ≤ C ∧ (∀ y, ‖fderiv ℝ R y‖ ≤ C) ∧
      MapsTo R V K ∧ (∀ y ∈ K, R y = y) := by
  obtain ⟨R, hR, hRc, hReq, C, hC, hCb⟩ :=
    hr.exists_extension_fderiv_le hK hU hKU (by simp)
  have hnear : ∀ᶠ y in 𝓝ˢ K, R y = r y ∧ y ∈ U :=
    hReq.and (hU.mem_nhdsSet.mpr hKU)
  obtain ⟨V, hV, hKV, hVU⟩ := eventually_nhdsSet_iff_exists.mp hnear
  refine ⟨V, R, C, hV, hKV, (fun y hy => (hVU y hy).2),
    (fun y hy => (hVU y hy).1), hR, hRc, hC, hCb, ?_, ?_⟩
  · intro y hy
    rw [(hVU y hy).1]
    exact hmap (hVU y hy).2
  · intro y hy
    exact ((hVU y (hKV hy)).1).trans (hfix y hy)

/-- For a map fixing the compact set we can preserve both values and first derivatives. -/
theorem exists_extension_eq_fixed (hr : ContDiffOn ℝ ∞ r U)
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) (hfix : ∀ y ∈ K, r y = y) :
    ∃ R : E → E, ContDiff ℝ ∞ R ∧ HasCompactSupport R ∧
      (∀ y ∈ K, R y = y) ∧
      (∀ y ∈ K, fderiv ℝ R y = fderiv ℝ r y) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ y, ‖fderiv ℝ R y‖ ≤ C := by
  obtain ⟨R, hR, hRc, hReq, C, hC, hCb⟩ :=
    hr.exists_extension_fderiv_le hK hU hKU (by simp)
  refine ⟨R, hR, hRc, ?_, ?_, C, hC, hCb⟩
  · intro y hy
    exact ((hReq.filter_mono (nhds_le_nhdsSet hy)).eq_of_nhds).trans (hfix y hy)
  · intro y hy
    exact (hReq.filter_mono (nhds_le_nhdsSet hy)).fderiv_eq

/-- Keep the image inside a compact subset of the original image near the fixed set. -/
theorem exists_extension_compact_image (hr : ContDiffOn ℝ ∞ r U)
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) (hfix : ∀ y ∈ K, r y = y) :
    ∃ (V K' : Set E) (T : E → E) (C : ℝ),
      IsOpen V ∧ K ⊆ V ∧ V ⊆ U ∧ EqOn T r V ∧
      ContDiff ℝ ∞ T ∧ HasCompactSupport T ∧
      0 ≤ C ∧ (∀ y, ‖fderiv ℝ T y‖ ≤ C) ∧
      IsCompact K' ∧ K' ⊆ U ∧ K' ⊆ r '' U ∧
      MapsTo T V K' ∧ (∀ y ∈ K, T y = y) := by
  obtain ⟨T, hT, hTs, heq, C, hC, hCb⟩ :=
    hr.exists_extension_fderiv_le hK hU hKU (by simp)
  have hTf (y : E) (hy : y ∈ K) : T y = y :=
    ((heq.filter_mono (nhds_le_nhdsSet hy)).eq_of_nhds).trans (hfix y hy)
  have hnear : ∀ᶠ y in 𝓝ˢ K, T y = r y ∧ y ∈ U :=
    heq.and (hU.mem_nhdsSet.mpr hKU)
  obtain ⟨W, hW, hKW, hWprop⟩ := eventually_nhdsSet_iff_exists.mp hnear
  let O := W ∩ T ⁻¹' U
  have hO : IsOpen O := hW.inter (hU.preimage hT.continuous)
  have hKO : K ⊆ O := by
    intro y hy
    refine ⟨hKW hy, ?_⟩
    change T y ∈ U
    rw [hTf y hy]
    exact hKU hy
  obtain ⟨δ, hδ, hδO⟩ := hK.exists_cthickening_subset_open hO hKO
  let A := cthickening δ K
  let V := thickening δ K
  let K' := T '' A
  have hVA : V ⊆ A := thickening_subset_cthickening δ K
  have hVU : V ⊆ U := fun y hy => (hWprop y (hδO (hVA hy)).1).2
  refine ⟨V, K', T, C, isOpen_thickening, self_subset_thickening hδ K,
    hVU, (fun y hy => (hWprop y (hδO (hVA hy)).1).1), hT, hTs, hC, hCb,
    hK.cthickening.image hT.continuous, ?_, ?_, ?_, hTf⟩
  · rintro y ⟨x, hx, rfl⟩
    exact (hδO hx).2
  · rintro y ⟨x, hx, rfl⟩
    have hxW := hWprop x (hδO hx).1
    exact ⟨x, hxW.2, hxW.1.symm⟩
  · intro y hy
    exact mem_image_of_mem T (hVA hy)

end ContDiffOn
