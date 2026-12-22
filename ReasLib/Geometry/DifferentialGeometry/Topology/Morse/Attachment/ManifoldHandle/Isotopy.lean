/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Topology.Morse.Attachment.ManifoldHandle.Rounding
import ReasLib.Geometry.DifferentialGeometry.Bundle.TangentSpace

/-! # Rounded defining functions and the sublevel isotopy

Realize the rounded regions as sublevels of smooth functions. Interpolate between the rounded
function and a translate of the original Morse function and control critical points in the
strip around level zero. -/

namespace DifferentialGeometry.Topology.Morse

open DifferentialGeometry.Topology.Handle
open scoped _root_.Topology _root_.Manifold ContDiff

noncomputable section

namespace ManifoldCellAttachment

open CellAttachment

noncomputable def morseRoundedFunction {m k : ℕ} (hk : k ≤ m + 1) (c ε r δ R₀ R₁ : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f) (x : M) : ℝ := by
  classical
  exact if hx : x ∈ data.χ '' {y : MorseModel (m + 1) | morseNorm (m + 1) y ≤ R₁} then
    CellAttachment.modelRoundedFunction hk c ε r δ R₀ R₁ (data.χ.symm x)
  else f x + ε

theorem morseRoundedFunction_eq_model_of_mem_closedBall {m k : ℕ} (hk : k ≤ m + 1)
    (c ε r δ R₀ R₁ : ℝ) {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M]
    [ChartedSpace H M] {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    {x : M} (hx : x ∈ data.χ '' {y : MorseModel (m + 1) | morseNorm (m + 1) y ≤ R₁}) :
    morseRoundedFunction hk c ε r δ R₀ R₁ data x =
      CellAttachment.modelRoundedFunction hk c ε r δ R₀ R₁ (data.χ.symm x) := by
  dsimp [morseRoundedFunction]
  rw [ite_eq_left hx]

theorem morseRoundedFunction_eq_f_add_eps_of_not_mem_closedBall {m k : ℕ} (hk : k ≤ m + 1)
    (c ε r δ R₀ R₁ : ℝ) {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M]
    [ChartedSpace H M] {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    {x : M} (hx : x ∉ data.χ '' {y : MorseModel (m + 1) | morseNorm (m + 1) y ≤ R₁}) :
    morseRoundedFunction hk c ε r δ R₀ R₁ data x = f x + ε := by
  dsimp [morseRoundedFunction]
  rw [ite_eq_right hx]

theorem morseRoundedFunction_handleRoundEmbedding_eq_modelAttachedFunction {m k : ℕ} (hk : k ≤ m + 1)
    (c ε r δ θ R₀' R₁' : ℝ) {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M]
    [ChartedSpace H M] {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hε : 0 < ε) (hδ : 0 < δ) (hθ : 0 < θ) (hδr : δ < r ^ 2) (hθr : θ < r ^ 2)
    (hr : 0 < r) (hR : R₀' < R₁') (hR0' : 0 ≤ R₀')
    (hbig' : 2 * (r ^ 2 + 2 * ε + δ) ≤ R₀' ^ 2)
    (hR₁₂R : R₁' ≤ data.R)
    (d : StandardHandle k (m + 1 - k)) :
    morseRoundedFunction hk c ε r δ R₀' R₁' data
        (handleRoundEmbedding hk c ε r δ θ data d) =
      modelAttachedFunction hk c ε r δ (modelHandleRoundMap hk ε r δ θ d) := by
  have hnorm : morseNorm (m + 1) (modelHandleRoundMap hk ε r δ θ d) ≤ R₀' := by
    have hle := modelHandleRoundMap_norm_le hk ε r δ θ hε hδ hθ hδr hθr hr d
    have hsqrt : Real.sqrt (2 * ε + 2 * r ^ 2) ≤ R₀' := by
      have h1 : 2 * ε + 2 * r ^ 2 ≤ 2 * (r ^ 2 + 2 * ε + δ) := by nlinarith only [hε, hδ]
      have h2 := Real.sqrt_le_sqrt h1
      have h3 : Real.sqrt (2 * (r ^ 2 + 2 * ε + δ)) ≤ R₀' := by
        exact le_trans (Real.sqrt_le_sqrt hbig') (by
          rw [Real.sqrt_sq_eq_abs]
          exact le_of_eq (abs_of_nonneg hR0'))
      exact le_trans h2 h3
    exact le_trans hle hsqrt
  have hsrc : modelHandleRoundMap hk ε r δ θ d ∈ data.χ.source :=
    data.closedBall_subset_source (modelHandleRoundMap hk ε r δ θ d) (le_trans hnorm (le_trans (le_of_lt hR) hR₁₂R))
  have hball : handleRoundEmbedding hk c ε r δ θ data d ∈
      data.χ '' {y : MorseModel (m + 1) | morseNorm (m + 1) y ≤ R₁'} := by
    dsimp [handleRoundEmbedding]
    refine ⟨modelHandleRoundMap hk ε r δ θ d, ?_, rfl⟩
    exact le_trans hnorm (le_of_lt hR)
  have heq₁ := morseRoundedFunction_eq_model_of_mem_closedBall hk c ε r δ R₀' R₁' data hball
  have heq₂ : modelRoundedFunction hk c ε r δ R₀' R₁' (modelHandleRoundMap hk ε r δ θ d) =
      modelAttachedFunction hk c ε r δ (modelHandleRoundMap hk ε r δ θ d) :=
    modelRoundedFunction_eq_attached_of_norm_le hk c ε r δ R₀' R₁' hR hR0' hnorm
  rw [heq₁]
  dsimp [handleRoundEmbedding]
  rw [data.χ.left_inv hsrc]
  rw [heq₂]

theorem handleRoundEmbedding_roundedFunction_eq_c_of_cocore_eq_one {m k : ℕ} (hk : k ≤ m + 1)
    (c ε r δ θ R₀' R₁' : ℝ) {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M]
    [ChartedSpace H M] {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hε : 0 < ε) (hδ : 0 < δ) (hθ : 0 < θ) (hδr : δ < r ^ 2) (hθr : θ < r ^ 2)
    (hr : 0 < r) (hR : R₀' < R₁') (hR0' : 0 ≤ R₀')
    (hbig' : 2 * (r ^ 2 + 2 * ε + δ) ≤ R₀' ^ 2)
    (hR₁₂R : R₁' ≤ data.R)
    (d : StandardHandle k (m + 1 - k))
    (hp : ‖(d.2 : EuclideanSpace ℝ (Fin (m + 1 - k)))‖ = 1) :
    morseRoundedFunction hk c ε r δ R₀' R₁' data
        (handleRoundEmbedding hk c ε r δ θ data d) = c := by
  rw [morseRoundedFunction_handleRoundEmbedding_eq_modelAttachedFunction hk c ε r δ θ R₀' R₁' data
    hε hδ hθ hδr hθr hr hR hR0' hbig' hR₁₂R d]
  exact modelHandleRoundMap_attachedFunction_eq_c_of_cocore_eq_one hk c ε r δ θ hε hδ hθ hδr hθr hr d hp

theorem handleRoundEmbedding_roundedFunction_lt_c_of_cocore_lt_one {m k : ℕ} (hk : k ≤ m + 1)
    (c ε r δ θ R₀' R₁' : ℝ) {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M]
    [ChartedSpace H M] {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hε : 0 < ε) (hδ : 0 < δ) (hθ : 0 < θ) (hδr : δ < r ^ 2) (hθr : θ < r ^ 2)
    (hr : 0 < r) (hR : R₀' < R₁') (hR0' : 0 ≤ R₀')
    (hbig' : 2 * (r ^ 2 + 2 * ε + δ) ≤ R₀' ^ 2)
    (hR₁₂R : R₁' ≤ data.R)
    (d : StandardHandle k (m + 1 - k))
    (hp : ‖(d.2 : EuclideanSpace ℝ (Fin (m + 1 - k)))‖ < 1) :
    morseRoundedFunction hk c ε r δ R₀' R₁' data
        (handleRoundEmbedding hk c ε r δ θ data d) < c := by
  rw [morseRoundedFunction_handleRoundEmbedding_eq_modelAttachedFunction hk c ε r δ θ R₀' R₁' data
    hε hδ hθ hδr hθr hr hR hR0' hbig' hR₁₂R d]
  exact modelHandleRoundMap_attachedFunction_lt_c_of_cocore_lt_one hk c ε r δ θ hε hδ hθ hδr hθr hr d hp

noncomputable def morseCapRoundedLowerFunction {m k : ℕ} (hk : k ≤ m + 1)
    (c ε r δ θ R₀ R₁ : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f) (x : M) : ℝ := by
  classical
  exact if hx : x ∈ data.χ '' {y : MorseModel (m + 1) | morseNorm (m + 1) y ≤ R₁} then
    CellAttachment.modelCapRoundedLowerFunction hk c ε r δ θ R₀ R₁ (data.χ.symm x)
  else f x + ε

theorem morseCapRoundedLowerFunction_eq_model_of_mem_closedBall {m k : ℕ} (hk : k ≤ m + 1)
    (c ε r δ θ R₀ R₁ : ℝ) {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M]
    [ChartedSpace H M] {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    {x : M} (hx : x ∈ data.χ '' {y : MorseModel (m + 1) | morseNorm (m + 1) y ≤ R₁}) :
    morseCapRoundedLowerFunction hk c ε r δ θ R₀ R₁ data x =
      CellAttachment.modelCapRoundedLowerFunction hk c ε r δ θ R₀ R₁ (data.χ.symm x) := by
  dsimp [morseCapRoundedLowerFunction]
  rw [ite_eq_left hx]

theorem morseCapRoundedLowerFunction_eq_f_add_eps_of_not_mem_closedBall {m k : ℕ} (hk : k ≤ m + 1)
    (c ε r δ θ R₀ R₁ : ℝ) {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M]
    [ChartedSpace H M] {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    {x : M} (hx : x ∉ data.χ '' {y : MorseModel (m + 1) | morseNorm (m + 1) y ≤ R₁}) :
    morseCapRoundedLowerFunction hk c ε r δ θ R₀ R₁ data x = f x + ε := by
  dsimp [morseCapRoundedLowerFunction]
  rw [ite_eq_right hx]

theorem morseCapRoundedLowerFunction_eq_model_of_mem_openBall {m k : ℕ} (hk : k ≤ m + 1)
    (c ε r δ θ R₀ R₁ R₁' : ℝ) {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M]
    [ChartedSpace H M] {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hR : R₀ < R₁) (hR0 : 0 ≤ R₀) (hR₁₂ : R₁ < R₁')
    (hR₁₂R : R₁' ≤ data.R)
    {x : M} (hx : x ∈ data.χ '' {y : MorseModel (m + 1) | morseNorm (m + 1) y < R₁'}) :
    morseCapRoundedLowerFunction hk c ε r δ θ R₀ R₁ data x =
      CellAttachment.modelCapRoundedLowerFunction hk c ε r δ θ R₀ R₁ (data.χ.symm x) := by
  classical
  rcases hx with ⟨y, hy, hxy⟩
  have hsrc : y ∈ data.χ.source := data.closedBall_subset_source y (le_of_lt (lt_of_lt_of_le hy hR₁₂R))
  have hsymm : data.χ.symm x = y := by
    rw [← hxy]
    exact data.χ.left_inv hsrc
  by_cases hy₁ : morseNorm (m + 1) y ≤ R₁
  · have heq := morseCapRoundedLowerFunction_eq_model_of_mem_closedBall hk c ε r δ θ R₀ R₁ data ⟨y, hy₁, hxy⟩
    rw [heq, hsymm]
  · have hy₁' : R₁ < morseNorm (m + 1) y := lt_of_not_ge hy₁
    have hyR : morseNorm (m + 1) y ≤ data.R := le_of_lt (lt_of_lt_of_le hy hR₁₂R)
    have hf : f x = morseNormalForm hk c y := by
      rw [← hxy]
      exact data.normalForm_on y hyR
    have hnot : x ∉ data.χ '' {y : MorseModel (m + 1) | morseNorm (m + 1) y ≤ R₁} := by
      intro hx'
      rcases hx' with ⟨z, hz, hxz⟩
      have hzinj : z = y := data.χ.injOn
        (data.closedBall_subset_source z (le_trans hz (le_trans (le_of_lt hR₁₂) hR₁₂R))) hsrc
        (hxz.trans hxy.symm)
      rw [hzinj] at hz
      exact (not_lt_of_ge hz) hy₁'
    have heq := morseCapRoundedLowerFunction_eq_f_add_eps_of_not_mem_closedBall hk c ε r δ θ R₀ R₁ data hnot
    rw [heq]
    rw [hf]
    rw [hsymm]
    exact (CellAttachment.modelCapRoundedLowerFunction_eq_morse_add_eps_of_norm_ge hk c ε r δ θ R₀ R₁
      hR hR0 (le_of_lt hy₁')).symm

theorem morseRoundedFunction_eq_model_of_mem_openBall {m k : ℕ} (hk : k ≤ m + 1) (c ε r δ R₀ R₁ R₁' : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hR : R₀ < R₁) (hR0 : 0 ≤ R₀) (hR₁₂ : R₁ < R₁')
    (hR₁₂R : R₁' ≤ data.R)
    {x : M} (hx : x ∈ data.χ '' {y : MorseModel (m + 1) | morseNorm (m + 1) y < R₁'}) :
    morseRoundedFunction hk c ε r δ R₀ R₁ data x =
      CellAttachment.modelRoundedFunction hk c ε r δ R₀ R₁ (data.χ.symm x) := by
  classical
  rcases hx with ⟨y, hy, hxy⟩
  have hsrc : y ∈ data.χ.source := data.closedBall_subset_source y (le_of_lt (lt_of_lt_of_le hy hR₁₂R))
  have hsymm : data.χ.symm x = y := by
    rw [← hxy]
    exact data.χ.left_inv hsrc
  by_cases hy₁ : morseNorm (m + 1) y ≤ R₁
  · have heq := morseRoundedFunction_eq_model_of_mem_closedBall hk c ε r δ R₀ R₁ data ⟨y, hy₁, hxy⟩
    rw [heq, hsymm]
  · have hy₁' : R₁ < morseNorm (m + 1) y := lt_of_not_ge hy₁
    have hyR : morseNorm (m + 1) y ≤ data.R := le_of_lt (lt_of_lt_of_le hy hR₁₂R)
    have hf : f x = morseNormalForm hk c y := by
      rw [← hxy]
      exact data.normalForm_on y hyR
    have hnot : x ∉ data.χ '' {y : MorseModel (m + 1) | morseNorm (m + 1) y ≤ R₁} := by
      intro hx'
      rcases hx' with ⟨z, hz, hxz⟩
      have hzinj : z = y := data.χ.injOn
        (data.closedBall_subset_source z (le_trans hz (le_trans (le_of_lt hR₁₂) hR₁₂R))) hsrc
        (hxz.trans hxy.symm)
      rw [hzinj] at hz
      exact (not_lt_of_ge hz) hy₁'
    have heq := morseRoundedFunction_eq_f_add_eps_of_not_mem_closedBall hk c ε r δ R₀ R₁ data hnot
    rw [heq]
    rw [hf]
    rw [hsymm]
    exact (CellAttachment.modelRoundedFunction_eq_morse_add_eps_of_norm_ge hk c ε r δ R₀ R₁
      hR hR0 (le_of_lt hy₁')).symm

theorem contMDiff_morseCapRoundedLowerFunction {m k : ℕ} (hk : k ≤ m + 1)
    (c ε r δ θ R₀ R₁ R₁' : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hf : ContMDiff I 𝓘(ℝ, ℝ) (↑(⊤ : ℕ∞) : WithTop ℕ∞) f)
    (hθ : 0 < θ) (hδ : 0 < δ) (hδr : δ < r ^ 2) (hθr : θ < r ^ 2)
    (hR : R₀ < R₁) (hR0 : 0 ≤ R₀)
    (hR₁₂ : R₁ < R₁') (hR₁₂R : R₁' ≤ data.R) (hR₁₂R' : R₁' ≤ data.smoothRadius) :
    ContMDiff I 𝓘(ℝ, ℝ) (↑(⊤ : ℕ∞) : WithTop ℕ∞)
      (morseCapRoundedLowerFunction hk c ε r δ θ R₀ R₁ data) := by
  classical
  let ball : Set (MorseModel (m + 1)) := {y : MorseModel (m + 1) | morseNorm (m + 1) y < R₁'}
  let closedBall : Set (MorseModel (m + 1)) := {y : MorseModel (m + 1) | morseNorm (m + 1) y ≤ R₁}
  have hcontNorm : Continuous (fun y : MorseModel (m + 1) => morseNorm (m + 1) y) := by
    dsimp [morseNorm]
    exact continuous_norm.comp (PiLp.continuous_toLp (p := (2 : ENNReal)) (β := fun _ : Fin (m + 1) => ℝ))
  have hball_open : IsOpen ball := by
    dsimp [ball]
    exact isOpen_lt hcontNorm continuous_const
  have hball_source : ball ⊆ data.χ.source := by
    intro y hy
    dsimp [ball] at hy
    exact data.closedBall_subset_source y (le_of_lt (lt_of_lt_of_le hy hR₁₂R))
  have hball_sub : ball ⊆ Metric.ball (0 : MorseModel (m + 1)) data.smoothRadius := by
    intro y hy
    dsimp [ball] at hy
    exact Metric.mem_ball.mpr (by
      simpa [dist_zero_right, dist_eq_norm] using
        lt_of_le_of_lt (morseNorm_piNorm_le y) (lt_of_lt_of_le hy hR₁₂R'))
  have hU₁ : IsOpen (data.χ '' ball) := by
    exact data.χ.isOpen_image_of_subset_source hball_open hball_source
  have hU₂ : IsOpen (data.χ '' closedBall)ᶜ := by
    have hclosed : IsClosed (data.χ '' closedBall) := by
      have hbounded : Bornology.IsBounded closedBall := by
        rw [Metric.isBounded_iff]
        refine ⟨2 * R₁, ?_⟩
        intro x hx y hy
        have hx' : morseNorm (m + 1) x ≤ R₁ := by
          dsimp [closedBall] at hx
          exact hx
        have hy' : morseNorm (m + 1) y ≤ R₁ := by
          dsimp [closedBall] at hy
          exact hy
        rw [dist_eq_norm]
        have hle : ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le _ _
        have hxle : ‖x‖ ≤ R₁ := le_trans (morseNorm_piNorm_le x) hx'
        have hyle : ‖y‖ ≤ R₁ := le_trans (morseNorm_piNorm_le y) hy'
        nlinarith only [hxle, hyle, hle]
      have hclosed' : IsClosed closedBall := by
        have hpre : IsClosed ((fun y : MorseModel (m + 1) => morseNorm (m + 1) y) ⁻¹' Set.Iic R₁) :=
          by simpa using (hcontNorm.continuousOn.preimage_isClosed_of_isClosed isClosed_univ isClosed_Iic)
        have hset : closedBall = (fun y : MorseModel (m + 1) => morseNorm (m + 1) y) ⁻¹' Set.Iic R₁ := by
          ext y
          dsimp [closedBall]
          exact Iff.rfl
        rw [hset]
        exact hpre
      have hcmp : IsCompact closedBall := Metric.isCompact_iff_isClosed_bounded.2 ⟨hclosed', hbounded⟩
      have hcmpimg : IsCompact (data.χ '' closedBall) :=
        hcmp.image_of_continuousOn (data.χ.continuousOn.mono (by
        intro y hy
        dsimp [closedBall] at hy
        exact data.closedBall_subset_source y (le_trans hy (le_trans (le_of_lt hR₁₂) hR₁₂R))))
      exact hcmpimg.isClosed
    exact isOpen_compl_iff.mpr hclosed
  have h₁ : ContMDiffOn I 𝓘(ℝ, ℝ) (↑(⊤ : ℕ∞) : WithTop ℕ∞)
      (morseCapRoundedLowerFunction hk c ε r δ θ R₀ R₁ data) (data.χ '' ball) := by
    have hsymm : ContMDiffOn I 𝓘(ℝ, MorseModel (m + 1)) (↑(⊤ : ℕ∞) : WithTop ℕ∞) data.χ.symm
        (data.χ '' Metric.ball (0 : MorseModel (m + 1)) data.smoothRadius) :=
      data.symm_contMDiffOn
    have hsub : data.χ '' ball ⊆ data.χ '' Metric.ball (0 : MorseModel (m + 1)) data.smoothRadius := by
      intro x hx
      rcases hx with ⟨y, hy, hxy⟩
      refine ⟨y, hball_sub hy, hxy⟩
    have hsymm' : ContMDiffOn I 𝓘(ℝ, MorseModel (m + 1)) (↑(⊤ : ℕ∞) : WithTop ℕ∞) data.χ.symm
        (data.χ '' ball) :=
      hsymm.mono hsub
    have hmodel : ContMDiffOn 𝓘(ℝ, MorseModel (m + 1)) 𝓘(ℝ, ℝ) (↑(⊤ : ℕ∞) : WithTop ℕ∞)
        (CellAttachment.modelCapRoundedLowerFunction hk c ε r δ θ R₀ R₁) Set.univ := by
      exact (CellAttachment.contDiff_modelCapRoundedLowerFunction hk c ε r δ θ R₀ R₁ hθ hδ hδr hθr).contDiffOn.contMDiffOn
    have hcomp : ContMDiffOn I 𝓘(ℝ, ℝ) (↑(⊤ : ℕ∞) : WithTop ℕ∞)
        (fun x : M => CellAttachment.modelCapRoundedLowerFunction hk c ε r δ θ R₀ R₁ (data.χ.symm x))
        (data.χ '' ball) :=
      hmodel.comp hsymm' (by intro x hx; trivial)
    exact hcomp.congr (by
      intro x hx
      exact (morseCapRoundedLowerFunction_eq_model_of_mem_openBall hk c ε r δ θ R₀ R₁ R₁' data hR hR0 hR₁₂
        hR₁₂R hx))
  have h₂ : ContMDiffOn I 𝓘(ℝ, ℝ) (↑(⊤ : ℕ∞) : WithTop ℕ∞)
      (morseCapRoundedLowerFunction hk c ε r δ θ R₀ R₁ data) (data.χ '' closedBall)ᶜ := by
    have hfε : ContMDiff I 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (fun x : M => f x + ε) := by
      exact (hf.add (contMDiff_const : ContMDiff I 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (fun _ : M => ε))).congr
        (fun _ => rfl)
    exact (hfε.contMDiffOn.congr (by
      intro x hx
      exact (morseCapRoundedLowerFunction_eq_f_add_eps_of_not_mem_closedBall hk c ε r δ θ R₀ R₁ data hx)))
  have hcover : (data.χ '' ball) ∪ (data.χ '' closedBall)ᶜ = Set.univ := by
    ext x
    constructor
    · intro hx
      trivial
    · intro hx
      by_cases hc : x ∈ data.χ '' closedBall
      · left
        rcases hc with ⟨z, hz, hxz⟩
        change morseNorm (m + 1) z ≤ R₁ at hz
        exact ⟨z, lt_of_le_of_lt hz hR₁₂, hxz⟩
      · right
        exact hc
  have hwhole : ContMDiffOn I 𝓘(ℝ, ℝ) (↑(⊤ : ℕ∞) : WithTop ℕ∞)
      (morseCapRoundedLowerFunction hk c ε r δ θ R₀ R₁ data) Set.univ := by
    rw [← hcover]
    exact h₁.union_of_isOpen h₂ hU₁ hU₂
  exact contMDiffOn_univ.mp hwhole

theorem sublevel_morseCapRoundedLowerFunction_eq_capRoundedLowerSublevel {m k : ℕ} (hk : k ≤ m + 1)
    (c ε r δ θ R₀ : ℝ) {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M]
    [ChartedSpace H M] {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hε : 0 < ε) (hδ : 0 < δ) (hθ : 0 < θ) (hδr : δ < r ^ 2)
    (hR0 : 0 ≤ R₀) (hR0lt : R₀ < data.R)
    (hbig : 2 * (r ^ 2 + 2 * ε + δ) ≤ R₀ ^ 2)
    (hRbig : r ^ 2 + 2 * ε + δ ≤ (data.R / 2) ^ 2) :
    {x : M | morseCapRoundedLowerFunction hk c ε r δ θ R₀ data.R data x ≤ c} =
      morseCapRoundedLowerSublevel hk c ε r δ θ data := by
  classical
  ext x
  constructor
  · intro hx
    change morseCapRoundedLowerFunction hk c ε r δ θ R₀ data.R data x ≤ c at hx
    by_cases hmem : x ∈ data.χ '' {y : MorseModel (m + 1) | morseNorm (m + 1) y ≤ data.R}
    · have hmem0 := hmem
      rcases hmem with ⟨y, hy, hxy⟩
      have hsrc : y ∈ data.χ.source := data.closedBall_subset_source y hy
      have hsymm : data.χ.symm x = y := by
        rw [← hxy]
        exact data.χ.left_inv hsrc
      have hvalx : CellAttachment.modelCapRoundedLowerFunction hk c ε r δ θ R₀ data.R
          (data.χ.symm x) ≤ c := by
        rwa [morseCapRoundedLowerFunction_eq_model_of_mem_closedBall hk c ε r δ θ R₀ data.R data hmem0] at hx
      have hval : CellAttachment.modelCapRoundedLowerFunction hk c ε r δ θ R₀ data.R y ≤ c := by
        rwa [hsymm] at hvalx
      left
      refine ⟨y, ?_, hxy⟩
      constructor
      · exact (CellAttachment.modelCapRoundedLowerFunction_le_c_iff_inner_le_c hk c ε r δ θ R₀ data.R
          hε hδ hθ hδr hR0lt hR0 hbig).mp hval
      · exact hy
    · have hnot := hmem
      have hfun : morseCapRoundedLowerFunction hk c ε r δ θ R₀ data.R data x = f x + ε :=
        morseCapRoundedLowerFunction_eq_f_add_eps_of_not_mem_closedBall hk c ε r δ θ R₀ data.R data hnot
      right
      constructor
      · have hx' : f x + ε ≤ c := by rwa [hfun] at hx
        change f x ≤ c - ε
        nlinarith
      · intro hcb
        rcases hcb.2 with ⟨y, hy, hxy⟩
        have hy' : y ∈ {z : MorseModel (m + 1) | morseNorm (m + 1) z ≤ data.R} := by
          change morseNorm (m + 1) y ≤ data.R
          exact le_of_lt hy
        exact hnot ⟨y, hy', hxy⟩
  · intro hx
    rcases hx with hx | hx
    · rcases hx with ⟨y, hy, hxy⟩
      have hsrc : y ∈ data.χ.source := data.closedBall_subset_source y hy.2
      have hsymm : data.χ.symm x = y := by
        rw [← hxy]
        exact data.χ.left_inv hsrc
      have hmem : x ∈ data.χ '' {y : MorseModel (m + 1) | morseNorm (m + 1) y ≤ data.R} :=
        ⟨y, hy.2, hxy⟩
      change morseCapRoundedLowerFunction hk c ε r δ θ R₀ data.R data x ≤ c
      rw [morseCapRoundedLowerFunction_eq_model_of_mem_closedBall hk c ε r δ θ R₀ data.R data hmem]
      have hinner : CellAttachment.modelCapRoundedLowerFunctionInner hk c ε r δ θ y ≤ c := hy.1
      have hG : CellAttachment.modelCapRoundedLowerFunction hk c ε r δ θ R₀ data.R y ≤ c :=
        (CellAttachment.modelCapRoundedLowerFunction_le_c_iff_inner_le_c hk c ε r δ θ R₀ data.R
          hε hδ hθ hδr hR0lt hR0 hbig).mpr hinner
      simpa [hsymm] using hG
    · rcases hx with ⟨hflow, hcomp⟩
      have hflow' : f x ≤ c - ε := by simpa [sublevel] using hflow
      change morseCapRoundedLowerFunction hk c ε r δ θ R₀ data.R data x ≤ c
      by_cases hmem : x ∈ data.χ '' {y : MorseModel (m + 1) | morseNorm (m + 1) y ≤ data.R}
      · have hmem0 := hmem
        rcases hmem with ⟨y, hy, hxy⟩
        have hsrc : y ∈ data.χ.source := data.closedBall_subset_source y hy
        have hsymm : data.χ.symm x = y := by
          rw [← hxy]
          exact data.χ.left_inv hsrc
        have hnegl : r ^ 2 + 2 * ε + δ ≤ ‖negPart hk y‖ ^ 2 := by
          have hnegx := negPart_ge_of_mem_closedBall_not_core_ball_lower hk c ε r δ R₀ data hε hR0 hR0lt hbig hRbig hmem0 hflow' hcomp
          rwa [hsymm] at hnegx
        have hinner : CellAttachment.modelCapRoundedLowerFunctionInner hk c ε r δ θ y ≤ c := by
          have hlow : morseNormalForm hk c y ≤ c - ε := by
            rw [← hxy] at hflow'
            rw [data.normalForm_on y hy] at hflow'
            exact hflow'
          rw [CellAttachment.modelCapRoundedLowerFunctionInner_eq_morse_add_eps_of_negPart_large hk c ε r δ θ hθ hδ hnegl]
          nlinarith
        rw [morseCapRoundedLowerFunction_eq_model_of_mem_closedBall hk c ε r δ θ R₀ data.R data hmem0]
        have hG : CellAttachment.modelCapRoundedLowerFunction hk c ε r δ θ R₀ data.R y ≤ c :=
          (CellAttachment.modelCapRoundedLowerFunction_le_c_iff_inner_le_c hk c ε r δ θ R₀ data.R
            hε hδ hθ hδr hR0lt hR0 hbig).mpr hinner
        simpa [hsymm] using hG
      · rw [morseCapRoundedLowerFunction_eq_f_add_eps_of_not_mem_closedBall hk c ε r δ θ R₀ data.R data hmem]
        nlinarith

theorem contMDiff_morseRoundedFunction {m k : ℕ} (hk : k ≤ m + 1) (c ε r δ R₀ R₁ R₁' : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hf : ContMDiff I 𝓘(ℝ, ℝ) (↑(⊤ : ℕ∞) : WithTop ℕ∞) f)
    (hR : R₀ < R₁) (hR0 : 0 ≤ R₀)
    (hR₁₂ : R₁ < R₁') (hR₁₂R : R₁' ≤ data.R) (hR₁₂R' : R₁' ≤ data.smoothRadius) :
    ContMDiff I 𝓘(ℝ, ℝ) (↑(⊤ : ℕ∞) : WithTop ℕ∞)
      (morseRoundedFunction hk c ε r δ R₀ R₁ data) := by
  classical
  let ball : Set (MorseModel (m + 1)) := {y : MorseModel (m + 1) | morseNorm (m + 1) y < R₁'}
  let closedBall : Set (MorseModel (m + 1)) := {y : MorseModel (m + 1) | morseNorm (m + 1) y ≤ R₁}
  have hcontNorm : Continuous (fun y : MorseModel (m + 1) => morseNorm (m + 1) y) := by
    dsimp [morseNorm]
    exact continuous_norm.comp (PiLp.continuous_toLp (p := (2 : ENNReal)) (β := fun _ : Fin (m + 1) => ℝ))
  have hball_open : IsOpen ball := by
    dsimp [ball]
    exact isOpen_lt hcontNorm continuous_const
  have hball_source : ball ⊆ data.χ.source := by
    intro y hy
    dsimp [ball] at hy
    exact data.closedBall_subset_source y (le_of_lt (lt_of_lt_of_le hy hR₁₂R))
  have hball_sub : ball ⊆ Metric.ball (0 : MorseModel (m + 1)) data.smoothRadius := by
    intro y hy
    dsimp [ball] at hy
    exact Metric.mem_ball.mpr (by
      simpa [dist_zero_right, dist_eq_norm] using
        lt_of_le_of_lt (morseNorm_piNorm_le y) (lt_of_lt_of_le hy hR₁₂R'))
  have hU₁ : IsOpen (data.χ '' ball) := by
    exact data.χ.isOpen_image_of_subset_source hball_open hball_source
  have hU₂ : IsOpen (data.χ '' closedBall)ᶜ := by
    have hclosed : IsClosed (data.χ '' closedBall) := by
      have hbounded : Bornology.IsBounded closedBall := by
        rw [Metric.isBounded_iff]
        refine ⟨2 * R₁, ?_⟩
        intro x hx y hy
        have hx' : morseNorm (m + 1) x ≤ R₁ := by
          dsimp [closedBall] at hx
          exact hx
        have hy' : morseNorm (m + 1) y ≤ R₁ := by
          dsimp [closedBall] at hy
          exact hy
        rw [dist_eq_norm]
        have hle : ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le _ _
        have hxle : ‖x‖ ≤ R₁ := le_trans (morseNorm_piNorm_le x) hx'
        have hyle : ‖y‖ ≤ R₁ := le_trans (morseNorm_piNorm_le y) hy'
        nlinarith only [hxle, hyle, hle]
      have hclosed' : IsClosed closedBall := by
        have hpre : IsClosed ((fun y : MorseModel (m + 1) => morseNorm (m + 1) y) ⁻¹' Set.Iic R₁) :=
          by simpa using (hcontNorm.continuousOn.preimage_isClosed_of_isClosed isClosed_univ isClosed_Iic)
        have hset : closedBall = (fun y : MorseModel (m + 1) => morseNorm (m + 1) y) ⁻¹' Set.Iic R₁ := by
          ext y
          dsimp [closedBall]
          exact Iff.rfl
        rw [hset]
        exact hpre
      have hcmp : IsCompact closedBall := Metric.isCompact_iff_isClosed_bounded.2 ⟨hclosed', hbounded⟩
      have hcmpimg : IsCompact (data.χ '' closedBall) :=
        hcmp.image_of_continuousOn (data.χ.continuousOn.mono (by
        intro y hy
        dsimp [closedBall] at hy
        exact data.closedBall_subset_source y (le_trans hy (le_trans (le_of_lt hR₁₂) hR₁₂R))))
      exact hcmpimg.isClosed
    exact isOpen_compl_iff.mpr hclosed
  have h₁ : ContMDiffOn I 𝓘(ℝ, ℝ) (↑(⊤ : ℕ∞) : WithTop ℕ∞)
      (morseRoundedFunction hk c ε r δ R₀ R₁ data) (data.χ '' ball) := by
    have hsymm : ContMDiffOn I 𝓘(ℝ, MorseModel (m + 1)) (↑(⊤ : ℕ∞) : WithTop ℕ∞) data.χ.symm
        (data.χ '' Metric.ball (0 : MorseModel (m + 1)) data.smoothRadius) :=
      data.symm_contMDiffOn
    have hsub : data.χ '' ball ⊆ data.χ '' Metric.ball (0 : MorseModel (m + 1)) data.smoothRadius := by
      intro x hx
      rcases hx with ⟨y, hy, hxy⟩
      refine ⟨y, hball_sub hy, hxy⟩
    have hsymm' : ContMDiffOn I 𝓘(ℝ, MorseModel (m + 1)) (↑(⊤ : ℕ∞) : WithTop ℕ∞) data.χ.symm
        (data.χ '' ball) :=
      hsymm.mono hsub
    have hmodel : ContMDiffOn 𝓘(ℝ, MorseModel (m + 1)) 𝓘(ℝ, ℝ) (↑(⊤ : ℕ∞) : WithTop ℕ∞)
        (CellAttachment.modelRoundedFunction hk c ε r δ R₀ R₁) Set.univ := by
      exact (CellAttachment.contDiff_modelRoundedFunction hk c ε r δ R₀ R₁).contDiffOn.contMDiffOn
    have hcomp : ContMDiffOn I 𝓘(ℝ, ℝ) (↑(⊤ : ℕ∞) : WithTop ℕ∞)
        (fun x : M => CellAttachment.modelRoundedFunction hk c ε r δ R₀ R₁ (data.χ.symm x))
        (data.χ '' ball) :=
      hmodel.comp hsymm' (by intro x hx; trivial)
    exact hcomp.congr (by
      intro x hx
      exact (morseRoundedFunction_eq_model_of_mem_openBall hk c ε r δ R₀ R₁ R₁' data hR hR0 hR₁₂
        hR₁₂R hx))
  have h₂ : ContMDiffOn I 𝓘(ℝ, ℝ) (↑(⊤ : ℕ∞) : WithTop ℕ∞)
      (morseRoundedFunction hk c ε r δ R₀ R₁ data) (data.χ '' closedBall)ᶜ := by
    have hfε : ContMDiff I 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (fun x : M => f x + ε) := by
      exact (hf.add (contMDiff_const : ContMDiff I 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (fun _ : M => ε))).congr
        (fun _ => rfl)
    exact (hfε.contMDiffOn.congr (by
      intro x hx
      exact (morseRoundedFunction_eq_f_add_eps_of_not_mem_closedBall hk c ε r δ R₀ R₁ data hx)))
  have hcover : (data.χ '' ball) ∪ (data.χ '' closedBall)ᶜ = Set.univ := by
    ext x
    constructor
    · intro hx
      trivial
    · intro hx
      by_cases hc : x ∈ data.χ '' closedBall
      · left
        rcases hc with ⟨z, hz, hxz⟩
        change morseNorm (m + 1) z ≤ R₁ at hz
        exact ⟨z, lt_of_le_of_lt hz hR₁₂, hxz⟩
      · right
        exact hc
  have hwhole : ContMDiffOn I 𝓘(ℝ, ℝ) (↑(⊤ : ℕ∞) : WithTop ℕ∞)
      (morseRoundedFunction hk c ε r δ R₀ R₁ data) Set.univ := by
    rw [← hcover]
    exact h₁.union_of_isOpen h₂ hU₁ hU₂
  exact contMDiffOn_univ.mp hwhole

theorem modelSharpUnion_negPart_ge_of_norm_gt {m k : ℕ} (hk : k ≤ m + 1) (c ε r δ R₀ R₁ : ℝ)
    (hε : 0 ≤ ε) (hδ : 0 < δ) (hR0 : 0 ≤ R₀) (hR : R₀ < R₁)
    (hbig : 2 * (r ^ 2 + 2 * ε + δ) ≤ R₀ ^ 2) {y : MorseModel (m + 1)}
    (hy : y ∈ (modelAttachedRegion hk ε r δ : Set (MorseModel (m + 1))) ∪
      sublevel (morseNormalForm hk c) (c - ε))
    (hnorm : R₁ < morseNorm (m + 1) y) :
    r ^ 2 + 2 * ε + δ ≤ ‖negPart hk y‖ ^ 2 := by
  by_contra hnot
  have hlt : ‖negPart hk y‖ ^ 2 < r ^ 2 + 2 * ε + δ := lt_of_not_ge hnot
  rcases hy with hy | hy
  · have hnormle : morseNorm (m + 1) y ^ 2 < R₀ ^ 2 := by
      have h1 := modelAttached_norm_sq_lt_of_negPart_lt hk ε r δ hε hδ hy hlt
      nlinarith only [hbig, h1]
    have hle : morseNorm (m + 1) y ≤ R₀ := by
      have habs := sq_lt_sq.mp hnormle
      have hnon : 0 ≤ morseNorm (m + 1) y := by
        dsimp [morseNorm]
        exact norm_nonneg _
      rw [abs_of_nonneg hnon, abs_of_nonneg hR0] at habs
      exact le_of_lt habs
    exact (not_lt_of_ge (le_trans hle (le_of_lt hR))) hnorm
  · have hnormle : morseNorm (m + 1) y ^ 2 < R₀ ^ 2 := by
      have h1 := modelLowerSublevel_norm_sq_lt_of_negPart_lt hk c ε r δ hy hlt
      nlinarith only [h1, hbig, hε]
    have hle : morseNorm (m + 1) y ≤ R₀ := by
      have habs := sq_lt_sq.mp hnormle
      have hnon : 0 ≤ morseNorm (m + 1) y := by
        dsimp [morseNorm]
        exact norm_nonneg _
      rw [abs_of_nonneg hnon, abs_of_nonneg hR0] at habs
      exact le_of_lt habs
    exact (not_lt_of_ge (le_trans hle (le_of_lt hR))) hnorm

theorem modelAttached_lower_of_negPart_ge {m k : ℕ} (hk : k ≤ m + 1) (c ε r δ : ℝ)
    (hδ : 0 < δ) {y : MorseModel (m + 1)} (hy : y ∈ modelAttachedRegion hk ε r δ)
    (hneg : r ^ 2 + 2 * ε + δ ≤ ‖negPart hk y‖ ^ 2) :
    morseNormalForm hk c y ≤ c - ε := by
  dsimp [modelAttachedRegion] at hy
  have hcap : smoothCap ε r δ (‖negPart hk y‖ ^ 2) = ‖negPart hk y‖ ^ 2 - 2 * ε :=
    smoothCap_upper hδ hneg
  rw [morseNormalForm_split]
  nlinarith only [hy, hcap]

theorem sublevel_morseRoundedFunction_eq_roundedAttachment {m k : ℕ} (hk : k ≤ m + 1)
    (c ε r δ R₀ R₁ : ℝ) {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M]
    [ChartedSpace H M] {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hε : 0 < ε) (hδ : 0 < δ) (hR : R₀ < R₁) (hR0 : 0 ≤ R₀)
    (hbig : 2 * (r ^ 2 + 2 * ε + δ) ≤ R₀ ^ 2)
    (hRbig : r ^ 2 + 2 * ε + δ ≤ (data.R / 2) ^ 2)
    (hR₁big : 2 * (data.R / 2) ^ 2 - 2 * ε ≤ R₁ ^ 2)
    (hR₁₂R : R₁ ≤ data.R) :
    {x : M | morseRoundedFunction hk c ε r δ R₀ R₁ data x ≤ c} =
      morseRoundedAttachment hk c ε r δ data := by
  classical
  ext x
  constructor
  · intro hx
    by_cases hc : x ∈ data.χ '' {y : MorseModel (m + 1) | morseNorm (m + 1) y ≤ R₁}
    · have hc₀ := hc
      rcases hc with ⟨y, hy, hxy⟩
      have hsrc : y ∈ data.χ.source := data.closedBall_subset_source y (le_trans hy hR₁₂R)
      have hsymm : data.χ.symm x = y := by
        rw [← hxy]
        exact data.χ.left_inv hsrc
      have hval : CellAttachment.modelRoundedFunction hk c ε r δ R₀ R₁ (data.χ.symm x) ≤ c := by
        have heq := morseRoundedFunction_eq_model_of_mem_closedBall hk c ε r δ R₀ R₁ data hc₀
        change morseRoundedFunction hk c ε r δ R₀ R₁ data x ≤ c at hx
        rwa [heq] at hx
      have hmem : data.χ.symm x ∈
          (modelAttachedRegion hk ε r δ : Set (MorseModel (m + 1))) ∪
            {y : MorseModel (m + 1) | r ^ 2 + 2 * ε + δ ≤ ‖negPart hk y‖ ^ 2 ∧
              morseNormalForm hk c y ≤ c - ε} := by
        have hsub := CellAttachment.modelRoundedFunction_sublevel_eq_attached_union_lower
          hk c ε r δ R₀ R₁ hε hδ hR hR0 hbig
        rw [← hsub]
        exact hval
      rcases hmem with hatt | hlow
      · by_cases hneg : ‖negPart hk (data.χ.symm x)‖ < data.R / 2
        · left
          refine ⟨data.χ.symm x, ⟨hatt, ?_⟩, ?_⟩
          · simpa [hsymm] using hneg
          · have htgt : x ∈ data.χ.target := by
              rw [← hxy]
              exact data.χ.map_source hsrc
            exact data.χ.right_inv htgt
        · right
          have hneg' : data.R / 2 ≤ ‖negPart hk (data.χ.symm x)‖ := le_of_not_gt hneg
          have hnegl : r ^ 2 + 2 * ε + δ ≤ ‖negPart hk (data.χ.symm x)‖ ^ 2 := by
            have hsq : (data.R / 2) ^ 2 ≤ ‖negPart hk (data.χ.symm x)‖ ^ 2 := by
              have hnon : 0 ≤ ‖negPart hk (data.χ.symm x)‖ := norm_nonneg _
              have hR2 : 0 ≤ data.R / 2 := by nlinarith only [data.radius_pos]
              exact sq_le_sq.mpr (by
                rw [abs_of_nonneg hR2, abs_of_nonneg hnon]
                exact hneg')
            nlinarith only [hRbig, hsq]
          have hlow' : morseNormalForm hk c (data.χ.symm x) ≤ c - ε :=
            modelAttached_lower_of_negPart_ge hk c ε r δ hδ hatt hnegl
          constructor
          · rw [hsymm, ← data.normalForm_on y (le_trans hy hR₁₂R), hxy] at hlow'
            exact hlow'
          · intro hmem'
            rcases hmem'.1 with ⟨htgt, hnegp⟩
            exact (not_lt_of_ge hneg') hnegp
      · rcases hlow with ⟨hnegl, hlow'⟩
        by_cases hneg : ‖negPart hk (data.χ.symm x)‖ < data.R / 2
        · left
          refine ⟨data.χ.symm x, ⟨?_, ?_⟩, ?_⟩
          · dsimp [modelAttachedRegion]
            have hcap : smoothCap ε r δ (‖negPart hk (data.χ.symm x)‖ ^ 2) =
                ‖negPart hk (data.χ.symm x)‖ ^ 2 - 2 * ε :=
              smoothCap_upper hδ hnegl
            rw [morseNormalForm_split] at hlow'
            nlinarith only [hlow', hcap]
          · simpa [hsymm] using hneg
          · have htgt : x ∈ data.χ.target := by
              rw [← hxy]
              exact data.χ.map_source hsrc
            exact data.χ.right_inv htgt
        · right
          have hneg' : data.R / 2 ≤ ‖negPart hk (data.χ.symm x)‖ := le_of_not_gt hneg
          constructor
          · rw [hsymm, ← data.normalForm_on y (le_trans hy hR₁₂R), hxy] at hlow'
            exact hlow'
          · intro hmem'
            rcases hmem'.1 with ⟨htgt, hnegp⟩
            exact (not_lt_of_ge hneg') hnegp
    · have hval : f x + ε ≤ c := by
        have heq := morseRoundedFunction_eq_f_add_eps_of_not_mem_closedBall hk c ε r δ R₀ R₁ data hc
        change morseRoundedFunction hk c ε r δ R₀ R₁ data x ≤ c at hx
        rwa [heq] at hx
      have hlow : f x ≤ c - ε := by nlinarith
      right
      constructor
      · exact hlow
      · intro hmem'
        rcases hmem' with ⟨hcore, hball⟩
        rcases hcore with ⟨htgt, hnegp⟩
        rcases hball with ⟨y, hy, hxy⟩
        have hsrc : y ∈ data.χ.source := data.closedBall_subset_source y (le_of_lt hy)
        have hsymm : data.χ.symm x = y := by
          rw [← hxy]
          exact data.χ.left_inv hsrc
        have hlowy : morseNormalForm hk c y ≤ c - ε := by
          rwa [← data.normalForm_on y (le_of_lt hy), hxy]
        have hnormle : morseNorm (m + 1) y ≤ R₁ := by
          have hpos : ‖posPart hk y‖ ^ 2 ≤ ‖negPart hk y‖ ^ 2 - 2 * ε := by
            rw [morseNormalForm_split] at hlowy
            nlinarith only [hlowy]
          have hnorm2 : morseNorm (m + 1) y ^ 2 = ‖negPart hk y‖ ^ 2 + ‖posPart hk y‖ ^ 2 := by
            calc
              morseNorm (m + 1) y ^ 2 =
                  morseNorm (m + 1) (recombine hk (negPart hk y) (posPart hk y)) ^ 2 := by
                    rw [recombine_decompose hk y]
              _ = ‖negPart hk y‖ ^ 2 + ‖posPart hk y‖ ^ 2 :=
                morseNorm_recombine_sq hk (negPart hk y) (posPart hk y)
          have hneg2 : ‖negPart hk y‖ ^ 2 < (data.R / 2) ^ 2 := by
            rw [hsymm] at hnegp
            have hnon : 0 ≤ ‖negPart hk y‖ := norm_nonneg _
            have hR2 : 0 ≤ data.R / 2 := by nlinarith only [data.radius_pos]
            exact sq_lt_sq.mpr (by
              simpa [abs_of_nonneg hnon, abs_of_nonneg hR2] using hnegp)
          have hnormle2 : morseNorm (m + 1) y ^ 2 ≤ R₁ ^ 2 := by
            nlinarith only [hnorm2, hpos, hneg2, hR₁big, data.radius_pos]
          have habs := sq_le_sq.mp hnormle2
          have hnon : 0 ≤ morseNorm (m + 1) y := by
            dsimp [morseNorm]
            exact norm_nonneg _
          have hR₁0 : 0 ≤ R₁ := by nlinarith only [hR0, hR]
          rw [abs_of_nonneg hnon, abs_of_nonneg hR₁0] at habs
          exact habs
        exact hc ⟨y, hnormle, hxy⟩
  · intro hx
    rcases hx with hA | hB
    · rcases hA with ⟨y, hy, hxy⟩
      by_cases hle : morseNorm (m + 1) y ≤ R₁
      · have hsrc : y ∈ data.χ.source := data.closedBall_subset_source y (le_trans hle hR₁₂R)
        have hsymm : data.χ.symm x = y := by
          rw [← hxy]
          exact data.χ.left_inv hsrc
        have heq := morseRoundedFunction_eq_model_of_mem_closedBall hk c ε r δ R₀ R₁ data ⟨y, hle, hxy⟩
        change morseRoundedFunction hk c ε r δ R₀ R₁ data x ≤ c
        rw [heq]
        change data.χ.symm x ∈ {y : MorseModel (m + 1) |
          CellAttachment.modelRoundedFunction hk c ε r δ R₀ R₁ y ≤ c}
        have hsub := CellAttachment.modelRoundedFunction_sublevel_eq_attached_union_lower
          hk c ε r δ R₀ R₁ hε hδ hR hR0 hbig
        rw [hsub]
        exact Or.inl (by simpa [hsymm] using hy.1)
      · have hgt : R₁ < morseNorm (m + 1) y := lt_of_not_ge hle
        have hnegl : r ^ 2 + 2 * ε + δ ≤ ‖negPart hk y‖ ^ 2 :=
          modelSharpUnion_negPart_ge_of_norm_gt hk c ε r δ R₀ R₁ (le_of_lt hε) hδ hR0 hR hbig
            (Or.inl hy.1) hgt
        have hlow : morseNormalForm hk c y ≤ c - ε :=
          modelAttached_lower_of_negPart_ge hk c ε r δ hδ hy.1 hnegl
        have hnorm : morseNorm (m + 1) y ≤ data.R := by
          have hnormle : morseNorm (m + 1) y ^ 2 < data.R ^ 2 := by
            have hpos : ‖posPart hk y‖ ^ 2 ≤ ‖negPart hk y‖ ^ 2 - 2 * ε := by
              rw [morseNormalForm_split] at hlow
              nlinarith
            have hnorm2 : morseNorm (m + 1) y ^ 2 = ‖negPart hk y‖ ^ 2 + ‖posPart hk y‖ ^ 2 := by
              calc
                morseNorm (m + 1) y ^ 2 =
                    morseNorm (m + 1) (recombine hk (negPart hk y) (posPart hk y)) ^ 2 := by
                      rw [recombine_decompose hk y]
                _ = ‖negPart hk y‖ ^ 2 + ‖posPart hk y‖ ^ 2 :=
                  morseNorm_recombine_sq hk (negPart hk y) (posPart hk y)
            have hneglt : ‖negPart hk y‖ ^ 2 < (data.R / 2) ^ 2 := by
              have hnon : 0 ≤ ‖negPart hk y‖ := norm_nonneg _
              have hR2 : 0 ≤ data.R / 2 := by nlinarith only [data.radius_pos]
              exact sq_lt_sq.mpr (by
                simpa [abs_of_nonneg hnon, abs_of_nonneg hR2] using hy.2)
            nlinarith only [hnorm2, hpos, hneglt, hε, data.radius_pos]
          have habs := sq_lt_sq.mp hnormle
          have hnon : 0 ≤ morseNorm (m + 1) y := by
            dsimp [morseNorm]
            exact norm_nonneg _
          rw [abs_of_nonneg hnon, abs_of_nonneg (le_of_lt data.radius_pos)] at habs
          exact le_of_lt habs
        have hsrc : y ∈ data.χ.source := data.closedBall_subset_source y hnorm
        have hf : f x = morseNormalForm hk c y := by
          rw [← hxy]
          exact data.normalForm_on y hnorm
        have hnot : x ∉ data.χ '' {y : MorseModel (m + 1) | morseNorm (m + 1) y ≤ R₁} := by
          intro hx'
          rcases hx' with ⟨z, hz, hxz⟩
          have hzinj : z = y := data.χ.injOn (data.closedBall_subset_source z (le_trans hz hR₁₂R)) hsrc
            (hxz.trans hxy.symm)
          rw [hzinj] at hz
          exact (not_lt_of_ge hz) hgt
        have heq := morseRoundedFunction_eq_f_add_eps_of_not_mem_closedBall hk c ε r δ R₀ R₁ data hnot
        change morseRoundedFunction hk c ε r δ R₀ R₁ data x ≤ c
        rw [heq, hf]
        nlinarith
    · rcases hB with ⟨hlow, hnot⟩
      by_cases hc : x ∈ data.χ '' {y : MorseModel (m + 1) | morseNorm (m + 1) y ≤ R₁}
      · have hc₀ := hc
        rcases hc with ⟨y, hy, hxy⟩
        have hsrc : y ∈ data.χ.source := data.closedBall_subset_source y (le_trans hy hR₁₂R)
        have hsymm : data.χ.symm x = y := by
          rw [← hxy]
          exact data.χ.left_inv hsrc
        have hnorm : morseNorm (m + 1) y ≤ data.R := le_trans hy hR₁₂R
        have hlow' : morseNormalForm hk c y ≤ c - ε := by
          rwa [← data.normalForm_on y hnorm, hxy]
        have hnegl : r ^ 2 + 2 * ε + δ ≤ ‖negPart hk y‖ ^ 2 := by
          by_contra hnotneg
          have hlt : ‖negPart hk y‖ ^ 2 < r ^ 2 + 2 * ε + δ := lt_of_not_ge hnotneg
          have hnegp : ‖negPart hk y‖ < data.R / 2 := by
            have hlt2 : ‖negPart hk y‖ ^ 2 < (data.R / 2) ^ 2 := lt_of_lt_of_le hlt hRbig
            have hnon : 0 ≤ ‖negPart hk y‖ := norm_nonneg _
            have hR2 : 0 ≤ data.R / 2 := by nlinarith only [data.radius_pos]
            simpa [abs_of_nonneg hnon, abs_of_nonneg hR2] using (sq_lt_sq.mp hlt2)
          have hcore : x ∈ morseChartCoreBallImage hk c data := by
            dsimp [morseChartCoreBallImage]
            constructor
            · simpa [← hxy] using (data.χ.map_source hsrc)
            · have hlinv : data.χ.symm x = y := by
                rw [← hxy]
                exact data.χ.left_inv hsrc
              simpa [hlinv] using hnegp
          have hball : x ∈ data.χ '' {y : MorseModel (m + 1) | morseNorm (m + 1) y < data.R} := by
            refine ⟨y, ?_, hxy⟩
            have hb := modelLowerSublevel_norm_sq_lt_of_negPart_lt hk c ε r δ hlow' hlt
            have hnormle : morseNorm (m + 1) y ^ 2 < data.R ^ 2 := by
              nlinarith only [hb, hRbig, hε, data.radius_pos]
            have habs := sq_lt_sq.mp hnormle
            have hnon : 0 ≤ morseNorm (m + 1) y := by
              dsimp [morseNorm]
              exact norm_nonneg _
            rw [abs_of_nonneg hnon, abs_of_nonneg (le_of_lt data.radius_pos)] at habs
            exact habs
          exact hnot ⟨hcore, hball⟩
        have heq := morseRoundedFunction_eq_model_of_mem_closedBall hk c ε r δ R₀ R₁ data hc₀
        change morseRoundedFunction hk c ε r δ R₀ R₁ data x ≤ c
        rw [heq]
        change data.χ.symm x ∈ {y : MorseModel (m + 1) |
          CellAttachment.modelRoundedFunction hk c ε r δ R₀ R₁ y ≤ c}
        have hsub := CellAttachment.modelRoundedFunction_sublevel_eq_attached_union_lower
          hk c ε r δ R₀ R₁ hε hδ hR hR0 hbig
        rw [hsub]
        exact Or.inr ⟨by simpa [hsymm] using hnegl, by simpa [hsymm] using hlow'⟩
      · have heq := morseRoundedFunction_eq_f_add_eps_of_not_mem_closedBall hk c ε r δ R₀ R₁ data hc
        change morseRoundedFunction hk c ε r δ R₀ R₁ data x ≤ c
        rw [heq]
        have hlow' : f x ≤ c - ε := hlow
        nlinarith only [hlow']

lemma morseRoundedFunction_notCritical_of_chartComp {m k : ℕ} (hk : k ≤ m + 1) (c ε r δ R₀ R₁ : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (F : MorseModel (m + 1) → ℝ) (hF : ContDiff ℝ (⊤ : ℕ∞) F)
    {x : M} {y : MorseModel (m + 1)} (hy : data.χ.symm x = y)
    (hxmem : x ∈ data.χ.target)
    (hyR : morseNorm (m + 1) y < data.smoothRadius) (hyRs : morseNorm (m + 1) y < data.R)
    (hFder : fderiv ℝ F y ≠ 0)
    (hlocal : Filter.Eventually (fun z : M => morseRoundedFunction hk c ε r δ R₀ R₁ data z = F (data.χ.symm z)) (nhds x)) :
    ¬ IsCriticalPointAt I (morseRoundedFunction hk c ε r δ R₀ R₁ data) x := by
  let g : M → ℝ := morseRoundedFunction hk c ε r δ R₀ R₁ data
  intro hcrit
  change mfderiv I 𝓘(ℝ, ℝ) g x = 0 at hcrit
  have hsrc : y ∈ data.χ.source := data.closedBall_subset_source y (le_of_lt hyRs)
  have hχy : data.χ y = x := by
    simpa [hy] using (data.χ.right_inv hxmem)
  have hyRball : y ∈ Metric.ball (0 : MorseModel (m + 1)) data.smoothRadius := by
    rw [Metric.mem_ball, dist_zero_right]
    exact lt_of_le_of_lt (morseNorm_piNorm_le y) hyR
  have hxball : x ∈ data.χ '' (data.χ.source ∩ Metric.ball (0 : MorseModel (m + 1)) data.smoothRadius) := by
    exact ⟨y, ⟨hsrc, hyRball⟩, hχy⟩
  have hopen' : IsOpen (data.χ '' (data.χ.source ∩ Metric.ball (0 : MorseModel (m + 1)) data.smoothRadius)) := by
    exact data.χ.isOpen_image_of_subset_source (data.χ.open_source.inter Metric.isOpen_ball) Set.inter_subset_left
  have hsub' : data.χ '' (data.χ.source ∩ Metric.ball (0 : MorseModel (m + 1)) data.smoothRadius) ⊆
      data.χ '' Metric.ball (0 : MorseModel (m + 1)) data.smoothRadius := by
    intro z hz
    rcases hz with ⟨w, hw, hzw⟩
    exact ⟨w, hw.2, hzw⟩
  have hχinv : MDifferentiableAt I 𝓘(ℝ, MorseModel (m + 1)) data.χ.symm x := by
    have hmd : ContMDiffAt I 𝓘(ℝ, MorseModel (m + 1)) (↑(⊤ : ℕ∞) : WithTop ℕ∞) data.χ.symm x :=
      (data.symm_contMDiffOn.mono hsub' x hxball).contMDiffAt (hopen'.mem_nhds hxball)
    exact hmd.mdifferentiableAt (by simp)
  have hχ : MDifferentiableAt 𝓘(ℝ, MorseModel (m + 1)) I data.χ y := by
    have hmd : ContMDiffAt 𝓘(ℝ, MorseModel (m + 1)) I (↑(⊤ : ℕ∞) : WithTop ℕ∞) data.χ y :=
      (data.contMDiffOn y hyRball).contMDiffAt (Metric.isOpen_ball.mem_nhds hyRball)
    exact hmd.mdifferentiableAt (by simp)
  have hFmd : MDifferentiableAt 𝓘(ℝ, MorseModel (m + 1)) 𝓘(ℝ, ℝ) F y := by
    exact (contMDiff_iff_contDiff.mpr hF).contMDiffAt.mdifferentiableAt (by simp)
  have hcomp1 : mfderiv I 𝓘(ℝ, ℝ) (fun z : M => F (data.χ.symm z)) x =
      (fderiv ℝ F y).comp (mfderiv I 𝓘(ℝ, MorseModel (m + 1)) data.χ.symm x) := by
    have hm := mfderiv_comp (x := x) (f := data.χ.symm) (g := F) (hf := hχinv) (hg := by simpa [hy])
    change mfderiv I 𝓘(ℝ, ℝ) (F ∘ data.χ.symm) x =
      (fderiv ℝ F y).comp (mfderiv I 𝓘(ℝ, MorseModel (m + 1)) data.χ.symm x)
    rw [hm, hy, mfderiv_eq_fderiv]
    rfl
  have hge : mfderiv I 𝓘(ℝ, ℝ) g x = mfderiv I 𝓘(ℝ, ℝ) (fun z : M => F (data.χ.symm z)) x :=
    Filter.EventuallyEq.mfderiv_eq (I := I) (I' := 𝓘(ℝ, ℝ)) (x := x) (f₁ := g)
      (f := fun z : M => F (data.χ.symm z)) (by simpa [g])
  have hzero : (fderiv ℝ F y).comp (mfderiv I 𝓘(ℝ, MorseModel (m + 1)) data.χ.symm x) = 0 := by
    rw [← hcomp1, ← hge]
    exact hcrit
  have hleft : (mfderiv I 𝓘(ℝ, MorseModel (m + 1)) data.χ.symm x).comp
      (mfderiv 𝓘(ℝ, MorseModel (m + 1)) I data.χ y) = ContinuousLinearMap.id ℝ (MorseModel (m + 1)) := by
    have hcomp2 := mfderiv_comp (x := y) (f := data.χ) (g := fun z : M => data.χ.symm z)
      (hf := hχ) (hg := by simpa [hχy] using hχinv)
    have hid0 : mfderiv 𝓘(ℝ, MorseModel (m + 1)) 𝓘(ℝ, MorseModel (m + 1))
        (fun z : MorseModel (m + 1) => data.χ.symm (data.χ z)) y =
        mfderiv 𝓘(ℝ, MorseModel (m + 1)) 𝓘(ℝ, MorseModel (m + 1)) (fun z : MorseModel (m + 1) => z) y :=
      Filter.EventuallyEq.mfderiv_eq (I := 𝓘(ℝ, MorseModel (m + 1))) (I' := 𝓘(ℝ, MorseModel (m + 1)))
        (x := y) (f₁ := fun z : MorseModel (m + 1) => data.χ.symm (data.χ z))
        (f := fun z : MorseModel (m + 1) => z) (by
          have hcontNorm : Continuous (fun z : MorseModel (m + 1) => morseNorm (m + 1) z) := by
            dsimp [morseNorm]
            exact continuous_norm.comp (PiLp.continuous_toLp (p := (2 : ENNReal)) (β := fun _ : Fin (m + 1) => ℝ))
          have hnh : {z : MorseModel (m + 1) | morseNorm (m + 1) z < data.R} ∈ nhds y :=
            (isOpen_lt hcontNorm continuous_const).mem_nhds hyRs
          refine Filter.mem_of_superset hnh ?_
          intro z hz
          exact data.χ.left_inv (data.closedBall_subset_source z (le_of_lt hz)))
    have hid' : mfderiv 𝓘(ℝ, MorseModel (m + 1)) 𝓘(ℝ, MorseModel (m + 1))
        (fun z : MorseModel (m + 1) => data.χ.symm (data.χ z)) y =
        ContinuousLinearMap.id ℝ (MorseModel (m + 1)) := by
      rw [hid0]
      exact mfderiv_id
    have hcomp' : (mfderiv I 𝓘(ℝ, MorseModel (m + 1)) data.χ.symm (data.χ y)).comp
        (mfderiv 𝓘(ℝ, MorseModel (m + 1)) I data.χ y) =
        ContinuousLinearMap.id ℝ (MorseModel (m + 1)) := hcomp2.symm.trans hid'
    rw [hχy] at hcomp'
    exact hcomp'
  have hcontr : fderiv ℝ F y = 0 := by
    have hzero' : (fderiv ℝ F y).comp (mfderiv I 𝓘(ℝ, MorseModel (m + 1)) data.χ.symm x) = 0 := hzero
    have hreassoc : ((fderiv ℝ F y).comp (mfderiv I 𝓘(ℝ, MorseModel (m + 1)) data.χ.symm x)).comp
        (mfderiv 𝓘(ℝ, MorseModel (m + 1)) I data.χ y) =
        (fderiv ℝ F y).comp ((mfderiv I 𝓘(ℝ, MorseModel (m + 1)) data.χ.symm x).comp
          (mfderiv 𝓘(ℝ, MorseModel (m + 1)) I data.χ y)) := by
      ext v
      rfl
    have hfinal : (fderiv ℝ F y).comp (ContinuousLinearMap.id ℝ (MorseModel (m + 1))) = 0 := by
      have hrew : ((fderiv ℝ F y).comp (mfderiv I 𝓘(ℝ, MorseModel (m + 1)) data.χ.symm x)).comp
          (mfderiv 𝓘(ℝ, MorseModel (m + 1)) I data.χ y) = 0 := by
          rw [hzero']
          exact ContinuousLinearMap.zero_comp _
      rw [hreassoc, hleft] at hrew
      exact hrew
    ext v
    have hv := congrArg (fun L : (MorseModel (m + 1) →L[ℝ] ℝ) => L v) hfinal
    simpa using hv
  exact hFder hcontr

theorem morseCapRoundedLowerRoundGlobal_mem_roundedSublevel {m k : ℕ} (hk : k ≤ m + 1)
    (c ε r δ θ η R₀ R₀' R₁' : ℝ) {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M]
    [ChartedSpace H M] {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hε : 0 < ε) (hδ : 0 < δ) (hθ : 0 < θ) (hδr : δ < r ^ 2) (hθr : θ < r ^ 2)
    (hr : 0 < r) (hη : 0 < η)
    (hR0 : 0 ≤ R₀) (hR0lt : R₀ < data.R) (hbig : 2 * (r ^ 2 + 2 * ε + δ) ≤ R₀ ^ 2)
    (hRbig : r ^ 2 + 2 * ε + δ ≤ (data.R / 2) ^ 2)
    (hR : R₀' < R₁') (hR0' : 0 ≤ R₀') (hbig' : 2 * (r ^ 2 + 2 * ε + δ) ≤ R₀' ^ 2)
    (hR₁big : 2 * (data.R / 2) ^ 2 - 2 * ε ≤ R₁' ^ 2) (hR₁₂R : R₁' ≤ data.R)
    {x : M} (hxlow : x ∈ sublevel f (c - ε)) :
    morseRoundedFunction hk c ε r δ R₀' R₁' data
        (morseCapRoundedLowerRoundGlobal hk c ε r δ θ η data x) ≤ c := by
  rw [morseCapRoundedLowerRoundGlobal_eq_round_of_sublevel hk c ε r δ θ η data hη hxlow]
  have hm : (morseCapRoundedLowerRound hk c ε r δ θ data x ∈ morseRoundedAttachment hk c ε r δ data) =
      (morseCapRoundedLowerRound hk c ε r δ θ data x ∈
        {y : M | morseRoundedFunction hk c ε r δ R₀' R₁' data y ≤ c}) :=
    congrArg (fun s : Set M => morseCapRoundedLowerRound hk c ε r δ θ data x ∈ s)
      (sublevel_morseRoundedFunction_eq_roundedAttachment hk c ε r δ R₀' R₁' data hε hδ hR hR0'
        hbig' hRbig hR₁big hR₁₂R).symm
  simpa using Eq.mp hm
    (morseCapRoundedLowerRound_mem_roundedAttachment hk c ε r δ θ R₀ data hε hδ hθ hδr hθr hr hR0
      hR0lt hbig hRbig hxlow)

theorem morseCapRoundedLowerRoundGlobal_lt_roundedSublevel {m k : ℕ} (hk : k ≤ m + 1)
    (c ε r δ θ η R₀ R₀' R₁' : ℝ) {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M]
    [ChartedSpace H M] {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hε : 0 < ε) (hδ : 0 < δ) (hθ : 0 < θ) (hδr : δ < r ^ 2) (hθr : θ < r ^ 2)
    (hη : 0 < η)
    (hR0 : 0 ≤ R₀) (hR0lt : R₀ < data.R) (hbig : 2 * (r ^ 2 + 2 * ε + δ) ≤ R₀ ^ 2)
    (hR : R₀' < R₁') (hR0' : 0 ≤ R₀') (hbig' : 2 * (r ^ 2 + 2 * ε + δ) ≤ R₀' ^ 2)
    (hR₁₂R' : R₁' < data.R) (hR0lt1 : R₀ < R₁')
    {x : M} (hxlt : f x < c - ε) :
    morseRoundedFunction hk c ε r δ R₀' R₁' data
        (morseCapRoundedLowerRoundGlobal hk c ε r δ θ η data x) < c := by
  rw [morseCapRoundedLowerRoundGlobal_eq_round_of_sublevel hk c ε r δ θ η data hη (le_of_lt hxlt)]
  by_cases hb : x ∈ morseChartBallImage hk c data
  · have hround : morseCapRoundedLowerRound hk c ε r δ θ data x =
        data.χ (modelLowerRoundMap hk ε r δ θ (data.χ.symm x)) := by
      dsimp [morseCapRoundedLowerRound]
      rw [ite_eq_left hb]
    rw [hround]
    have hylt : morseNorm (m + 1) (data.χ.symm x) < data.R :=
      chartSymm_norm_lt_of_mem_ballImage hk c data hb
    have hnorm_round := modelLowerRoundMap_morseNorm_le_max hk c ε r δ θ R₀
      (le_of_lt hε) hδ hθ hδr hR0 hbig
      (chartSymm_mem_lowerSublevel_model hk c ε data hb (le_of_lt hxlt))
    have hnorm_round_lt : morseNorm (m + 1) (modelLowerRoundMap hk ε r δ θ (data.χ.symm x)) < data.R :=
      lt_of_le_of_lt hnorm_round (max_lt hR0lt hylt)
    have hsrc_round : modelLowerRoundMap hk ε r δ θ (data.χ.symm x) ∈ data.χ.source :=
      data.closedBall_subset_source (modelLowerRoundMap hk ε r δ θ (data.χ.symm x)) (le_of_lt hnorm_round_lt)
    have hsymm : data.χ.symm (data.χ (modelLowerRoundMap hk ε r δ θ (data.χ.symm x))) =
        modelLowerRoundMap hk ε r δ θ (data.χ.symm x) :=
      data.χ.left_inv hsrc_round
    have hNlt : morseNormalForm hk c (data.χ.symm x) < c - ε := by
      rcases hb with ⟨y, hy, hxy⟩
      have hsrc : y ∈ data.χ.source := data.closedBall_subset_source y (le_of_lt hy)
      have hsymm0 : data.χ.symm x = y := by
        rw [← hxy]
        exact data.χ.left_inv hsrc
      have hf : f x = morseNormalForm hk c y := by
        rw [← hxy]
        exact data.normalForm_on y (le_of_lt hy)
      rw [hsymm0]
      simpa [hf] using hxlt
    by_cases hR₁' : data.χ (modelLowerRoundMap hk ε r δ θ (data.χ.symm x)) ∈
        data.χ '' {y : MorseModel (m + 1) | morseNorm (m + 1) y ≤ R₁'}
    · have heq := morseRoundedFunction_eq_model_of_mem_closedBall hk c ε r δ R₀' R₁' data hR₁'
      rw [heq]
      rw [hsymm]
      exact modelRoundedFunction_lowerRound_lt_c hk c ε r δ θ R₀' R₁' hε hδ hθ hδr hθr hR hR0'
        hbig' (data.χ.symm x) hNlt
    · have heq := morseRoundedFunction_eq_f_add_eps_of_not_mem_closedBall hk c ε r δ R₀' R₁' data hR₁'
      rw [heq]
      have hround_mem_ball : data.χ (modelLowerRoundMap hk ε r δ θ (data.χ.symm x)) ∈
          morseChartBallImage hk c data := by
        have h := morseCapRoundedLowerRound_mem_ballImage hk c ε r δ θ R₀ data hε hδ hθ hδr hR0 hR0lt hbig
          (le_of_lt hxlt) hb
        rwa [hround] at h
      rcases hround_mem_ball with ⟨z, hz, hzx⟩
      have hsrc_z : z ∈ data.χ.source := data.closedBall_subset_source z (le_of_lt hz)
      have hsymm_round : data.χ.symm (data.χ (modelLowerRoundMap hk ε r δ θ (data.χ.symm x))) = z := by
        rw [← hzx]
        exact data.χ.left_inv hsrc_z
      have hnorm_round_gt : R₁' < morseNorm (m + 1)
          (data.χ.symm (data.χ (modelLowerRoundMap hk ε r δ θ (data.χ.symm x)))) := by
        rw [hsymm_round]
        have hnot : ¬ morseNorm (m + 1) z ≤ R₁' := by
          intro hle
          exact hR₁' ⟨z, hle, hzx⟩
        exact lt_of_not_ge hnot
      have hneg_large : r ^ 2 + 2 * ε + δ <
          ‖negPart hk (data.χ.symm x)‖ ^ 2 := by
        by_contra hnot
        have hneg_le : ‖negPart hk (data.χ.symm x)‖ ^ 2 ≤ r ^ 2 + 2 * ε + δ := le_of_not_gt hnot
        have hy_norm : morseNorm (m + 1) (data.χ.symm x) ≤ R₀ :=
          morseNorm_le_of_negPart_le_lower hk c ε r δ R₀ (le_of_lt hε) hR0 hbig hneg_le
            (chartSymm_mem_lowerSublevel_model hk c ε data hb (le_of_lt hxlt))
        have hround_norm_le : morseNorm (m + 1) (modelLowerRoundMap hk ε r δ θ (data.χ.symm x)) ≤ R₀ :=
          by
            rw [← max_eq_left hy_norm]
            exact hnorm_round
        have hnorm_round_le : morseNorm (m + 1)
            (data.χ.symm (data.χ (modelLowerRoundMap hk ε r δ θ (data.χ.symm x)))) ≤ R₀ := by
          rw [hsymm_round]
          have hz : z = modelLowerRoundMap hk ε r δ θ (data.χ.symm x) := by
            exact data.χ.injOn hsrc_z hsrc_round hzx
          rw [hz]
          exact hround_norm_le
        exact (not_lt_of_ge (le_trans hnorm_round_le (le_of_lt hR0lt1))) hnorm_round_gt
      have hself : morseCapRoundedLowerRound hk c ε r δ θ data x = x := by
        rcases hb with ⟨y, hy, hxy⟩
        have hsrc : y ∈ data.χ.source := data.closedBall_subset_source y (le_of_lt hy)
        have hxtgt : x ∈ data.χ.target := by
          rw [← hxy]
          exact data.χ.map_source hsrc
        exact morseCapRoundedLowerRound_eq_self_of_negPart_gt hk c ε r δ θ data hθ hδ hxtgt hneg_large
      have hχ_eq : data.χ (modelLowerRoundMap hk ε r δ θ (data.χ.symm x)) = x := by
        rw [← hround, hself]
      rw [hχ_eq]
      nlinarith only [hxlt, hε]
  · have hround : morseCapRoundedLowerRound hk c ε r δ θ data x = x := by
      dsimp [morseCapRoundedLowerRound]
      rw [ite_eq_right hb]
    rw [hround]
    have hnotR₁' : x ∉ data.χ '' {y : MorseModel (m + 1) | morseNorm (m + 1) y ≤ R₁'} := by
      intro h
      rcases h with ⟨y, hy, hxy⟩
      exact hb ⟨y, lt_of_le_of_lt hy hR₁₂R', hxy⟩
    have heq := morseRoundedFunction_eq_f_add_eps_of_not_mem_closedBall hk c ε r δ R₀' R₁' data hnotR₁'
    rw [heq]
    nlinarith only [hxlt, hε]

theorem morseRoundedFunction_no_critical_at_level {m k : ℕ} (hk : k ≤ m + 1) (c ε r δ R₀ R₁ R₁' : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hε : 0 < ε) (hδ : 0 < δ) (hδr : δ < r ^ 2) (hR : R₀ < R₁) (hR0 : 0 ≤ R₀)
    (hbig : 2 * (r ^ 2 + 2 * ε + δ) ≤ R₀ ^ 2)
    (hR₁₂ : R₁ < R₁') (hR₁₂R : R₁' ≤ data.R) (hR₁₂R' : R₁' ≤ data.smoothRadius)
    (hreg_f : ∀ x : M, f x = c - ε → ¬ IsCriticalPointAt I f x)
    {x : M} (hx : morseRoundedFunction hk c ε r δ R₀ R₁ data x = c) :
    ¬ IsCriticalPointAt I (morseRoundedFunction hk c ε r δ R₀ R₁ data) x := by
  let g : M → ℝ := morseRoundedFunction hk c ε r δ R₀ R₁ data
  by_cases hc : x ∈ data.χ '' {y : MorseModel (m + 1) | morseNorm (m + 1) y ≤ R₁}
  · have hc₀ := hc
    rcases hc with ⟨y, hy, hxy⟩
    have hsrc : y ∈ data.χ.source := data.closedBall_subset_source y (le_trans hy (le_trans (le_of_lt hR₁₂) hR₁₂R))
    have hsymm : data.χ.symm x = y := by
      rw [← hxy]
      exact data.χ.left_inv hsrc
    have hval : CellAttachment.modelRoundedFunction hk c ε r δ R₀ R₁ y = c := by
      have heq := morseRoundedFunction_eq_model_of_mem_closedBall hk c ε r δ R₀ R₁ data hc₀
      rw [← hsymm, ← heq]
      exact hx
    have hloc : Filter.Eventually (fun z : M => morseRoundedFunction hk c ε r δ R₀ R₁ data z =
        CellAttachment.modelRoundedFunction hk c ε r δ R₀ R₁ (data.χ.symm z)) (nhds x) := by
      have hcontNorm : Continuous (fun w : MorseModel (m + 1) => morseNorm (m + 1) w) := by
        dsimp [morseNorm]
        exact continuous_norm.comp (PiLp.continuous_toLp (p := (2 : ENNReal)) (β := fun _ : Fin (m + 1) => ℝ))
      have hopen : IsOpen (data.χ '' {w : MorseModel (m + 1) | morseNorm (m + 1) w < R₁'}) := by
        exact data.χ.isOpen_image_of_subset_source (isOpen_lt hcontNorm continuous_const) (by
          intro w hw
          exact data.closedBall_subset_source w (le_of_lt (lt_of_lt_of_le hw hR₁₂R)))
      have hmem : x ∈ data.χ '' {w : MorseModel (m + 1) | morseNorm (m + 1) w < R₁'} := by
        exact ⟨y, lt_of_le_of_lt hy hR₁₂, hxy⟩
      refine Filter.mem_of_superset (hopen.mem_nhds hmem) ?_
      intro z hz
      exact morseRoundedFunction_eq_model_of_mem_openBall hk c ε r δ R₀ R₁ R₁' data hR hR0 hR₁₂ hR₁₂R hz
    have hyR : morseNorm (m + 1) y < data.smoothRadius :=
      lt_of_lt_of_le (lt_of_le_of_lt hy hR₁₂) hR₁₂R'
    have hyRs : morseNorm (m + 1) y < data.R :=
      lt_of_lt_of_le (lt_of_le_of_lt hy hR₁₂) hR₁₂R
    have hFder : fderiv ℝ (CellAttachment.modelRoundedFunction hk c ε r δ R₀ R₁) y ≠ 0 := by
      by_cases hR0' : morseNorm (m + 1) y < R₀
      · have hlocEq : Filter.Eventually (fun w : MorseModel (m + 1) =>
            CellAttachment.modelRoundedFunction hk c ε r δ R₀ R₁ w =
              CellAttachment.modelAttachedFunction hk c ε r δ w) (nhds y) := by
          have hcontNorm : Continuous (fun w : MorseModel (m + 1) => morseNorm (m + 1) w) := by
            dsimp [morseNorm]
            exact continuous_norm.comp (PiLp.continuous_toLp (p := (2 : ENNReal)) (β := fun _ : Fin (m + 1) => ℝ))
          refine Filter.mem_of_superset ((isOpen_lt hcontNorm continuous_const).mem_nhds hR0') ?_
          intro w hw
          exact CellAttachment.modelRoundedFunction_eq_attached_of_norm_le hk c ε r δ R₀ R₁ hR hR0 (le_of_lt hw)
        have hfderiv : fderiv ℝ (CellAttachment.modelRoundedFunction hk c ε r δ R₀ R₁) y =
            fderiv ℝ (CellAttachment.modelAttachedFunction hk c ε r δ) y :=
          Filter.EventuallyEq.fderiv_eq (f₁ := CellAttachment.modelRoundedFunction hk c ε r δ R₀ R₁)
            (f := CellAttachment.modelAttachedFunction hk c ε r δ) (x := y) hlocEq
        have hval' : CellAttachment.modelAttachedFunction hk c ε r δ y = c := by
          have hmod := CellAttachment.modelRoundedFunction_eq_attached_of_norm_le hk c ε r δ R₀ R₁ hR hR0 (le_of_lt hR0')
          rwa [hmod] at hval
        rw [hfderiv]
        exact CellAttachment.fderiv_modelAttachedFunction_ne_zero hk c ε r δ hδ hδr y hval'
      · have hR0ge : R₀ ≤ morseNorm (m + 1) y := le_of_not_gt hR0'
        have hnegl : r ^ 2 + 2 * ε + δ ≤ ‖negPart hk y‖ ^ 2 := by
          by_contra hnot
          have hlt : ‖negPart hk y‖ ^ 2 < r ^ 2 + 2 * ε + δ := lt_of_not_ge hnot
          have hgt : c < CellAttachment.modelRoundedFunction hk c ε r δ R₀ R₁ y :=
            CellAttachment.modelRoundedFunction_gt_c_of_norm_ge_negPart_lt hk c ε r δ R₀ R₁
              hε hδ hR hR0 hbig hR0ge hlt
          exact (not_lt_of_ge (le_of_eq hval)) hgt
        have hlow : morseNormalForm hk c y = c - ε := by
          have hmod := CellAttachment.modelRoundedFunction_eq_morse_add_eps_of_negPart_large
            hk c ε r δ R₀ R₁ hδ hnegl
          rw [hmod] at hval
          nlinarith only [hval]
        have hneglStrict : r ^ 2 + 2 * ε + δ < ‖negPart hk y‖ ^ 2 := by
          by_contra hnot
          have hle : ‖negPart hk y‖ ^ 2 ≤ r ^ 2 + 2 * ε + δ := le_of_not_gt hnot
          have hpos : ‖posPart hk y‖ ^ 2 ≤ ‖negPart hk y‖ ^ 2 - ε := by
            rw [morseNormalForm_split] at hlow
            nlinarith only [hlow, hε]
          have hnormSq : morseNorm (m + 1) y ^ 2 = ‖negPart hk y‖ ^ 2 + ‖posPart hk y‖ ^ 2 := by
            calc
              morseNorm (m + 1) y ^ 2 = morseNorm (m + 1) (recombine hk (negPart hk y) (posPart hk y)) ^ 2 := by
                rw [recombine_decompose hk y]
              _ = ‖negPart hk y‖ ^ 2 + ‖posPart hk y‖ ^ 2 :=
                morseNorm_recombine_sq hk (negPart hk y) (posPart hk y)
          have hsmall : morseNorm (m + 1) y ^ 2 < R₀ ^ 2 := by
            nlinarith only [hle, hpos, hnormSq, hε, hbig]
          have hltR : morseNorm (m + 1) y < R₀ := by
            have hnon : 0 ≤ morseNorm (m + 1) y := by
              dsimp [morseNorm]
              exact norm_nonneg _
            have habs : |morseNorm (m + 1) y| < |R₀| := sq_lt_sq.mp hsmall
            rw [abs_of_nonneg hnon, abs_of_nonneg hR0] at habs
            exact habs
          exact (not_le_of_gt hltR) hR0ge
        have hlocEq : Filter.Eventually (fun w : MorseModel (m + 1) =>
            CellAttachment.modelRoundedFunction hk c ε r δ R₀ R₁ w =
              (fun w : MorseModel (m + 1) => morseNormalForm hk c w + ε) w) (nhds y) := by
          have hcontNorm' : Continuous (fun w : MorseModel (m + 1) => ‖negPart hk w‖) := by
            simpa [Function.comp_def] using (continuous_norm.comp (continuous_negPart hk))
          have hcont : Continuous (fun w : MorseModel (m + 1) => ‖negPart hk w‖ ^ 2) :=
            hcontNorm'.pow 2
          have hopen : IsOpen {w : MorseModel (m + 1) |
              r ^ 2 + 2 * ε + δ < ‖negPart hk w‖ ^ 2} :=
            isOpen_lt continuous_const hcont
          refine Filter.mem_of_superset (hopen.mem_nhds hneglStrict) ?_
          intro w hw
          exact (CellAttachment.modelRoundedFunction_eq_morse_add_eps_of_negPart_large
            hk c ε r δ R₀ R₁ hδ (le_of_lt hw))
        have hfderiv : fderiv ℝ (CellAttachment.modelRoundedFunction hk c ε r δ R₀ R₁) y =
            fderiv ℝ (fun w : MorseModel (m + 1) => morseNormalForm hk c w + ε) y :=
          Filter.EventuallyEq.fderiv_eq (f₁ := CellAttachment.modelRoundedFunction hk c ε r δ R₀ R₁)
            (f := fun w : MorseModel (m + 1) => morseNormalForm hk c w + ε) (x := y) hlocEq
        have hder : fderiv ℝ (morseNormalForm hk c) y ≠ 0 :=
          fderiv_morseNormalForm_ne_zero_lower hk c ε hε y hlow
        have hderε : fderiv ℝ (fun w : MorseModel (m + 1) => morseNormalForm hk c w + ε) y ≠ 0 := by
          intro hzero
          have hz : fderiv ℝ (fun w : MorseModel (m + 1) => morseNormalForm hk c w + ε) y =
              fderiv ℝ (morseNormalForm hk c) y := by
            simp
          rw [hz] at hzero
          exact hder hzero
        rw [hfderiv]
        exact hderε
    exact morseRoundedFunction_notCritical_of_chartComp hk c ε r δ R₀ R₁ data
      (CellAttachment.modelRoundedFunction hk c ε r δ R₀ R₁)
      (CellAttachment.contDiff_modelRoundedFunction hk c ε r δ R₀ R₁) hsymm (by
        rw [← hxy]
        exact data.χ.map_source hsrc) hyR hyRs hFder hloc
  · have hval : f x + ε = c := by
      have heq := morseRoundedFunction_eq_f_add_eps_of_not_mem_closedBall hk c ε r δ R₀ R₁ data hc
      rwa [heq] at hx
    have hf : f x = c - ε := by linarith
    have hreg : ¬ IsCriticalPointAt I f x := hreg_f x hf
    intro hcrit
    change mfderiv I 𝓘(ℝ, ℝ) (morseRoundedFunction hk c ε r δ R₀ R₁ data) x = 0 at hcrit
    have hloc : Filter.Eventually (fun z : M => morseRoundedFunction hk c ε r δ R₀ R₁ data z = f z + ε) (nhds x) := by
      have hcontNorm : Continuous (fun w : MorseModel (m + 1) => morseNorm (m + 1) w) := by
        dsimp [morseNorm]
        exact continuous_norm.comp (PiLp.continuous_toLp (p := (2 : ENNReal)) (β := fun _ : Fin (m + 1) => ℝ))
      have hcmp : IsCompact ({w : MorseModel (m + 1) | morseNorm (m + 1) w ≤ R₁} : Set (MorseModel (m + 1))) := by
        have hbounded : Bornology.IsBounded {w : MorseModel (m + 1) | morseNorm (m + 1) w ≤ R₁} := by
          rw [Metric.isBounded_iff]
          refine ⟨2 * R₁, ?_⟩
          intro a ha b hb
          have ha' : ‖a‖ ≤ R₁ := le_trans (morseNorm_piNorm_le a) ha
          have hb' : ‖b‖ ≤ R₁ := le_trans (morseNorm_piNorm_le b) hb
          rw [dist_eq_norm]
          calc
            ‖a - b‖ ≤ ‖a‖ + ‖b‖ := norm_sub_le a b
            _ ≤ R₁ + R₁ := add_le_add ha' hb'
            _ = 2 * R₁ := (two_mul R₁).symm
        have hclosed' : IsClosed {w : MorseModel (m + 1) | morseNorm (m + 1) w ≤ R₁} := by
          have hpre : IsClosed ((fun w : MorseModel (m + 1) => morseNorm (m + 1) w) ⁻¹' Set.Iic R₁) :=
            by simpa using (hcontNorm.continuousOn.preimage_isClosed_of_isClosed isClosed_univ isClosed_Iic)
          change IsClosed ((fun w : MorseModel (m + 1) => morseNorm (m + 1) w) ⁻¹' Set.Iic R₁)
          exact hpre
        exact Metric.isCompact_iff_isClosed_bounded.2 ⟨hclosed', hbounded⟩
      have hsrc' : {w : MorseModel (m + 1) | morseNorm (m + 1) w ≤ R₁} ⊆ data.χ.source := by
        intro w hw
        exact data.closedBall_subset_source w (le_trans hw (le_trans (le_of_lt hR₁₂) hR₁₂R))
      have hclosedimg : IsClosed (data.χ '' {w : MorseModel (m + 1) | morseNorm (m + 1) w ≤ R₁}) := by
        have himg : IsCompact (data.χ '' {w : MorseModel (m + 1) | morseNorm (m + 1) w ≤ R₁}) :=
          hcmp.image_of_continuousOn (data.χ.continuousOn.mono hsrc')
        exact himg.isClosed
      have hopen : IsOpen (data.χ '' {w : MorseModel (m + 1) | morseNorm (m + 1) w ≤ R₁})ᶜ :=
        isOpen_compl_iff.mpr hclosedimg
      exact Filter.mem_of_superset (hopen.mem_nhds hc) (by
        intro z hz
        exact morseRoundedFunction_eq_f_add_eps_of_not_mem_closedBall hk c ε r δ R₀ R₁ data hz)
    have hcrit' : mfderiv I 𝓘(ℝ, ℝ) (fun z : M => f z + ε) x = 0 := by
      have hge0 : mfderiv I 𝓘(ℝ, ℝ) (morseRoundedFunction hk c ε r δ R₀ R₁ data) x =
          mfderiv I 𝓘(ℝ, ℝ) (fun z : M => f z + ε) x :=
        Filter.EventuallyEq.mfderiv_eq (I := I) (I' := 𝓘(ℝ, ℝ)) (x := x)
          (f₁ := morseRoundedFunction hk c ε r δ R₀ R₁ data) (f := fun z : M => f z + ε) hloc
      rw [hge0] at hcrit
      exact hcrit
    have hfmd : MDifferentiableAt I 𝓘(ℝ, ℝ) f x := by
      by_contra hnot
      have hz : mfderiv I 𝓘(ℝ, ℝ) f x = 0 := by
        simp [mfderiv, hnot]
      exact hreg hz
    have hge : mfderiv I 𝓘(ℝ, ℝ) (fun z : M => f z + ε) x =
        mfderiv I 𝓘(ℝ, ℝ) f x := by
      have hconstmd : MDifferentiableAt I 𝓘(ℝ, ℝ) (fun _ : M => ε) x := mdifferentiableAt_const
      have hdAdd : MDifferentiableAt I 𝓘(ℝ, ℝ) (fun z : M => f z + ε) x :=
        hfmd.add hconstmd
      suffices hmain : fderivWithin ℝ (fun y : MorseModel (m + 1) => f ((extChartAt I x).symm y) + ε)
          (Set.range I) (extChartAt I x x) =
          fderivWithin ℝ (fun y : MorseModel (m + 1) => f ((extChartAt I x).symm y))
            (Set.range I) (extChartAt I x x) by
        simpa only [mfderiv, hdAdd, hfmd, writtenInExtChartAt]
      simp only [fderivWithin_add_const]
    have hcrit'' : mfderiv I 𝓘(ℝ, ℝ) f x = 0 := by
      rw [← hge]
      exact hcrit'
    exact hreg hcrit''

/-! ## Regularity of the interpolating family -/

@[reducible]
noncomputable def morseSublevelIsotopyFamily {m k : ℕ} (hk : k ≤ m + 1)
    (c ε r δ R₀ R₁ : ℝ) {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M]
    [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f) (s : ℝ) (x : M) : ℝ :=
  (1 - s) * (morseRoundedFunction hk c ε r δ R₀ R₁ data x - c) +
    s * (f x - c - ε)

theorem contMDiff_morseSublevelIsotopyFamily {m k : ℕ} (hk : k ≤ m + 1)
    (c ε r δ R₀ R₁ R₁' : ℝ) {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M]
    [ChartedSpace H M] [T2Space M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hf : ContMDiff I 𝓘(ℝ, ℝ) (↑(⊤ : ℕ∞) : WithTop ℕ∞) f)
    (hR : R₀ < R₁) (hR0 : 0 ≤ R₀)
    (hR₁₂ : R₁ < R₁') (hR₁₂R : R₁' ≤ data.R) (hR₁₂R' : R₁' ≤ data.smoothRadius) :
    ContMDiff (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) (↑(⊤ : ℕ∞) : WithTop ℕ∞)
      (fun q : M × ℝ => morseSublevelIsotopyFamily hk c ε r δ R₀ R₁ data q.2 q.1) := by
  have hround : ContMDiff I 𝓘(ℝ, ℝ) (↑(⊤ : ℕ∞) : WithTop ℕ∞)
      (morseRoundedFunction hk c ε r δ R₀ R₁ data) :=
    contMDiff_morseRoundedFunction hk c ε r δ R₀ R₁ R₁' data hf hR hR0 hR₁₂ hR₁₂R hR₁₂R'
  have hround' : ContMDiff (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) (↑(⊤ : ℕ∞) : WithTop ℕ∞)
      (fun q : M × ℝ => morseRoundedFunction hk c ε r δ R₀ R₁ data q.1) :=
    hround.comp (contMDiff_fst (I := I) (J := 𝓘(ℝ, ℝ)))
  have hf' : ContMDiff (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) (↑(⊤ : ℕ∞) : WithTop ℕ∞)
      (fun q : M × ℝ => f q.1) :=
    hf.comp (contMDiff_fst (I := I) (J := 𝓘(ℝ, ℝ)))
  have hsnd : ContMDiff (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) (↑(⊤ : ℕ∞) : WithTop ℕ∞)
      (fun q : M × ℝ => q.2) :=
    contMDiff_snd (I := I) (J := 𝓘(ℝ, ℝ))
  change ContMDiff (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) (↑(⊤ : ℕ∞) : WithTop ℕ∞)
    (fun q : M × ℝ => (1 - q.2) * (morseRoundedFunction hk c ε r δ R₀ R₁ data q.1 - c) +
      q.2 * (f q.1 - c - ε))
  have hc1 : ContMDiff (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) (↑(⊤ : ℕ∞) : WithTop ℕ∞)
      (fun q : M × ℝ => 1 - q.2) :=
    (contMDiff_const : ContMDiff (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) (↑(⊤ : ℕ∞) : WithTop ℕ∞)
      (fun _ : M × ℝ => (1 : ℝ))).sub hsnd
  have hc2 : ContMDiff (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) (↑(⊤ : ℕ∞) : WithTop ℕ∞)
      (fun q : M × ℝ => morseRoundedFunction hk c ε r δ R₀ R₁ data q.1 - c) :=
    hround'.sub (contMDiff_const : ContMDiff (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) (↑(⊤ : ℕ∞) : WithTop ℕ∞)
      (fun _ : M × ℝ => c))
  have hc4 : ContMDiff (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) (↑(⊤ : ℕ∞) : WithTop ℕ∞)
      (fun q : M × ℝ => f q.1 - c - ε) :=
    (hf'.sub (contMDiff_const : ContMDiff (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) (↑(⊤ : ℕ∞) : WithTop ℕ∞)
      (fun _ : M × ℝ => c))).sub (contMDiff_const : ContMDiff (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ)
        (↑(⊤ : ℕ∞) : WithTop ℕ∞) (fun _ : M × ℝ => ε))
  exact (hc1.mul hc2).add (hsnd.mul hc4)

theorem constant_shift_criticalPoint {m : ℕ} {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M]
    [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) (↑(⊤ : ℕ∞) : WithTop ℕ∞) f)
    (x : M) (a : ℝ)
    (hcrit : IsCriticalPointAt I (fun z : M => f z + a) x) :
    IsCriticalPointAt I f x := by
  change mfderiv I 𝓘(ℝ, ℝ) (fun z : M => f z + a) x = 0 at hcrit
  change mfderiv I 𝓘(ℝ, ℝ) f x = 0
  have hfmd : MDifferentiableAt I 𝓘(ℝ, ℝ) f x := hf.contMDiffAt.mdifferentiableAt (by simp)
  have hgmd : MDifferentiableAt I 𝓘(ℝ, ℝ) (fun z : M => f z + a) x := by
    exact (hf.contMDiffAt.add contMDiffAt_const).mdifferentiableAt (by simp)
  have hfd1 : mfderiv I 𝓘(ℝ, ℝ) (fun z : M => f z + a) x =
      fderivWithin ℝ (writtenInExtChartAt I 𝓘(ℝ, ℝ) x (fun z : M => f z + a))
        (Set.range I) (extChartAt I x x) := hgmd.mfderiv
  have hfd2 : mfderiv I 𝓘(ℝ, ℝ) f x =
      fderivWithin ℝ (writtenInExtChartAt I 𝓘(ℝ, ℝ) x f)
        (Set.range I) (extChartAt I x x) := hfmd.mfderiv
  have hfd1Model := congrArg (fun A => tangentLinearMapCodomainToModel A) hfd1
  have hfd2Model := congrArg (fun A => tangentLinearMapCodomainToModel A) hfd2
  change tangentLinearMapCodomainToModel
      (mfderiv I 𝓘(ℝ, ℝ) (fun z : M => f z + a) x) =
    fderivWithin ℝ (writtenInExtChartAt I 𝓘(ℝ, ℝ) x (fun z : M => f z + a))
      (Set.range I) (extChartAt I x x) at hfd1Model
  change tangentLinearMapCodomainToModel (mfderiv I 𝓘(ℝ, ℝ) f x) =
    fderivWithin ℝ (writtenInExtChartAt I 𝓘(ℝ, ℝ) x f)
      (Set.range I) (extChartAt I x x) at hfd2Model
  have hcritModel := congrArg (fun A => tangentLinearMapCodomainToModel A) hcrit
  rw [tangentLinearMapCodomainToModel_zero, hfd1Model] at hcritModel
  apply tangentLinearMapCodomainToModel_injective
  rw [tangentLinearMapCodomainToModel_zero, hfd2Model]
  have hrep : writtenInExtChartAt I 𝓘(ℝ, ℝ) x (fun z : M => f z + a) =
      (fun y : MorseModel (m + 1) => writtenInExtChartAt I 𝓘(ℝ, ℝ) x f y) +
        fun _ : MorseModel (m + 1) => a := by
    funext y
    simp [writtenInExtChartAt, chartAt_self_eq]
  rw [hrep] at hcritModel
  have hgrep : DifferentiableWithinAt ℝ (writtenInExtChartAt I 𝓘(ℝ, ℝ) x f)
      (Set.range I) (extChartAt I x x) := by
    have hmdw : MDifferentiableWithinAt I 𝓘(ℝ, ℝ) f Set.univ x := hfmd.mdifferentiableWithinAt
    rw [mdifferentiableWithinAt_iff'] at hmdw
    simpa using hmdw.2
  have hcrep : DifferentiableWithinAt ℝ (fun _ : MorseModel (m + 1) => a)
      (Set.range I) (extChartAt I x x) := by
    exact differentiableWithinAt_const (𝕜 := ℝ) (E := MorseModel (m + 1)) (F := ℝ) (c := a)
  have hconst0 : fderivWithin ℝ (fun _ : MorseModel (m + 1) => a)
      (Set.range I) (extChartAt I x x) = 0 := by
    simp
  have hunique : UniqueDiffWithinAt ℝ (Set.range I) (extChartAt I x x) := by
    exact I.uniqueDiffOn (extChartAt I x x) (by simp)
  have hadd := fderivWithin_add (𝕜 := ℝ) (E := MorseModel (m + 1)) (F := ℝ)
    hunique hgrep hcrep
  rw [hadd, hconst0, add_zero] at hcritModel
  exact hcritModel

private theorem no_critical_morseSublevelIsotopyFamily {m k : ℕ} (hk : k ≤ m + 1)
    (c ε r δ R₀ R₁ R₁' : ℝ) {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M]
    [ChartedSpace H M] [T2Space M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hε : 0 < ε) (hδ : 0 < δ) (hδr : δ < r ^ 2) (hR : R₀ < R₁) (hR0 : 0 ≤ R₀)
    (hbig : 2 * (r ^ 2 + 2 * ε + δ) ≤ R₀ ^ 2) (hδR : 40 * δ < R₁ ^ 2 - R₀ ^ 2)
    (hR₁₂ : R₁ < R₁') (hR₁₂R : R₁' ≤ data.R) (hR₁₂R' : R₁' ≤ data.smoothRadius)
    (hf : ContMDiff I 𝓘(ℝ, ℝ) (↑(⊤ : ℕ∞) : WithTop ℕ∞) f)
    (hreg_f : ∀ x : M, f x ∈ Set.Icc (c - ε) (c + ε) → ¬ IsCriticalPointAt I f x)
    (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) {x : M}
    (hx : morseSublevelIsotopyFamily hk c ε r δ R₀ R₁ data s x = 0) :
    ¬ IsCriticalPointAt I (fun z : M => morseSublevelIsotopyFamily hk c ε r δ R₀ R₁ data s z) x := by
  by_cases hb : x ∈ data.χ '' {y : MorseModel (m + 1) | morseNorm (m + 1) y ≤ R₁}
  · rcases hb with ⟨y, hy, hxy⟩
    have hsrc : y ∈ data.χ.source := data.closedBall_subset_source y (le_trans hy (le_trans (le_of_lt hR₁₂) hR₁₂R))
    have hsymm : data.χ.symm x = y := by
      rw [← hxy]
      exact data.χ.left_inv hsrc
    have hyR : morseNorm (m + 1) y < data.smoothRadius :=
      lt_of_lt_of_le (lt_of_le_of_lt hy hR₁₂) hR₁₂R'
    have hyRball : y ∈ Metric.ball (0 : MorseModel (m + 1)) data.smoothRadius := by
      rw [Metric.mem_ball, dist_zero_right]
      exact lt_of_le_of_lt (morseNorm_piNorm_le y) hyR
    have hyRs : morseNorm (m + 1) y < data.R :=
      lt_of_lt_of_le (lt_of_le_of_lt hy hR₁₂) hR₁₂R
    have hsrc' : y ∈ data.χ.source := data.closedBall_subset_source y (le_of_lt hyRs)
    have hmodelVal : CellAttachment.modelSublevelFamily hk c ε r δ R₀ R₁ s y = 0 := by
      have heq : morseSublevelIsotopyFamily hk c ε r δ R₀ R₁ data s x =
          CellAttachment.modelSublevelFamily hk c ε r δ R₀ R₁ s y := by
        have h1 : morseRoundedFunction hk c ε r δ R₀ R₁ data x =
            CellAttachment.modelRoundedFunction hk c ε r δ R₀ R₁ y := by
          rw [morseRoundedFunction_eq_model_of_mem_closedBall hk c ε r δ R₀ R₁ data ⟨y, hy, hxy⟩]
          rw [← hsymm]
        have h2 : f x = morseNormalForm hk c y := by
          rw [← hxy]
          exact data.normalForm_on y (le_of_lt hyRs)
        dsimp [morseSublevelIsotopyFamily, CellAttachment.modelSublevelFamily]
        rw [h1, h2]
      simpa [heq] using hx
    have hFder : fderiv ℝ (fun z : MorseModel (m + 1) =>
        CellAttachment.modelSublevelFamily hk c ε r δ R₀ R₁ s z) y ≠ 0 :=
      CellAttachment.fderiv_modelSublevelFamily_ne_zero_of_eq_zero hk c ε r δ R₀ R₁
        hε hδ hδr hR hR0 hbig hδR s hs y hmodelVal
    have hχmd : ContMDiffAt 𝓘(ℝ, MorseModel (m + 1)) I (↑(⊤ : ℕ∞) : WithTop ℕ∞) data.χ y :=
      (data.contMDiffOn y hyRball).contMDiffAt (Metric.isOpen_ball.mem_nhds hyRball)
    have hχsmd : ContMDiffAt I 𝓘(ℝ, MorseModel (m + 1)) (↑(⊤ : ℕ∞) : WithTop ℕ∞)
        data.χ.symm x := by
      have hxball : x ∈ data.χ '' (data.χ.source ∩ Metric.ball (0 : MorseModel (m + 1)) data.smoothRadius) := by
        exact ⟨y, ⟨hsrc', hyRball⟩, hxy⟩
      have hopen : IsOpen (data.χ '' (data.χ.source ∩ Metric.ball (0 : MorseModel (m + 1)) data.smoothRadius)) := by
        exact data.χ.isOpen_image_of_subset_source (data.χ.open_source.inter Metric.isOpen_ball)
          Set.inter_subset_left
      have hsub : data.χ '' (data.χ.source ∩ Metric.ball (0 : MorseModel (m + 1)) data.smoothRadius) ⊆
          data.χ '' Metric.ball (0 : MorseModel (m + 1)) data.smoothRadius := by
        intro z hz
        rcases hz with ⟨w, hw, hzw⟩
        exact ⟨w, hw.2, hzw⟩
      exact (data.symm_contMDiffOn.mono hsub x hxball).contMDiffAt (hopen.mem_nhds hxball)
    have hsmd : ContMDiffAt I 𝓘(ℝ, ℝ) (↑(⊤ : ℕ∞) : WithTop ℕ∞)
        (fun z : M => CellAttachment.modelSublevelFamily hk c ε r δ R₀ R₁ s (data.χ.symm z)) x := by
      have hmd : ContMDiffAt 𝓘(ℝ, MorseModel (m + 1)) 𝓘(ℝ, ℝ) (↑(⊤ : ℕ∞) : WithTop ℕ∞)
          (fun z : MorseModel (m + 1) => CellAttachment.modelSublevelFamily hk c ε r δ R₀ R₁ s z) y := by
        have hc1 : ContDiffAt ℝ (⊤ : ℕ∞)
            (CellAttachment.modelRoundedFunction hk c ε r δ R₀ R₁) y :=
          (CellAttachment.contDiff_modelRoundedFunction hk c ε r δ R₀ R₁).contDiffAt
        have hc2 : ContDiffAt ℝ (⊤ : ℕ∞) (fun z : MorseModel (m + 1) => morseNormalForm hk c z) y :=
          (contDiff_morseNormalForm hk c).contDiffAt
        have hc3 : ContDiffAt ℝ (⊤ : ℕ∞)
            (fun z : MorseModel (m + 1) =>
              (1 - s) * (CellAttachment.modelRoundedFunction hk c ε r δ R₀ R₁ z - c) +
                s * (morseNormalForm hk c z - c - ε)) y := by
          exact ((hc1.sub contDiffAt_const).const_smul (1 - s)).add
            ((hc2.sub contDiffAt_const).sub contDiffAt_const |>.const_smul s)
        have hEq : (fun z : MorseModel (m + 1) =>
            CellAttachment.modelSublevelFamily hk c ε r δ R₀ R₁ s z) =
            fun z : MorseModel (m + 1) =>
              (1 - s) * (CellAttachment.modelRoundedFunction hk c ε r δ R₀ R₁ z - c) +
                s * (morseNormalForm hk c z - c - ε) := by
          funext z
          rfl
        exact (hEq ▸ hc3).contMDiffAt
      exact ContMDiffAt.comp_of_eq hmd hχsmd hsymm
    intro hcrit
    change mfderiv I 𝓘(ℝ, ℝ) (fun z : M =>
      morseSublevelIsotopyFamily hk c ε r δ R₀ R₁ data s z) x = 0 at hcrit
    have hloc : Filter.Eventually (fun z : M =>
        morseSublevelIsotopyFamily hk c ε r δ R₀ R₁ data s z =
          CellAttachment.modelSublevelFamily hk c ε r δ R₀ R₁ s (data.χ.symm z)) (nhds x) := by
      have hcontNorm : Continuous (fun w : MorseModel (m + 1) => morseNorm (m + 1) w) := by
        dsimp [morseNorm]
        exact continuous_norm.comp (PiLp.continuous_toLp (p := (2 : ENNReal)) (β := fun _ : Fin (m + 1) => ℝ))
      have hopen : IsOpen (data.χ '' {w : MorseModel (m + 1) | morseNorm (m + 1) w < R₁'}) := by
        exact data.χ.isOpen_image_of_subset_source (isOpen_lt hcontNorm continuous_const) (by
          intro w hw
          exact data.closedBall_subset_source w (le_of_lt (lt_of_lt_of_le hw hR₁₂R)))
      have hmem : x ∈ data.χ '' {w : MorseModel (m + 1) | morseNorm (m + 1) w < R₁'} := by
        exact ⟨y, lt_of_le_of_lt hy hR₁₂, hxy⟩
      refine Filter.mem_of_superset (hopen.mem_nhds hmem) ?_
      intro z hz
      rcases hz with ⟨w, hw, hzw⟩
      have hsrcw : w ∈ data.χ.source := data.closedBall_subset_source w (le_of_lt (lt_of_lt_of_le hw hR₁₂R))
      have h1 : morseRoundedFunction hk c ε r δ R₀ R₁ data z =
          CellAttachment.modelRoundedFunction hk c ε r δ R₀ R₁ (data.χ.symm z) := by
        exact morseRoundedFunction_eq_model_of_mem_openBall hk c ε r δ R₀ R₁ R₁' data hR hR0 hR₁₂ hR₁₂R
          ⟨w, hw, hzw⟩
      have h2 : f z = morseNormalForm hk c w := by
        rw [← hzw]
        exact data.normalForm_on w (le_of_lt (lt_of_lt_of_le hw hR₁₂R))
      dsimp [morseSublevelIsotopyFamily, CellAttachment.modelSublevelFamily]
      rw [h1]
      rw [h2]
      congr 1
      rw [← hzw]
      rw [data.χ.left_inv hsrcw]
    have hcrit' : mfderiv I 𝓘(ℝ, ℝ) (fun z : M =>
        CellAttachment.modelSublevelFamily hk c ε r δ R₀ R₁ s (data.χ.symm z)) x = 0 := by
      have hge0 : mfderiv I 𝓘(ℝ, ℝ) (fun z : M =>
          morseSublevelIsotopyFamily hk c ε r δ R₀ R₁ data s z) x =
          mfderiv I 𝓘(ℝ, ℝ) (fun z : M =>
            CellAttachment.modelSublevelFamily hk c ε r δ R₀ R₁ s (data.χ.symm z)) x :=
        Filter.EventuallyEq.mfderiv_eq (I := I) (I' := 𝓘(ℝ, ℝ)) (x := x)
          (f₁ := fun z : M => morseSublevelIsotopyFamily hk c ε r δ R₀ R₁ data s z)
          (f := fun z : M => CellAttachment.modelSublevelFamily hk c ε r δ R₀ R₁ s (data.χ.symm z)) hloc
      rw [hge0] at hcrit
      exact hcrit
    have hmdχ : MDifferentiableAt 𝓘(ℝ, MorseModel (m + 1)) I data.χ y :=
      hχmd.mdifferentiableAt (by simp)
    have hmdcomp : mfderiv I 𝓘(ℝ, ℝ) (fun z : M =>
        CellAttachment.modelSublevelFamily hk c ε r δ R₀ R₁ s (data.χ.symm z)) x =
        (fderiv ℝ (fun z : MorseModel (m + 1) =>
          CellAttachment.modelSublevelFamily hk c ε r δ R₀ R₁ s z) y).comp
          (mfderiv I 𝓘(ℝ, MorseModel (m + 1)) data.χ.symm x) := by
      have hm := mfderiv_comp (x := x) (f := data.χ.symm)
        (g := fun z : MorseModel (m + 1) =>
          CellAttachment.modelSublevelFamily hk c ε r δ R₀ R₁ s z)
        (hf := hχsmd.mdifferentiableAt (by simp))
        (hg := by
          simpa [hsymm] using (CellAttachment.differentiableAt_modelSublevelFamily hk c ε r δ R₀ R₁ s y).mdifferentiableAt)
      change mfderiv I 𝓘(ℝ, ℝ)
          ((fun z : MorseModel (m + 1) =>
            CellAttachment.modelSublevelFamily hk c ε r δ R₀ R₁ s z) ∘ data.χ.symm) x = _
      rw [hm, hsymm, mfderiv_eq_fderiv]
      rfl
    have hzero : (fderiv ℝ (fun z : MorseModel (m + 1) =>
        CellAttachment.modelSublevelFamily hk c ε r δ R₀ R₁ s z) y).comp
          (mfderiv I 𝓘(ℝ, MorseModel (m + 1)) data.χ.symm x) = 0 := by
      rw [← hmdcomp]
      exact hcrit'
    have hleft : (mfderiv I 𝓘(ℝ, MorseModel (m + 1)) data.χ.symm x).comp
        (mfderiv 𝓘(ℝ, MorseModel (m + 1)) I data.χ y) = ContinuousLinearMap.id ℝ (MorseModel (m + 1)) := by
      have hcomp2 := mfderiv_comp (x := y) (f := data.χ)
        (g := fun z : M => data.χ.symm z)
        (hf := hmdχ)
        (hg := by
          have hsmd' : ContMDiffAt I 𝓘(ℝ, MorseModel (m + 1)) (↑(⊤ : ℕ∞) : WithTop ℕ∞)
              data.χ.symm (data.χ y) := by
            simpa [hxy] using hχsmd
          exact hsmd'.mdifferentiableAt (by simp))
      have hid0 : mfderiv 𝓘(ℝ, MorseModel (m + 1)) 𝓘(ℝ, MorseModel (m + 1))
          (fun z : MorseModel (m + 1) => data.χ.symm (data.χ z)) y =
          mfderiv 𝓘(ℝ, MorseModel (m + 1)) 𝓘(ℝ, MorseModel (m + 1)) (fun z : MorseModel (m + 1) => z) y :=
        Filter.EventuallyEq.mfderiv_eq (I := 𝓘(ℝ, MorseModel (m + 1))) (I' := 𝓘(ℝ, MorseModel (m + 1)))
          (x := y) (f₁ := fun z : MorseModel (m + 1) => data.χ.symm (data.χ z))
          (f := fun z : MorseModel (m + 1) => z) (by
            have hcontNorm : Continuous (fun z : MorseModel (m + 1) => morseNorm (m + 1) z) := by
              dsimp [morseNorm]
              exact continuous_norm.comp (PiLp.continuous_toLp (p := (2 : ENNReal)) (β := fun _ : Fin (m + 1) => ℝ))
            have hnh : {z : MorseModel (m + 1) | morseNorm (m + 1) z < data.R} ∈ nhds y :=
              (isOpen_lt hcontNorm continuous_const).mem_nhds hyRs
            refine Filter.mem_of_superset hnh ?_
            intro z hz
            exact data.χ.left_inv (data.closedBall_subset_source z (le_of_lt hz)))
      have hid' : mfderiv 𝓘(ℝ, MorseModel (m + 1)) 𝓘(ℝ, MorseModel (m + 1))
          (fun z : MorseModel (m + 1) => data.χ.symm (data.χ z)) y =
          ContinuousLinearMap.id ℝ (MorseModel (m + 1)) := by
        rw [hid0]
        exact mfderiv_id
      have hcomp' : (mfderiv I 𝓘(ℝ, MorseModel (m + 1)) data.χ.symm (data.χ y)).comp
          (mfderiv 𝓘(ℝ, MorseModel (m + 1)) I data.χ y) =
          ContinuousLinearMap.id ℝ (MorseModel (m + 1)) := hcomp2.symm.trans hid'
      rw [hxy] at hcomp'
      exact hcomp'
    have hcontr : fderiv ℝ (fun z : MorseModel (m + 1) =>
        CellAttachment.modelSublevelFamily hk c ε r δ R₀ R₁ s z) y = 0 := by
      have hreassoc : ((fderiv ℝ (fun z : MorseModel (m + 1) =>
          CellAttachment.modelSublevelFamily hk c ε r δ R₀ R₁ s z) y).comp
            (mfderiv I 𝓘(ℝ, MorseModel (m + 1)) data.χ.symm x)).comp
            (mfderiv 𝓘(ℝ, MorseModel (m + 1)) I data.χ y) =
          (fderiv ℝ (fun z : MorseModel (m + 1) =>
            CellAttachment.modelSublevelFamily hk c ε r δ R₀ R₁ s z) y).comp
            ((mfderiv I 𝓘(ℝ, MorseModel (m + 1)) data.χ.symm x).comp
              (mfderiv 𝓘(ℝ, MorseModel (m + 1)) I data.χ y)) := by
        ext v
        rfl
      have hfinal : (fderiv ℝ (fun z : MorseModel (m + 1) =>
          CellAttachment.modelSublevelFamily hk c ε r δ R₀ R₁ s z) y).comp
          (ContinuousLinearMap.id ℝ (MorseModel (m + 1))) = 0 := by
        have hrew : ((fderiv ℝ (fun z : MorseModel (m + 1) =>
            CellAttachment.modelSublevelFamily hk c ε r δ R₀ R₁ s z) y).comp
              (mfderiv I 𝓘(ℝ, MorseModel (m + 1)) data.χ.symm x)).comp
              (mfderiv 𝓘(ℝ, MorseModel (m + 1)) I data.χ y) = 0 := by
            rw [hzero]
            exact ContinuousLinearMap.zero_comp _
        rw [hreassoc, hleft] at hrew
        exact hrew
      ext v
      have hv := congrArg (fun L : (MorseModel (m + 1) →L[ℝ] ℝ) => L v) hfinal
      simpa using hv
    exact hFder hcontr
  · have hval : f x ∈ Set.Icc (c - ε) (c + ε) := by
      have h1 : morseRoundedFunction hk c ε r δ R₀ R₁ data x = f x + ε :=
        morseRoundedFunction_eq_f_add_eps_of_not_mem_closedBall hk c ε r δ R₀ R₁ data hb
      dsimp [morseSublevelIsotopyFamily] at hx
      have h1' : (1 - s) * (f x + ε - c) + s * (f x - c - ε) = 0 := by
        rwa [h1] at hx
      have hsl : s ≤ 1 := hs.2
      have hs0 : 0 ≤ s := hs.1
      have hrew : (1 - s) * (f x + ε - c) + s * (f x - c - ε) =
          f x - c + (1 - 2 * s) * ε := by ring
      rw [hrew] at h1'
      constructor
      · nlinarith only [h1', hs0, hε]
      · nlinarith only [h1', hsl, hε]
    have hreg : ¬ IsCriticalPointAt I f x := hreg_f x hval
    have hconst : f x - c + (1 - 2 * s) * ε = -c + (1 - 2 * s) * ε + f x := by ring
    have heqF : (fun z : M => morseSublevelIsotopyFamily hk c ε r δ R₀ R₁ data s z) =ᶠ[nhds x]
        (fun z : M => f z - c + (1 - 2 * s) * ε) := by
      have hcontNorm : Continuous (fun w : MorseModel (m + 1) => morseNorm (m + 1) w) := by
        dsimp [morseNorm]
        exact continuous_norm.comp (PiLp.continuous_toLp (p := (2 : ENNReal)) (β := fun _ : Fin (m + 1) => ℝ))
      have hcmp : IsCompact ({w : MorseModel (m + 1) | morseNorm (m + 1) w ≤ R₁} : Set (MorseModel (m + 1))) := by
        have hbounded : Bornology.IsBounded {w : MorseModel (m + 1) | morseNorm (m + 1) w ≤ R₁} := by
          rw [Metric.isBounded_iff]
          refine ⟨2 * R₁, ?_⟩
          intro a ha b hb
          have ha' : ‖a‖ ≤ R₁ := le_trans (morseNorm_piNorm_le a) ha
          have hb' : ‖b‖ ≤ R₁ := le_trans (morseNorm_piNorm_le b) hb
          rw [dist_eq_norm]
          calc
            ‖a - b‖ ≤ ‖a‖ + ‖b‖ := norm_sub_le a b
            _ ≤ R₁ + R₁ := add_le_add ha' hb'
            _ = 2 * R₁ := (two_mul R₁).symm
        have hclosed' : IsClosed {w : MorseModel (m + 1) | morseNorm (m + 1) w ≤ R₁} := by
          have hpre : IsClosed ((fun w : MorseModel (m + 1) => morseNorm (m + 1) w) ⁻¹' Set.Iic R₁) :=
            by simpa using (hcontNorm.continuousOn.preimage_isClosed_of_isClosed isClosed_univ isClosed_Iic)
          change IsClosed ((fun w : MorseModel (m + 1) => morseNorm (m + 1) w) ⁻¹' Set.Iic R₁)
          exact hpre
        exact Metric.isCompact_iff_isClosed_bounded.2 ⟨hclosed', hbounded⟩
      have hsrc' : {w : MorseModel (m + 1) | morseNorm (m + 1) w ≤ R₁} ⊆ data.χ.source := by
        intro w hw
        exact data.closedBall_subset_source w (le_trans hw (le_trans (le_of_lt hR₁₂) hR₁₂R))
      have hclosedimg : IsClosed (data.χ '' {w : MorseModel (m + 1) | morseNorm (m + 1) w ≤ R₁}) := by
        have himg : IsCompact (data.χ '' {w : MorseModel (m + 1) | morseNorm (m + 1) w ≤ R₁}) :=
          hcmp.image_of_continuousOn (data.χ.continuousOn.mono hsrc')
        exact himg.isClosed
      have hopen : IsOpen (data.χ '' {w : MorseModel (m + 1) | morseNorm (m + 1) w ≤ R₁})ᶜ :=
        isOpen_compl_iff.mpr hclosedimg
      refine Filter.mem_of_superset (hopen.mem_nhds hb) ?_
      intro z hz
      have h1 : morseRoundedFunction hk c ε r δ R₀ R₁ data z = f z + ε :=
        morseRoundedFunction_eq_f_add_eps_of_not_mem_closedBall hk c ε r δ R₀ R₁ data hz
      dsimp [morseSublevelIsotopyFamily]
      rw [h1]
      ring
    intro hcrit
    have hcrit' : IsCriticalPointAt I (fun z : M => f z - c + (1 - 2 * s) * ε) x := by
      change mfderiv I 𝓘(ℝ, ℝ) (fun z : M =>
        morseSublevelIsotopyFamily hk c ε r δ R₀ R₁ data s z) x = 0 at hcrit
      change mfderiv I 𝓘(ℝ, ℝ) (fun z : M => f z - c + (1 - 2 * s) * ε) x = 0
      have hfmdF : MDifferentiableAt I 𝓘(ℝ, ℝ) (fun z : M =>
          morseSublevelIsotopyFamily hk c ε r δ R₀ R₁ data s z) x := by
        have hF : ContMDiff I 𝓘(ℝ, ℝ) (↑(⊤ : ℕ∞) : WithTop ℕ∞)
            (fun z : M => morseSublevelIsotopyFamily hk c ε r δ R₀ R₁ data s z) := by
          exact (contMDiff_morseSublevelIsotopyFamily hk c ε r δ R₀ R₁ R₁' data hf hR hR0 hR₁₂ hR₁₂R hR₁₂R').comp
            (contMDiff_id.prodMk contMDiff_const)
        exact hF.contMDiffAt.mdifferentiableAt (by simp)
      have hfmdF' : MDifferentiableAt I 𝓘(ℝ, ℝ) (fun z : M => f z - c + (1 - 2 * s) * ε) x := by
        exact (hf.contMDiffAt.sub contMDiffAt_const).add contMDiffAt_const |>.mdifferentiableAt (by simp)
      have heq := Filter.EventuallyEq.mfderiv_eq (I := I) (I' := 𝓘(ℝ, ℝ)) (x := x)
        (f₁ := fun z : M => morseSublevelIsotopyFamily hk c ε r δ R₀ R₁ data s z)
        (f := fun z : M => f z - c + (1 - 2 * s) * ε) heqF
      rw [heq] at hcrit
      exact hcrit
    have hcritf : IsCriticalPointAt I f x := by
      exact (constant_shift_criticalPoint (m := m) (H := H) (M := M) (I := I)
        (f := f) (x := x) (a := -c + (1 - 2 * s) * ε) hf (by
          simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using hcrit'))
    exact hreg hcritf

theorem isCompact_morseSublevelIsotopyFamily_strip {m k : ℕ} (hk : k ≤ m + 1)
    (c ε r δ R₀ R₁ R₁' a : ℝ) {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M]
    [ChartedSpace H M] [T2Space M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hf : ContMDiff I 𝓘(ℝ, ℝ) (↑(⊤ : ℕ∞) : WithTop ℕ∞) f)
    (ε₀ : ℝ) (hε : 0 < ε) (hR : R₀ < R₁) (hR0 : 0 ≤ R₀)
    (hR₁₂ : R₁ < R₁') (hR₁₂R : R₁' ≤ data.R) (hR₁₂R' : R₁' ≤ data.smoothRadius)
    (haε : ε + 2 * ε₀ ≤ a)
    (hcompact : IsCompact (f ⁻¹' Set.Icc (c - a) (c + a))) :
    IsCompact {q : M × ℝ | |morseSublevelIsotopyFamily hk c ε r δ R₀ R₁ data q.2 q.1| ≤ 2 * ε₀ ∧
      q.2 ∈ Set.Icc 0 1} := by
  classical
  let F : M × ℝ → ℝ := fun q => morseSublevelIsotopyFamily hk c ε r δ R₀ R₁ data q.2 q.1
  have hFcont : Continuous F := by
    dsimp [F]
    exact (contMDiff_morseSublevelIsotopyFamily hk c ε r δ R₀ R₁ R₁' data hf hR hR0 hR₁₂ hR₁₂R hR₁₂R').continuous
  let A : Set (M × ℝ) := (data.χ '' {y : MorseModel (m + 1) | CellAttachment.morseNorm (m + 1) y ≤ R₁}) ×ˢ Set.Icc 0 1
  let B : Set (M × ℝ) := (f ⁻¹' Set.Icc (c - a) (c + a)) ×ˢ Set.Icc 0 1
  have hSclosed : IsClosed {q : M × ℝ | |F q| ≤ 2 * ε₀ ∧ q.2 ∈ Set.Icc 0 1} := by
    have hle : IsClosed {q : M × ℝ | |F q| ≤ 2 * ε₀} := by
      have hcont : Continuous (fun q : M × ℝ => |F q|) := continuous_abs.comp hFcont
      exact isClosed_le hcont continuous_const
    exact hle.inter (isClosed_Icc.preimage continuous_snd)
  have hsub : {q : M × ℝ | |F q| ≤ 2 * ε₀ ∧ q.2 ∈ Set.Icc 0 1} ⊆ A ∪ B := by
    intro q hq
    by_cases hx : q.1 ∈ data.χ '' {y : MorseModel (m + 1) | CellAttachment.morseNorm (m + 1) y ≤ R₁}
    · left
      exact ⟨hx, hq.2⟩
    · right
      have hg : morseRoundedFunction hk c ε r δ R₀ R₁ data q.1 = f q.1 + ε :=
        morseRoundedFunction_eq_f_add_eps_of_not_mem_closedBall hk c ε r δ R₀ R₁ data hx
      have hFval : F q = f q.1 - c + ε * (1 - 2 * q.2) := by
        dsimp [F, morseSublevelIsotopyFamily]
        rw [hg]
        ring
      have hb1 : |1 - 2 * q.2| ≤ 1 := by
        rw [abs_le]
        constructor <;> nlinarith only [hq.2.1, hq.2.2]
      have hb : |f q.1 - c| ≤ a := by
        have hle : |f q.1 - c| ≤ |F q| + |ε * (1 - 2 * q.2)| := by
          have hsub' : f q.1 - c = F q - ε * (1 - 2 * q.2) := by
            rw [hFval]
            ring
          rw [hsub']
          calc
            |F q - ε * (1 - 2 * q.2)| ≤ |F q| + |ε * (1 - 2 * q.2)| := by
              rw [sub_eq_add_neg]
              simpa [abs_neg] using
                (abs_add_le (F q) (-(ε * (1 - 2 * q.2))) :
                  |F q + (-(ε * (1 - 2 * q.2)))| ≤ |F q| + |-(ε * (1 - 2 * q.2))|)
            _ = |F q| + |ε * (1 - 2 * q.2)| := rfl
        have hεb : |ε * (1 - 2 * q.2)| ≤ ε := by
          rw [abs_mul, abs_of_pos hε]
          simpa using (mul_le_mul_of_nonneg_left hb1 (le_of_lt hε))
        have hFb : |F q| ≤ 2 * ε₀ := hq.1
        exact le_trans hle (by nlinarith only [hεb, hFb, haε])
      have habs := abs_le.mp hb
      exact ⟨⟨by nlinarith only [habs.1], by nlinarith only [habs.2]⟩, hq.2⟩
  have hball : IsCompact {y : MorseModel (m + 1) | CellAttachment.morseNorm (m + 1) y ≤ R₁} := by
    have hcl : IsClosed {y : MorseModel (m + 1) | CellAttachment.morseNorm (m + 1) y ≤ R₁} := by
      have hcont : Continuous (fun y : MorseModel (m + 1) => CellAttachment.morseNorm (m + 1) y) := by
        dsimp [CellAttachment.morseNorm]
        exact continuous_norm.comp (PiLp.continuous_toLp (p := (2 : ENNReal)) (β := fun _ : Fin (m + 1) => ℝ))
      exact isClosed_le hcont continuous_const
    have hbdd : {y : MorseModel (m + 1) | CellAttachment.morseNorm (m + 1) y ≤ R₁} ⊆
        Metric.closedBall (0 : MorseModel (m + 1)) R₁ := by
      intro y hy
      exact Metric.mem_closedBall.mpr (by
        simpa [dist_eq_norm] using le_trans (CellAttachment.morseNorm_piNorm_le y) hy)
    exact (isCompact_closedBall (0 : MorseModel (m + 1)) R₁).of_isClosed_subset hcl hbdd
  have hA : IsCompact A := by
    have hsrc : {y : MorseModel (m + 1) | CellAttachment.morseNorm (m + 1) y ≤ R₁} ⊆ data.χ.source := by
      intro y hy
      exact data.closedBall_subset_source y (le_trans hy (le_of_lt (lt_of_lt_of_le hR₁₂ hR₁₂R)))
    have himg : IsCompact (data.χ '' {y : MorseModel (m + 1) | CellAttachment.morseNorm (m + 1) y ≤ R₁}) :=
      hball.image_of_continuousOn (data.χ.continuousOn.mono hsrc)
    dsimp [A]
    exact himg.prod isCompact_Icc
  have hB : IsCompact B := by
    dsimp [B]
    exact hcompact.prod isCompact_Icc
  exact (hA.union hB).of_isClosed_subset hSclosed hsub

theorem morseSublevelIsotopyFamily_criticalPoint_not_in_strip {m k : ℕ} (hk : k ≤ m + 1)
    (c ε r δ R₀ R₁ : ℝ) {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M]
    [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hε : 0 < ε) (hδ : 0 < δ) (hδr : δ < r ^ 2) (hR : R₀ < R₁) (hR0 : 0 ≤ R₀)
    (hrsq : r ^ 2 = 2 * ε) (ε₀ : ℝ) (hε₀ : 2 * ε₀ < ε)
    (s : ℝ) :
    |morseSublevelIsotopyFamily hk c ε r δ R₀ R₁ data s data.p| > 2 * ε₀ := by
  classical
  have hF : morseSublevelIsotopyFamily hk c ε r δ R₀ R₁ data s data.p =
      CellAttachment.modelSublevelFamily hk c ε r δ R₀ R₁ s 0 := by
    have hsrc0 : (0 : MorseModel (m + 1)) ∈ data.χ.source :=
      data.closedBall_subset_source 0 (by simpa [CellAttachment.morseNorm] using (le_of_lt data.radius_pos))
    have hg : morseRoundedFunction hk c ε r δ R₀ R₁ data data.p =
        CellAttachment.modelRoundedFunction hk c ε r δ R₀ R₁ 0 := by
      have hmem : data.p ∈ data.χ '' {y : MorseModel (m + 1) | CellAttachment.morseNorm (m + 1) y ≤ R₁} := by
        refine ⟨0, ?_, data.map_zero⟩
        simpa [CellAttachment.morseNorm] using (le_of_lt (lt_of_le_of_lt hR0 hR))
      have heq := morseRoundedFunction_eq_model_of_mem_closedBall hk c ε r δ R₀ R₁ data hmem
      rw [heq]
      have hsymm : data.χ.symm data.p = 0 := by
        rw [← data.map_zero]
        exact data.χ.left_inv hsrc0
      rw [hsymm]
    have hf : f data.p = CellAttachment.morseNormalForm hk c 0 := by
      rw [← data.map_zero]
      exact data.normalForm_on 0 (by simpa [CellAttachment.morseNorm] using (le_of_lt data.radius_pos))
    dsimp [morseSublevelIsotopyFamily, CellAttachment.modelSublevelFamily]
    rw [hg, hf]
  have hsplit := CellAttachment.modelSublevelFamily_value_split hk c ε r δ R₀ R₁ s (0 : MorseModel (m + 1))
    (by
      have hz : CellAttachment.posPart hk (0 : MorseModel (m + 1)) = 0 := by
        ext j
        simp [CellAttachment.posPart]
      simp [hz])
  have hval : CellAttachment.modelSublevelFamily hk c ε r δ R₀ R₁ s 0 = -ε := by
    have hτ0 : Real.smoothTransition ((CellAttachment.morseNorm (m + 1) (0 : MorseModel (m + 1)) ^ 2 - R₀ ^ 2) /
        (R₁ ^ 2 - R₀ ^ 2)) = 0 := by
      apply Real.smoothTransition.zero_of_nonpos
      have hden : 0 < R₁ ^ 2 - R₀ ^ 2 := by
        have hlt : |R₀| < |R₁| := by
          rw [abs_of_nonneg hR0, abs_of_nonneg (le_of_lt (lt_of_le_of_lt hR0 hR))]
          exact hR
        have hsq : R₀ ^ 2 < R₁ ^ 2 := sq_lt_sq.mpr hlt
        exact sub_pos.mpr hsq
      have hnum : 0 ≤ R₀ ^ 2 := by positivity
      simp [CellAttachment.morseNorm]
      have hnum' : -R₀ ^ 2 ≤ 0 := by nlinarith only [hnum]
      simpa using (div_nonpos_of_nonpos_of_nonneg hnum' (le_of_lt hden))
    have hneg0 : ‖CellAttachment.negPart hk (0 : MorseModel (m + 1))‖ ^ 2 = 0 := by
      have hz : CellAttachment.negPart hk (0 : MorseModel (m + 1)) = 0 := by
        ext j
        simp [CellAttachment.negPart]
      rw [hz]
      simp
    have hcap : CellAttachment.smoothCap ε r δ 0 = r ^ 2 := by
      exact CellAttachment.smoothCap_lower hδ (by nlinarith only [hδr, hε])
    rw [hsplit]
    rw [hτ0]
    rw [hneg0]
    rw [hcap]
    rw [hrsq]
    ring
  rw [hF, hval]
  have habs : |-ε| = ε := by
    rw [abs_of_neg (neg_neg_of_pos hε)]
    ring
  rw [habs]
  nlinarith only [hε₀]

theorem no_critical_morseSublevelIsotopyFamily_strip {m k : ℕ} (hk : k ≤ m + 1)
    (c ε r δ R₀ R₁ R₁' a ε₀ : ℝ) {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M]
    [ChartedSpace H M] [T2Space M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hε : 0 < ε) (hδ : 0 < δ) (hδr : δ < r ^ 2) (hR : R₀ < R₁) (hR0 : 0 ≤ R₀)
    (hbig : 2 * (r ^ 2 + 2 * ε + δ) ≤ R₀ ^ 2) (hδR : 40 * δ < R₁ ^ 2 - R₀ ^ 2)
    (hε₀le : 2 * ε₀ < min (min ε (r ^ 2 / 2)) ((r ^ 2 - δ) / 2))
    (hR₁₂ : R₁ < R₁') (hR₁₂R : R₁' ≤ data.R) (hR₁₂R' : R₁' ≤ data.smoothRadius)
    (hf : ContMDiff I 𝓘(ℝ, ℝ) (↑(⊤ : ℕ∞) : WithTop ℕ∞) f)
    (haε : ε + 2 * ε₀ ≤ a)
    (hunique : ∀ x : M, f x ∈ Set.Icc (c - a) (c + a) →
      x = data.p ∨ ¬ IsCriticalPointAt I f x)
    (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) {x : M}
    (hx : |morseSublevelIsotopyFamily hk c ε r δ R₀ R₁ data s x| ≤ 2 * ε₀) :
    ¬ IsCriticalPointAt I (fun z : M => morseSublevelIsotopyFamily hk c ε r δ R₀ R₁ data s z) x := by
  by_cases hb : x ∈ data.χ '' {y : MorseModel (m + 1) | CellAttachment.morseNorm (m + 1) y ≤ R₁}
  · rcases hb with ⟨y, hy, hxy⟩
    have hsrc : y ∈ data.χ.source := data.closedBall_subset_source y (le_trans hy (le_trans (le_of_lt hR₁₂) hR₁₂R))
    have hsymm : data.χ.symm x = y := by
      rw [← hxy]
      exact data.χ.left_inv hsrc
    have hyR : CellAttachment.morseNorm (m + 1) y < data.smoothRadius :=
      lt_of_lt_of_le (lt_of_le_of_lt hy hR₁₂) hR₁₂R'
    have hyRball : y ∈ Metric.ball (0 : MorseModel (m + 1)) data.smoothRadius := by
      rw [Metric.mem_ball, dist_zero_right]
      exact lt_of_le_of_lt (CellAttachment.morseNorm_piNorm_le y) hyR
    have hyRs : CellAttachment.morseNorm (m + 1) y < data.R :=
      lt_of_lt_of_le (lt_of_le_of_lt hy hR₁₂) hR₁₂R
    have hsrc' : y ∈ data.χ.source := data.closedBall_subset_source y (le_of_lt hyRs)
    have hmodelVal : |CellAttachment.modelSublevelFamily hk c ε r δ R₀ R₁ s y| ≤ 2 * ε₀ := by
      have heq : morseSublevelIsotopyFamily hk c ε r δ R₀ R₁ data s x =
          CellAttachment.modelSublevelFamily hk c ε r δ R₀ R₁ s y := by
        have h1 : morseRoundedFunction hk c ε r δ R₀ R₁ data x =
            CellAttachment.modelRoundedFunction hk c ε r δ R₀ R₁ y := by
          rw [morseRoundedFunction_eq_model_of_mem_closedBall hk c ε r δ R₀ R₁ data ⟨y, hy, hxy⟩]
          rw [← hsymm]
        have h2 : f x = CellAttachment.morseNormalForm hk c y := by
          rw [← hxy]
          exact data.normalForm_on y (le_of_lt hyRs)
        dsimp [morseSublevelIsotopyFamily, CellAttachment.modelSublevelFamily]
        rw [h1, h2]
      simpa [heq] using hx
    have hFder : fderiv ℝ (fun z : MorseModel (m + 1) =>
        CellAttachment.modelSublevelFamily hk c ε r δ R₀ R₁ s z) y ≠ 0 :=
      CellAttachment.modelSublevelFamily_notCritical_of_strip hk c ε r δ R₀ R₁ ε₀
        hε hδ hδr hR hR0 hbig hδR hε₀le s hs y hmodelVal
    have hχmd : ContMDiffAt 𝓘(ℝ, MorseModel (m + 1)) I (↑(⊤ : ℕ∞) : WithTop ℕ∞) data.χ y :=
      (data.contMDiffOn y hyRball).contMDiffAt (Metric.isOpen_ball.mem_nhds hyRball)
    have hχsmd : ContMDiffAt I 𝓘(ℝ, MorseModel (m + 1)) (↑(⊤ : ℕ∞) : WithTop ℕ∞)
        data.χ.symm x := by
      have hxball : x ∈ data.χ '' (data.χ.source ∩ Metric.ball (0 : MorseModel (m + 1)) data.smoothRadius) := by
        exact ⟨y, ⟨hsrc', hyRball⟩, hxy⟩
      have hopen : IsOpen (data.χ '' (data.χ.source ∩ Metric.ball (0 : MorseModel (m + 1)) data.smoothRadius)) := by
        exact data.χ.isOpen_image_of_subset_source (data.χ.open_source.inter Metric.isOpen_ball)
          Set.inter_subset_left
      have hsub : data.χ '' (data.χ.source ∩ Metric.ball (0 : MorseModel (m + 1)) data.smoothRadius) ⊆
          data.χ '' Metric.ball (0 : MorseModel (m + 1)) data.smoothRadius := by
        intro z hz
        rcases hz with ⟨w, hw, hzw⟩
        exact ⟨w, hw.2, hzw⟩
      exact (data.symm_contMDiffOn.mono hsub x hxball).contMDiffAt (hopen.mem_nhds hxball)
    have hsmd : ContMDiffAt I 𝓘(ℝ, ℝ) (↑(⊤ : ℕ∞) : WithTop ℕ∞)
        (fun z : M => CellAttachment.modelSublevelFamily hk c ε r δ R₀ R₁ s (data.χ.symm z)) x := by
      have hmd : ContMDiffAt 𝓘(ℝ, MorseModel (m + 1)) 𝓘(ℝ, ℝ) (↑(⊤ : ℕ∞) : WithTop ℕ∞)
          (fun z : MorseModel (m + 1) => CellAttachment.modelSublevelFamily hk c ε r δ R₀ R₁ s z) y := by
        have hc1 : ContDiffAt ℝ (⊤ : ℕ∞)
            (CellAttachment.modelRoundedFunction hk c ε r δ R₀ R₁) y :=
          (CellAttachment.contDiff_modelRoundedFunction hk c ε r δ R₀ R₁).contDiffAt
        have hc2 : ContDiffAt ℝ (⊤ : ℕ∞) (fun z : MorseModel (m + 1) => morseNormalForm hk c z) y :=
          (contDiff_morseNormalForm hk c).contDiffAt
        have hc3 : ContDiffAt ℝ (⊤ : ℕ∞)
            (fun z : MorseModel (m + 1) =>
              (1 - s) * (CellAttachment.modelRoundedFunction hk c ε r δ R₀ R₁ z - c) +
                s * (morseNormalForm hk c z - c - ε)) y := by
          exact ((hc1.sub contDiffAt_const).const_smul (1 - s)).add
            ((hc2.sub contDiffAt_const).sub contDiffAt_const |>.const_smul s)
        have hEq : (fun z : MorseModel (m + 1) =>
            CellAttachment.modelSublevelFamily hk c ε r δ R₀ R₁ s z) =
            fun z : MorseModel (m + 1) =>
              (1 - s) * (CellAttachment.modelRoundedFunction hk c ε r δ R₀ R₁ z - c) +
                s * (morseNormalForm hk c z - c - ε) := by
          funext z
          rfl
        exact (hEq ▸ hc3).contMDiffAt
      exact ContMDiffAt.comp_of_eq hmd hχsmd hsymm
    intro hcrit
    change mfderiv I 𝓘(ℝ, ℝ) (fun z : M =>
      morseSublevelIsotopyFamily hk c ε r δ R₀ R₁ data s z) x = 0 at hcrit
    have hloc : Filter.Eventually (fun z : M =>
        morseSublevelIsotopyFamily hk c ε r δ R₀ R₁ data s z =
          CellAttachment.modelSublevelFamily hk c ε r δ R₀ R₁ s (data.χ.symm z)) (nhds x) := by
      have hcontNorm : Continuous (fun w : MorseModel (m + 1) => CellAttachment.morseNorm (m + 1) w) := by
        dsimp [CellAttachment.morseNorm]
        exact continuous_norm.comp (PiLp.continuous_toLp (p := (2 : ENNReal)) (β := fun _ : Fin (m + 1) => ℝ))
      have hopen : IsOpen (data.χ '' {w : MorseModel (m + 1) | CellAttachment.morseNorm (m + 1) w < R₁'}) := by
        exact data.χ.isOpen_image_of_subset_source (isOpen_lt hcontNorm continuous_const) (by
          intro w hw
          exact data.closedBall_subset_source w (le_of_lt (lt_of_lt_of_le hw hR₁₂R)))
      have hmem : x ∈ data.χ '' {w : MorseModel (m + 1) | CellAttachment.morseNorm (m + 1) w < R₁'} := by
        exact ⟨y, lt_of_le_of_lt hy hR₁₂, hxy⟩
      refine Filter.mem_of_superset (hopen.mem_nhds hmem) ?_
      intro z hz
      rcases hz with ⟨w, hw, hzw⟩
      have hsrcw : w ∈ data.χ.source := data.closedBall_subset_source w (le_of_lt (lt_of_lt_of_le hw hR₁₂R))
      have h1 : morseRoundedFunction hk c ε r δ R₀ R₁ data z =
          CellAttachment.modelRoundedFunction hk c ε r δ R₀ R₁ (data.χ.symm z) := by
        exact morseRoundedFunction_eq_model_of_mem_openBall hk c ε r δ R₀ R₁ R₁' data hR hR0 hR₁₂ hR₁₂R
          ⟨w, hw, hzw⟩
      have h2 : f z = CellAttachment.morseNormalForm hk c w := by
        rw [← hzw]
        exact data.normalForm_on w (le_of_lt (lt_of_lt_of_le hw hR₁₂R))
      dsimp [morseSublevelIsotopyFamily, CellAttachment.modelSublevelFamily]
      rw [h1]
      rw [h2]
      congr 1
      rw [← hzw]
      rw [data.χ.left_inv hsrcw]
    have hcrit' : mfderiv I 𝓘(ℝ, ℝ) (fun z : M =>
        CellAttachment.modelSublevelFamily hk c ε r δ R₀ R₁ s (data.χ.symm z)) x = 0 := by
      have hge0 : mfderiv I 𝓘(ℝ, ℝ) (fun z : M =>
          morseSublevelIsotopyFamily hk c ε r δ R₀ R₁ data s z) x =
          mfderiv I 𝓘(ℝ, ℝ) (fun z : M =>
            CellAttachment.modelSublevelFamily hk c ε r δ R₀ R₁ s (data.χ.symm z)) x :=
        Filter.EventuallyEq.mfderiv_eq (I := I) (I' := 𝓘(ℝ, ℝ)) (x := x)
          (f₁ := fun z : M => morseSublevelIsotopyFamily hk c ε r δ R₀ R₁ data s z)
          (f := fun z : M => CellAttachment.modelSublevelFamily hk c ε r δ R₀ R₁ s (data.χ.symm z)) hloc
      rw [hge0] at hcrit
      exact hcrit
    have hmdχ : MDifferentiableAt 𝓘(ℝ, MorseModel (m + 1)) I data.χ y :=
      hχmd.mdifferentiableAt (by simp)
    have hmdcomp : mfderiv I 𝓘(ℝ, ℝ) (fun z : M =>
        CellAttachment.modelSublevelFamily hk c ε r δ R₀ R₁ s (data.χ.symm z)) x =
        (fderiv ℝ (fun z : MorseModel (m + 1) =>
          CellAttachment.modelSublevelFamily hk c ε r δ R₀ R₁ s z) y).comp
          (mfderiv I 𝓘(ℝ, MorseModel (m + 1)) data.χ.symm x) := by
      have hm := mfderiv_comp (x := x) (f := data.χ.symm)
        (g := fun z : MorseModel (m + 1) =>
          CellAttachment.modelSublevelFamily hk c ε r δ R₀ R₁ s z)
        (hf := hχsmd.mdifferentiableAt (by simp))
        (hg := by
          simpa [hsymm] using (CellAttachment.differentiableAt_modelSublevelFamily hk c ε r δ R₀ R₁ s y).mdifferentiableAt)
      change mfderiv I 𝓘(ℝ, ℝ)
          ((fun z : MorseModel (m + 1) =>
            CellAttachment.modelSublevelFamily hk c ε r δ R₀ R₁ s z) ∘ data.χ.symm) x = _
      rw [hm, hsymm, mfderiv_eq_fderiv]
      rfl
    have hzero : (fderiv ℝ (fun z : MorseModel (m + 1) =>
        CellAttachment.modelSublevelFamily hk c ε r δ R₀ R₁ s z) y).comp
          (mfderiv I 𝓘(ℝ, MorseModel (m + 1)) data.χ.symm x) = 0 := by
      rw [← hmdcomp]
      exact hcrit'
    have hleft : (mfderiv I 𝓘(ℝ, MorseModel (m + 1)) data.χ.symm x).comp
        (mfderiv 𝓘(ℝ, MorseModel (m + 1)) I data.χ y) = ContinuousLinearMap.id ℝ (MorseModel (m + 1)) := by
      have hcomp2 := mfderiv_comp (x := y) (f := data.χ)
        (g := fun z : M => data.χ.symm z)
        (hf := hmdχ)
        (hg := by
          have hsmd' : ContMDiffAt I 𝓘(ℝ, MorseModel (m + 1)) (↑(⊤ : ℕ∞) : WithTop ℕ∞)
              data.χ.symm (data.χ y) := by
            simpa [hxy] using hχsmd
          exact hsmd'.mdifferentiableAt (by simp))
      have hid0 : mfderiv 𝓘(ℝ, MorseModel (m + 1)) 𝓘(ℝ, MorseModel (m + 1))
          (fun z : MorseModel (m + 1) => data.χ.symm (data.χ z)) y =
          mfderiv 𝓘(ℝ, MorseModel (m + 1)) 𝓘(ℝ, MorseModel (m + 1)) (fun z : MorseModel (m + 1) => z) y :=
        Filter.EventuallyEq.mfderiv_eq (I := 𝓘(ℝ, MorseModel (m + 1))) (I' := 𝓘(ℝ, MorseModel (m + 1)))
          (x := y) (f₁ := fun z : MorseModel (m + 1) => data.χ.symm (data.χ z))
          (f := fun z : MorseModel (m + 1) => z) (by
            have hcontNorm : Continuous (fun z : MorseModel (m + 1) => CellAttachment.morseNorm (m + 1) z) := by
              dsimp [CellAttachment.morseNorm]
              exact continuous_norm.comp (PiLp.continuous_toLp (p := (2 : ENNReal)) (β := fun _ : Fin (m + 1) => ℝ))
            have hnh : {z : MorseModel (m + 1) | CellAttachment.morseNorm (m + 1) z < data.R} ∈ nhds y :=
              (isOpen_lt hcontNorm continuous_const).mem_nhds hyRs
            refine Filter.mem_of_superset hnh ?_
            intro z hz
            exact data.χ.left_inv (data.closedBall_subset_source z (le_of_lt hz)))
      have hid' : mfderiv 𝓘(ℝ, MorseModel (m + 1)) 𝓘(ℝ, MorseModel (m + 1))
          (fun z : MorseModel (m + 1) => data.χ.symm (data.χ z)) y =
          ContinuousLinearMap.id ℝ (MorseModel (m + 1)) := by
        rw [hid0]
        exact mfderiv_id
      have hcomp' : (mfderiv I 𝓘(ℝ, MorseModel (m + 1)) data.χ.symm (data.χ y)).comp
          (mfderiv 𝓘(ℝ, MorseModel (m + 1)) I data.χ y) =
          ContinuousLinearMap.id ℝ (MorseModel (m + 1)) := hcomp2.symm.trans hid'
      rw [hxy] at hcomp'
      exact hcomp'
    have hcontr : fderiv ℝ (fun z : MorseModel (m + 1) =>
        CellAttachment.modelSublevelFamily hk c ε r δ R₀ R₁ s z) y = 0 := by
      have hreassoc : ((fderiv ℝ (fun z : MorseModel (m + 1) =>
          CellAttachment.modelSublevelFamily hk c ε r δ R₀ R₁ s z) y).comp
            (mfderiv I 𝓘(ℝ, MorseModel (m + 1)) data.χ.symm x)).comp
            (mfderiv 𝓘(ℝ, MorseModel (m + 1)) I data.χ y) =
          (fderiv ℝ (fun z : MorseModel (m + 1) =>
            CellAttachment.modelSublevelFamily hk c ε r δ R₀ R₁ s z) y).comp
            ((mfderiv I 𝓘(ℝ, MorseModel (m + 1)) data.χ.symm x).comp
              (mfderiv 𝓘(ℝ, MorseModel (m + 1)) I data.χ y)) := by
        ext v
        rfl
      have hfinal : (fderiv ℝ (fun z : MorseModel (m + 1) =>
          CellAttachment.modelSublevelFamily hk c ε r δ R₀ R₁ s z) y).comp
          (ContinuousLinearMap.id ℝ (MorseModel (m + 1))) = 0 := by
        have hrew : ((fderiv ℝ (fun z : MorseModel (m + 1) =>
            CellAttachment.modelSublevelFamily hk c ε r δ R₀ R₁ s z) y).comp
              (mfderiv I 𝓘(ℝ, MorseModel (m + 1)) data.χ.symm x)).comp
              (mfderiv 𝓘(ℝ, MorseModel (m + 1)) I data.χ y) = 0 := by
            rw [hzero]
            exact ContinuousLinearMap.zero_comp _
        rw [hreassoc, hleft] at hrew
        exact hrew
      ext v
      have hv := congrArg (fun L : (MorseModel (m + 1) →L[ℝ] ℝ) => L v) hfinal
      simpa using hv
    exact hFder hcontr
  · have hval : f x ∈ Set.Icc (c - a) (c + a) := by
      have h1 : morseRoundedFunction hk c ε r δ R₀ R₁ data x = f x + ε :=
        morseRoundedFunction_eq_f_add_eps_of_not_mem_closedBall hk c ε r δ R₀ R₁ data hb
      dsimp [morseSublevelIsotopyFamily] at hx
      have hFval : (1 - s) * (f x + ε - c) + s * (f x - c - ε) = f x - c + (1 - 2 * s) * ε := by ring
      have hb1 : |1 - 2 * s| ≤ 1 := by
        rw [abs_le]
        constructor <;> nlinarith only [hs.1, hs.2]
      have hbnd : |f x - c| ≤ 2 * ε₀ + ε := by
        have hmain : |f x - c + (1 - 2 * s) * ε| ≤ 2 * ε₀ := by
          rw [← hFval]
          simpa [h1] using hx
        have hsub' : f x - c = (f x - c + (1 - 2 * s) * ε) - (1 - 2 * s) * ε := by ring
        have htri : |f x - c| ≤ |f x - c + (1 - 2 * s) * ε| + |(1 - 2 * s) * ε| := by
          calc
            |f x - c| = |(f x - c + (1 - 2 * s) * ε) + (-((1 - 2 * s) * ε))| := by
              apply congrArg abs
              ring
            _ ≤ |f x - c + (1 - 2 * s) * ε| + |(1 - 2 * s) * ε| := by
              simpa [abs_neg] using (abs_add_le (f x - c + (1 - 2 * s) * ε)
                (-((1 - 2 * s) * ε)) : |(f x - c + (1 - 2 * s) * ε) + (-((1 - 2 * s) * ε))| ≤
                  |f x - c + (1 - 2 * s) * ε| + |-((1 - 2 * s) * ε)|)
        have hεb : |(1 - 2 * s) * ε| ≤ ε := by
          rw [abs_mul, abs_of_pos hε]
          simpa using (mul_le_mul_of_nonneg_right hb1 (le_of_lt hε))
        nlinarith only [htri, hmain, hεb]
      have habs := abs_le.mp hbnd
      constructor <;> nlinarith only [habs.1, habs.2, haε]
    rcases hunique x hval with hxp | hnc
    · have hpimg : data.p ∈ data.χ '' {y : MorseModel (m + 1) | CellAttachment.morseNorm (m + 1) y ≤ R₁} := by
        refine ⟨0, ?_, data.map_zero⟩
        simpa [CellAttachment.morseNorm] using (le_of_lt (lt_of_le_of_lt hR0 hR))
      exact False.elim (hb (by simpa [hxp] using hpimg))
    · have hconst : f x - c + (1 - 2 * s) * ε = -c + (1 - 2 * s) * ε + f x := by ring
      have heqF : (fun z : M => morseSublevelIsotopyFamily hk c ε r δ R₀ R₁ data s z) =ᶠ[nhds x]
          (fun z : M => f z - c + (1 - 2 * s) * ε) := by
        have hcontNorm : Continuous (fun w : MorseModel (m + 1) => CellAttachment.morseNorm (m + 1) w) := by
          dsimp [CellAttachment.morseNorm]
          exact continuous_norm.comp (PiLp.continuous_toLp (p := (2 : ENNReal)) (β := fun _ : Fin (m + 1) => ℝ))
        have hcmp : IsCompact ({w : MorseModel (m + 1) | CellAttachment.morseNorm (m + 1) w ≤ R₁} : Set (MorseModel (m + 1))) := by
          have hbounded : Bornology.IsBounded {w : MorseModel (m + 1) | CellAttachment.morseNorm (m + 1) w ≤ R₁} := by
            rw [Metric.isBounded_iff]
            refine ⟨2 * R₁, ?_⟩
            intro a ha b hb
            have ha' : ‖a‖ ≤ R₁ := le_trans (CellAttachment.morseNorm_piNorm_le a) ha
            have hb' : ‖b‖ ≤ R₁ := le_trans (CellAttachment.morseNorm_piNorm_le b) hb
            rw [dist_eq_norm]
            calc
              ‖a - b‖ ≤ ‖a‖ + ‖b‖ := norm_sub_le a b
              _ ≤ R₁ + R₁ := add_le_add ha' hb'
              _ = 2 * R₁ := (two_mul R₁).symm
          have hclosed' : IsClosed {w : MorseModel (m + 1) | CellAttachment.morseNorm (m + 1) w ≤ R₁} := by
            have hpre : IsClosed ((fun w : MorseModel (m + 1) => CellAttachment.morseNorm (m + 1) w) ⁻¹' Set.Iic R₁) :=
              by simpa using (hcontNorm.continuousOn.preimage_isClosed_of_isClosed isClosed_univ isClosed_Iic)
            change IsClosed ((fun w : MorseModel (m + 1) =>
              CellAttachment.morseNorm (m + 1) w) ⁻¹' Set.Iic R₁)
            exact hpre
          exact Metric.isCompact_iff_isClosed_bounded.2 ⟨hclosed', hbounded⟩
        have hsrc' : {w : MorseModel (m + 1) | CellAttachment.morseNorm (m + 1) w ≤ R₁} ⊆ data.χ.source := by
          intro w hw
          exact data.closedBall_subset_source w (le_trans hw (le_trans (le_of_lt hR₁₂) hR₁₂R))
        have hclosedimg : IsClosed (data.χ '' {w : MorseModel (m + 1) | CellAttachment.morseNorm (m + 1) w ≤ R₁}) := by
          have himg : IsCompact (data.χ '' {w : MorseModel (m + 1) | CellAttachment.morseNorm (m + 1) w ≤ R₁}) :=
            hcmp.image_of_continuousOn (data.χ.continuousOn.mono hsrc')
          exact himg.isClosed
        have hopen : IsOpen (data.χ '' {w : MorseModel (m + 1) | CellAttachment.morseNorm (m + 1) w ≤ R₁})ᶜ :=
          isOpen_compl_iff.mpr hclosedimg
        refine Filter.mem_of_superset (hopen.mem_nhds hb) ?_
        intro z hz
        have h1 : morseRoundedFunction hk c ε r δ R₀ R₁ data z = f z + ε :=
          morseRoundedFunction_eq_f_add_eps_of_not_mem_closedBall hk c ε r δ R₀ R₁ data hz
        dsimp [morseSublevelIsotopyFamily]
        rw [h1]
        ring
      intro hcrit
      have hcrit' : IsCriticalPointAt I (fun z : M => f z - c + (1 - 2 * s) * ε) x := by
        change mfderiv I 𝓘(ℝ, ℝ) (fun z : M =>
          morseSublevelIsotopyFamily hk c ε r δ R₀ R₁ data s z) x = 0 at hcrit
        change mfderiv I 𝓘(ℝ, ℝ) (fun z : M => f z - c + (1 - 2 * s) * ε) x = 0
        have hfmdF : MDifferentiableAt I 𝓘(ℝ, ℝ) (fun z : M =>
            morseSublevelIsotopyFamily hk c ε r δ R₀ R₁ data s z) x := by
          have hF : ContMDiff I 𝓘(ℝ, ℝ) (↑(⊤ : ℕ∞) : WithTop ℕ∞)
              (fun z : M => morseSublevelIsotopyFamily hk c ε r δ R₀ R₁ data s z) := by
            exact (contMDiff_morseSublevelIsotopyFamily hk c ε r δ R₀ R₁ R₁' data hf hR hR0 hR₁₂ hR₁₂R hR₁₂R').comp
              (contMDiff_id.prodMk contMDiff_const)
          exact hF.contMDiffAt.mdifferentiableAt (by simp)
        have hfmdF' : MDifferentiableAt I 𝓘(ℝ, ℝ) (fun z : M => f z - c + (1 - 2 * s) * ε) x := by
          exact (hf.contMDiffAt.sub contMDiffAt_const).add contMDiffAt_const |>.mdifferentiableAt (by simp)
        have heq := Filter.EventuallyEq.mfderiv_eq (I := I) (I' := 𝓘(ℝ, ℝ)) (x := x)
          (f₁ := fun z : M => morseSublevelIsotopyFamily hk c ε r δ R₀ R₁ data s z)
          (f := fun z : M => f z - c + (1 - 2 * s) * ε) heqF
        rw [heq] at hcrit
        exact hcrit
      have hcritf : IsCriticalPointAt I f x := by
        exact (constant_shift_criticalPoint (m := m) (H := H) (M := M) (I := I)
          (f := f) (x := x) (a := -c + (1 - 2 * s) * ε) hf (by
            simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using hcrit'))
      exact hnc hcritf

theorem morseSublevelIsotopyFamily_sublevel_zero {m k : ℕ} (hk : k ≤ m + 1)
    (c ε r δ R₀ R₁ : ℝ) {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M]
    [ChartedSpace H M] {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f) :
    {x : M | morseSublevelIsotopyFamily hk c ε r δ R₀ R₁ data 0 x ≤ 0} =
      {x : M | morseRoundedFunction hk c ε r δ R₀ R₁ data x ≤ c} := by
  ext x
  constructor <;> intro h <;> dsimp [morseSublevelIsotopyFamily] at h ⊢ <;> linarith

theorem morseSublevelIsotopyFamily_sublevel_one {m k : ℕ} (hk : k ≤ m + 1)
    (c ε r δ R₀ R₁ : ℝ) {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M]
    [ChartedSpace H M] {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f) :
    {x : M | morseSublevelIsotopyFamily hk c ε r δ R₀ R₁ data 1 x ≤ 0} =
      {x : M | f x ≤ c + ε} := by
  ext x
  constructor <;> intro h <;> dsimp [morseSublevelIsotopyFamily] at h ⊢ <;> linarith

end ManifoldCellAttachment

end
end DifferentialGeometry.Topology.Morse
