/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Topology.Morse.Attachment.ManifoldHandle.Embedding
import ReasLib.Geometry.DifferentialGeometry.Topology.Morse.Attachment.ModelHandle
import ReasLib.Geometry.DifferentialGeometry.Topology.Handle.Gluing

/-! # Rounding the union in a Morse chart

Round the lower sublevel and the handle compatibly on their attaching region. Rounding the
sharp union gives a second description of the same space and fixes the deep sublevel. -/

namespace DifferentialGeometry.Topology.Morse

open DifferentialGeometry.Topology.Handle
open scoped _root_.Topology _root_.Manifold ContDiff

noncomputable section

namespace ManifoldCellAttachment

open CellAttachment

def morseChartBallImage {m k : ℕ} (hk : k ≤ m + 1) (c : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f) : Set M :=
  data.χ '' {y : MorseModel (m + 1) | morseNorm (m + 1) y < data.R}

def morseChartCoreBallImage {m k : ℕ} (hk : k ≤ m + 1) (c : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f) : Set M :=
  {x : M | x ∈ data.χ.target ∧ ‖negPart hk (data.χ.symm x)‖ < data.R / 2}

noncomputable def morseSharpUnionRound {m k : ℕ} (hk : k ≤ m + 1) (c ε r δ : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (x : M) : M := by
  classical
  exact if hx : x ∈ morseChartBallImage hk c data then
    data.χ (modelSharpUnionRound hk ε r δ (data.χ.symm x))
  else x

noncomputable def morseSharpUnionUnround {m k : ℕ} (hk : k ≤ m + 1) (c ε r δ : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (x : M) : M := by
  classical
  exact if hx : x ∈ morseChartCoreBallImage hk c data ∩ morseChartBallImage hk c data then
    data.χ (modelSharpUnionUnround hk ε r δ (data.χ.symm x))
  else x

noncomputable def morseRoundedAttachment {m k : ℕ} (hk : k ≤ m + 1) (c ε r δ : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f) : Set M :=
  data.χ '' (modelAttachedRegion hk ε r δ ∩ {y : MorseModel (m + 1) | ‖negPart hk y‖ < data.R / 2}) ∪
    (sublevel f (c - ε) ∩
      (morseChartCoreBallImage hk c data ∩ morseChartBallImage hk c data)ᶜ)

theorem handleRoundEmbedding_mem_rounded {m k : ℕ} (hk : k ≤ m + 1) (c ε r δ θ : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hε : 0 < ε) (hδ : 0 < δ) (hθ : 0 < θ) (hδr : δ < r ^ 2)
    (hεr' : Real.sqrt (2 * ε + 2 * r ^ 2) < data.R / 2)
    (p : StandardHandle k (m + 1 - k)) :
    handleRoundEmbedding hk c ε r δ θ data p ∈ morseRoundedAttachment hk c ε r δ data := by
  dsimp [morseRoundedAttachment]
  left
  refine ⟨modelHandleRoundMap hk ε r δ θ p, ?_, rfl⟩
  constructor
  · exact modelHandleRoundMap_mem_attached hk ε r δ θ hε hδ hθ hδr p
  · have hneg : ‖negPart hk (modelHandleRoundMap hk ε r δ θ p)‖ ^ 2 ≤ 2 * ε + r ^ 2 := by
      rw [modelHandleRoundMap_negPart_norm_sq hk ε r δ θ (le_of_lt hε) p]
      have ha1 : ‖(p.1 : EuclideanSpace ℝ (Fin k))‖ ^ 2 ≤ 1 := by
        have hnon : 0 ≤ ‖(p.1 : EuclideanSpace ℝ (Fin k))‖ := norm_nonneg _
        simpa using sq_le_sq' (by linarith [hnon]) p.1.2
      have hb1 : ‖(p.2 : EuclideanSpace ℝ (Fin (m + 1 - k)))‖ ^ 2 ≤ 1 := by
        have hnon : 0 ≤ ‖(p.2 : EuclideanSpace ℝ (Fin (m + 1 - k)))‖ := norm_nonneg _
        simpa using sq_le_sq' (by linarith [hnon]) p.2.2
      have hb : r ^ 2 * ‖(p.2 : EuclideanSpace ℝ (Fin (m + 1 - k)))‖ ^ 2 ≤ r ^ 2 := by
        simpa using (mul_le_mul_of_nonneg_left hb1 (sq_nonneg r) :
          r ^ 2 * ‖(p.2 : EuclideanSpace ℝ (Fin (m + 1 - k)))‖ ^ 2 ≤ r ^ 2 * 1)
      have hB : 2 * ε + r ^ 2 * ‖(p.2 : EuclideanSpace ℝ (Fin (m + 1 - k)))‖ ^ 2 ≤ 2 * ε + r ^ 2 := by
        nlinarith only [hb]
      have hB0 : 0 ≤ 2 * ε + r ^ 2 * ‖(p.2 : EuclideanSpace ℝ (Fin (m + 1 - k)))‖ ^ 2 := by
        nlinarith only [hε, sq_nonneg (‖(p.2 : EuclideanSpace ℝ (Fin (m + 1 - k)))‖ : ℝ)]
      calc
        (2 * ε + r ^ 2 * ‖(p.2 : EuclideanSpace ℝ (Fin (m + 1 - k)))‖ ^ 2) *
            ‖(p.1 : EuclideanSpace ℝ (Fin k))‖ ^ 2
            ≤ (2 * ε + r ^ 2 * ‖(p.2 : EuclideanSpace ℝ (Fin (m + 1 - k)))‖ ^ 2) * 1 :=
              mul_le_mul_of_nonneg_left ha1 hB0
        _ = 2 * ε + r ^ 2 * ‖(p.2 : EuclideanSpace ℝ (Fin (m + 1 - k)))‖ ^ 2 := by ring
        _ ≤ 2 * ε + r ^ 2 := hB
    have hlt : 2 * ε + r ^ 2 < (data.R / 2) ^ 2 := by
      have hsq : (Real.sqrt (2 * ε + 2 * r ^ 2)) ^ 2 < (data.R / 2) ^ 2 := by
        have hs : 0 ≤ Real.sqrt (2 * ε + 2 * r ^ 2) := Real.sqrt_nonneg _
        have hRpos : 0 < data.R / 2 := by nlinarith only [data.radius_pos]
        exact sq_lt_sq' (by linarith [hs, hRpos]) hεr'
      have hsq' : (Real.sqrt (2 * ε + 2 * r ^ 2)) ^ 2 = 2 * ε + 2 * r ^ 2 :=
        Real.sq_sqrt (by nlinarith only [hε, sq_nonneg r])
      rw [hsq'] at hsq
      nlinarith only [hsq]
    have hlt' : ‖negPart hk (modelHandleRoundMap hk ε r δ θ p)‖ < data.R / 2 := by
      have hR : 0 ≤ data.R / 2 := by nlinarith only [data.radius_pos]
      exact (abs_lt_of_sq_lt_sq' (lt_of_le_of_lt hneg hlt) hR).2
    exact hlt'

theorem handleRoundEmbedding_mem_ballImage {m k : ℕ} (hk : k ≤ m + 1) (c ε r δ θ : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hε : 0 < ε) (hδ : 0 < δ) (hθ : 0 < θ) (hδr : δ < r ^ 2) (hθr : θ < r ^ 2) (hr : 0 < r)
    (hεr' : Real.sqrt (2 * ε + 2 * r ^ 2) < data.R / 2)
    (p : StandardHandle k (m + 1 - k)) :
    handleRoundEmbedding hk c ε r δ θ data p ∈ morseChartBallImage hk c data := by
  dsimp [handleRoundEmbedding, morseChartBallImage]
  refine ⟨modelHandleRoundMap hk ε r δ θ p, ?_, rfl⟩
  exact lt_of_le_of_lt (modelHandleRoundMap_norm_le hk ε r δ θ hε hδ hθ hδr hθr hr p)
    (lt_of_lt_of_le hεr' (by nlinarith only [data.radius_pos] : data.R / 2 ≤ data.R))

theorem handleRoundEmbedding_mem_coreBallImage {m k : ℕ} (hk : k ≤ m + 1) (c ε r δ θ : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hε : 0 < ε) (hδ : 0 < δ) (hθ : 0 < θ) (hδr : δ < r ^ 2) (hθr : θ < r ^ 2) (hr : 0 < r)
    (hεr : Real.sqrt (2 * ε + 2 * r ^ 2) ≤ data.R)
    (hεr' : Real.sqrt (2 * ε + 2 * r ^ 2) < data.R / 2)
    (p : StandardHandle k (m + 1 - k)) :
    handleRoundEmbedding hk c ε r δ θ data p ∈ morseChartCoreBallImage hk c data := by
  dsimp [handleRoundEmbedding, morseChartCoreBallImage]
  have hsrc : modelHandleRoundMap hk ε r δ θ p ∈ data.χ.source :=
    data.closedBall_subset_source (modelHandleRoundMap hk ε r δ θ p)
      (le_trans (modelHandleRoundMap_norm_le hk ε r δ θ hε hδ hθ hδr hθr hr p) hεr)
  constructor
  · exact data.χ.map_source hsrc
  · change ‖negPart hk (data.χ.symm (data.χ (modelHandleRoundMap hk ε r δ θ p)))‖ < data.R / 2
    rw [data.χ.left_inv hsrc]
    have hneg : ‖negPart hk (modelHandleRoundMap hk ε r δ θ p)‖ ^ 2 ≤ 2 * ε + r ^ 2 := by
      rw [modelHandleRoundMap_negPart_norm_sq hk ε r δ θ (le_of_lt hε) p]
      have ha1 : ‖(p.1 : EuclideanSpace ℝ (Fin k))‖ ^ 2 ≤ 1 := by
        have hnon : 0 ≤ ‖(p.1 : EuclideanSpace ℝ (Fin k))‖ := norm_nonneg _
        simpa using sq_le_sq' (by linarith [hnon]) p.1.2
      have hb1 : ‖(p.2 : EuclideanSpace ℝ (Fin (m + 1 - k)))‖ ^ 2 ≤ 1 := by
        have hnon : 0 ≤ ‖(p.2 : EuclideanSpace ℝ (Fin (m + 1 - k)))‖ := norm_nonneg _
        simpa using sq_le_sq' (by linarith [hnon]) p.2.2
      have hb : r ^ 2 * ‖(p.2 : EuclideanSpace ℝ (Fin (m + 1 - k)))‖ ^ 2 ≤ r ^ 2 := by
        simpa using (mul_le_mul_of_nonneg_left hb1 (sq_nonneg r) :
          r ^ 2 * ‖(p.2 : EuclideanSpace ℝ (Fin (m + 1 - k)))‖ ^ 2 ≤ r ^ 2 * 1)
      have hB : 2 * ε + r ^ 2 * ‖(p.2 : EuclideanSpace ℝ (Fin (m + 1 - k)))‖ ^ 2 ≤ 2 * ε + r ^ 2 := by
        nlinarith only [hb]
      have hB0 : 0 ≤ 2 * ε + r ^ 2 * ‖(p.2 : EuclideanSpace ℝ (Fin (m + 1 - k)))‖ ^ 2 := by
        nlinarith only [hε, sq_nonneg (‖(p.2 : EuclideanSpace ℝ (Fin (m + 1 - k)))‖ : ℝ)]
      calc
        (2 * ε + r ^ 2 * ‖(p.2 : EuclideanSpace ℝ (Fin (m + 1 - k)))‖ ^ 2) *
            ‖(p.1 : EuclideanSpace ℝ (Fin k))‖ ^ 2
            ≤ (2 * ε + r ^ 2 * ‖(p.2 : EuclideanSpace ℝ (Fin (m + 1 - k)))‖ ^ 2) * 1 :=
              mul_le_mul_of_nonneg_left ha1 hB0
        _ = 2 * ε + r ^ 2 * ‖(p.2 : EuclideanSpace ℝ (Fin (m + 1 - k)))‖ ^ 2 := by ring
        _ ≤ 2 * ε + r ^ 2 := hB
    have hlt : 2 * ε + r ^ 2 < (data.R / 2) ^ 2 := by
      have hsq : (Real.sqrt (2 * ε + 2 * r ^ 2)) ^ 2 < (data.R / 2) ^ 2 := by
        have hs : 0 ≤ Real.sqrt (2 * ε + 2 * r ^ 2) := Real.sqrt_nonneg _
        have hRpos : 0 < data.R / 2 := by nlinarith only [data.radius_pos]
        exact sq_lt_sq' (by linarith [hs, hRpos]) hεr'
      have hsq' : (Real.sqrt (2 * ε + 2 * r ^ 2)) ^ 2 = 2 * ε + 2 * r ^ 2 :=
        Real.sq_sqrt (by nlinarith only [hε, sq_nonneg r])
      rw [hsq'] at hsq
      nlinarith only [hsq]
    have hlt' : ‖negPart hk (modelHandleRoundMap hk ε r δ θ p)‖ < data.R / 2 := by
      have hR : 0 ≤ data.R / 2 := by nlinarith only [data.radius_pos]
      exact (abs_lt_of_sq_lt_sq' (lt_of_le_of_lt hneg hlt) hR).2
    exact hlt'

theorem isOpen_morseChartBallImage {m k : ℕ} (hk : k ≤ m + 1) (c : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f) :
    IsOpen (morseChartBallImage hk c data) := by
  dsimp [morseChartBallImage]
  have hUopen : IsOpen {y : MorseModel (m + 1) | morseNorm (m + 1) y < data.R} := by
    have hnormCont : Continuous (fun y : MorseModel (m + 1) => morseNorm (m + 1) y) := by
      dsimp [morseNorm]
      fun_prop
    exact isOpen_lt hnormCont continuous_const
  exact data.χ.isOpen_image_of_subset_source hUopen (by
    intro y hy
    exact data.closedBall_subset_source y (le_of_lt hy))

theorem isOpen_morseChartCoreBallImage {m k : ℕ} (hk : k ≤ m + 1) (c : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f) :
    IsOpen (morseChartCoreBallImage hk c data) := by
  let U : Set (MorseModel (m + 1)) :=
    data.χ.source ∩ {y : MorseModel (m + 1) | ‖negPart hk y‖ < data.R / 2}
  have hUopen : IsOpen U :=
    data.χ.open_source.inter (isOpen_lt (continuous_norm.comp (continuous_negPart hk)) continuous_const)
  have hUsub : U ⊆ data.χ.source := Set.inter_subset_left
  have himg : data.χ '' U = morseChartCoreBallImage hk c data := by
    ext x
    constructor
    · rintro ⟨y, hy, hxy⟩
      dsimp [morseChartCoreBallImage]
      constructor
      · rw [← hxy]
        exact data.χ.map_source hy.1
      · rw [← hxy]
        rw [data.χ.left_inv hy.1]
        exact hy.2
    · intro hx
      rcases hx with ⟨hxtgt, hxneg⟩
      refine ⟨data.χ.symm x, ?_, ?_⟩
      · constructor
        · exact data.χ.map_target hxtgt
        · exact hxneg
      · exact data.χ.right_inv hxtgt
  rw [← himg]
  exact data.χ.isOpen_image_of_subset_source hUopen hUsub

theorem isClosed_morseChartClosedBallImage {m k : ℕ} (hk : k ≤ m + 1) (c : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f) :
    IsClosed (data.χ '' {y : MorseModel (m + 1) | morseNorm (m + 1) y ≤ data.R}) := by
  have hK : IsCompact {y : MorseModel (m + 1) | morseNorm (m + 1) y ≤ data.R} :=
    isCompact_morseCollarClosedBall m data.R
  have hsrc : {y : MorseModel (m + 1) | morseNorm (m + 1) y ≤ data.R} ⊆ data.χ.source := by
    intro y hy
    exact data.closedBall_subset_source y hy
  exact (hK.image_of_continuousOn (data.χ.continuousOn.mono hsrc)).isClosed

theorem negPart_ge_of_mem_closedBall_not_core_ball_lower {m k : ℕ} (hk : k ≤ m + 1)
    (c ε r δ R₀ : ℝ) {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hε : 0 < ε) (hR0 : 0 ≤ R₀) (hR0lt : R₀ < data.R)
    (hbig : 2 * (r ^ 2 + 2 * ε + δ) ≤ R₀ ^ 2)
    (hRbig : r ^ 2 + 2 * ε + δ ≤ (data.R / 2) ^ 2)
    {x : M} (hmem : x ∈ data.χ '' {y : MorseModel (m + 1) | morseNorm (m + 1) y ≤ data.R})
    (hflow : f x ≤ c - ε)
    (hcomp : x ∈ (morseChartCoreBallImage hk c data ∩ morseChartBallImage hk c data)ᶜ) :
    r ^ 2 + 2 * ε + δ ≤ ‖negPart hk (data.χ.symm x)‖ ^ 2 := by
  rcases hmem with ⟨y, hy, hxy⟩
  have hsrc : y ∈ data.χ.source := data.closedBall_subset_source y hy
  have hsymm : data.χ.symm x = y := by
    rw [← hxy]
    exact data.χ.left_inv hsrc
  have hlow : morseNormalForm hk c y ≤ c - ε := by
    rw [← hxy] at hflow
    rw [data.normalForm_on y hy] at hflow
    exact hflow
  by_cases hball : x ∈ morseChartBallImage hk c data
  · have hnotcore : x ∉ morseChartCoreBallImage hk c data := by
      intro hc
      exact hcomp ⟨hc, hball⟩
    rcases hball with ⟨z, hz, hxz⟩
    have hzsrc : z ∈ data.χ.source := data.closedBall_subset_source z (le_of_lt hz)
    have hzeq : z = y := data.χ.injOn hzsrc hsrc (hxz.trans hxy.symm)
    have hsymm_x : data.χ.symm x = y := hsymm
    have hnotlt : ¬ ‖negPart hk (data.χ.symm x)‖ < data.R / 2 := by
      intro hlt
      exact hnotcore ⟨by rw [← hxy]; exact data.χ.map_source hsrc, hlt⟩
    have hnegge : data.R / 2 ≤ ‖negPart hk y‖ := by
      rw [hsymm_x] at hnotlt
      exact le_of_not_gt hnotlt
    have hsq : (data.R / 2) ^ 2 ≤ ‖negPart hk y‖ ^ 2 := by
      have hnon : 0 ≤ ‖negPart hk y‖ := norm_nonneg _
      have hR2 : 0 ≤ data.R / 2 := by nlinarith only [data.radius_pos]
      exact sq_le_sq.mpr (by
        rw [abs_of_nonneg hR2, abs_of_nonneg hnon]
        exact hnegge)
    rw [hsymm]
    exact hRbig.trans hsq
  · have hnotball := hball
    rw [hsymm]
    have hnormR : morseNorm (m + 1) y = data.R := by
      by_contra hne
      have hlt : morseNorm (m + 1) y < data.R := lt_of_le_of_ne hy hne
      exact hnotball ⟨y, hlt, hxy⟩
    by_contra hnot
    have hlt : ‖negPart hk y‖ ^ 2 < r ^ 2 + 2 * ε + δ := lt_of_not_ge hnot
    have hnormle : morseNorm (m + 1) y ^ 2 < R₀ ^ 2 := by
      have h1 := CellAttachment.modelLowerSublevel_norm_sq_lt_of_negPart_lt hk c ε r δ hlow hlt
      have h2 : 2 * (r ^ 2 + 2 * ε + δ) - 2 * ε < R₀ ^ 2 := by
        nlinarith only [hbig, hε]
      nlinarith only [h1, h2]
    have hle : morseNorm (m + 1) y ≤ R₀ := by
      have habs := sq_lt_sq.mp hnormle
      have hnon : 0 ≤ morseNorm (m + 1) y := by
        dsimp [morseNorm]
        exact norm_nonneg _
      rw [abs_of_nonneg hnon, abs_of_nonneg hR0] at habs
      exact le_of_lt habs
    have hcontra : morseNorm (m + 1) y < data.R := lt_of_le_of_lt hle hR0lt
    rw [hnormR] at hcontra
    linarith

theorem handleRoundAttachingEmbedding_mem_rounded {m k : ℕ} (hk : k ≤ m + 1) (c ε r δ θ : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hε : 0 < ε) (hδ : 0 < δ) (hθ : 0 < θ) (hδr : δ < r ^ 2)
    (hεr' : Real.sqrt (2 * ε + 2 * r ^ 2) < data.R / 2)
    (p : AttachingRegion k (m + 1 - k)) :
    handleRoundAttachingEmbedding hk c ε r δ θ data p ∈ morseRoundedAttachment hk c ε r δ data := by
  dsimp [morseRoundedAttachment]
  left
  refine ⟨modelLowerRoundMap hk ε r δ θ (cocoreModelPoint hk ε r p), ?_, rfl⟩
  constructor
  · exact modelLowerRoundMap_mem_attached hk c ε r δ θ hδ hθ hδr (cocoreModelPoint hk ε r p)
      (le_of_eq (morseNormalForm_cocoreModelPoint hk c ε r (le_of_lt hε) p))
  · have hneg : ‖negPart hk (cocoreModelPoint hk ε r p)‖ ^ 2 ≤ 2 * ε + r ^ 2 := by
      dsimp [cocoreModelPoint]
      rw [negPart_recombine]
      rw [negPart_cellMap_norm_sq hk
        (Real.sqrt (2 * ε + r ^ 2 * ‖(p.2 : EuclideanSpace ℝ (Fin (m + 1 - k)))‖ ^ 2))
        (p.1 : EuclideanSpace ℝ (Fin k))]
      rw [Real.sq_sqrt (by nlinarith only [hε, sq_nonneg (‖(p.2 : EuclideanSpace ℝ (Fin (m + 1 - k)))‖ : ℝ)])]
      rw [p.1.2]
      have hb1 : ‖(p.2 : EuclideanSpace ℝ (Fin (m + 1 - k)))‖ ^ 2 ≤ 1 := by
        have hnon : 0 ≤ ‖(p.2 : EuclideanSpace ℝ (Fin (m + 1 - k)))‖ := norm_nonneg _
        simpa using sq_le_sq' (by linarith [hnon]) p.2.2
      nlinarith only [hb1, sq_nonneg r]
    have hlt : 2 * ε + r ^ 2 < (data.R / 2) ^ 2 := by
      have hsq : (Real.sqrt (2 * ε + 2 * r ^ 2)) ^ 2 < (data.R / 2) ^ 2 := by
        have hs : 0 ≤ Real.sqrt (2 * ε + 2 * r ^ 2) := Real.sqrt_nonneg _
        have hRpos : 0 < data.R / 2 := by nlinarith only [data.radius_pos]
        exact sq_lt_sq' (by linarith [hs, hRpos]) hεr'
      have hsq' : (Real.sqrt (2 * ε + 2 * r ^ 2)) ^ 2 = 2 * ε + 2 * r ^ 2 :=
        Real.sq_sqrt (by nlinarith only [hε, sq_nonneg r])
      rw [hsq'] at hsq
      nlinarith only [hsq]
    have hlt' : ‖negPart hk (cocoreModelPoint hk ε r p)‖ < data.R / 2 := by
      have hR : 0 ≤ data.R / 2 := by nlinarith only [data.radius_pos]
      exact (abs_lt_of_sq_lt_sq' (lt_of_le_of_lt hneg hlt) hR).2
    simpa [modelLowerRoundMap_negPart] using hlt'

noncomputable def handleRoundAttachingEmbeddingSubtype {m k : ℕ} (hk : k ≤ m + 1) (c ε r δ θ : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hε : 0 < ε) (hδ : 0 < δ) (hθ : 0 < θ) (hδr : δ < r ^ 2)
    (hεr' : Real.sqrt (2 * ε + 2 * r ^ 2) < data.R / 2) :
    AttachingRegion k (m + 1 - k) →
      {x : M // x ∈ morseRoundedAttachment hk c ε r δ data} :=
  fun p => ⟨handleRoundAttachingEmbedding hk c ε r δ θ data p,
    handleRoundAttachingEmbedding_mem_rounded hk c ε r δ θ data hε hδ hθ hδr hεr' p⟩

/-! ## The rounded lower piece -/

noncomputable def morseCapRoundedLowerSublevel {m k : ℕ} (hk : k ≤ m + 1) (c ε r δ θ : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f) : Set M :=
  data.χ '' {y : MorseModel (m + 1) |
      modelCapRoundedLowerFunctionInner hk c ε r δ θ y ≤ c ∧
        morseNorm (m + 1) y ≤ data.R} ∪
    (sublevel f (c - ε) ∩
      (morseChartCoreBallImage hk c data ∩ morseChartBallImage hk c data)ᶜ)

theorem morseCapRoundedLowerSublevel_subset_roundedAttachment {m k : ℕ} (hk : k ≤ m + 1)
    (c ε r δ θ : ℝ) {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M]
    [ChartedSpace H M] {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hε : 0 < ε) (hδ : 0 < δ) (hθ : 0 < θ) (hδr : δ < r ^ 2) (hθr : θ < r ^ 2)
    (hr : 0 < r) (hRbig : r ^ 2 + 2 * ε + δ ≤ (data.R / 2) ^ 2) :
    morseCapRoundedLowerSublevel hk c ε r δ θ data ⊆ morseRoundedAttachment hk c ε r δ data := by
  intro x hx
  rcases hx with hx | hx
  · rcases hx with ⟨y, hy, hxy⟩
    rw [← hxy]
    dsimp [morseRoundedAttachment]
    by_cases hneg : ‖negPart hk y‖ < data.R / 2
    · left
      refine ⟨y, ?_, rfl⟩
      constructor
      · have hy_image := (modelCapRoundedLowerFunctionInner_le_c_iff hk c ε r δ θ hθ hδ hδr hθr y).mp
          hy.1
        exact (modelAttachedRegion_eq_lowerRound_union_handleRound hk c ε r δ θ hε hδ hθ hδr hθr hr).symm ▸
          (Or.inl hy_image)
      · exact hneg
    · right
      constructor
      · have hy_image := (modelCapRoundedLowerFunctionInner_le_c_iff hk c ε r δ θ hθ hδ hδr hθr y).mp
          hy.1
        rcases hy_image with ⟨z, hz, hzy⟩
        have hneg_y : data.R / 2 ≤ ‖negPart hk y‖ := le_of_not_gt hneg
        have hneg_part : negPart hk y = negPart hk z := by
          rw [← hzy]
          exact modelLowerRoundMap_negPart hk ε r δ θ z
        have hneg_z : data.R / 2 ≤ ‖negPart hk z‖ := by
          rw [← hneg_part]
          exact hneg_y
        have ht : r ^ 2 + 2 * ε + δ ≤ ‖negPart hk z‖ ^ 2 := by
          have hsq : (data.R / 2) ^ 2 ≤ ‖negPart hk z‖ ^ 2 := by
            have hnon : 0 ≤ ‖negPart hk z‖ := norm_nonneg _
            have hRpos : 0 ≤ data.R / 2 := by nlinarith only [data.radius_pos]
            exact sq_le_sq.mpr (by
              rw [abs_of_nonneg hRpos, abs_of_nonneg hnon]
              exact hneg_z)
          exact le_trans hRbig hsq
        have hself : modelLowerRoundMap hk ε r δ θ z = z :=
          modelLowerRoundMap_eq_self_of_ge hk ε r δ θ hθ hδ z ht
        have hy_z : y = z := by
          rw [← hzy]
          exact hself
        rw [hy_z]
        have hnorm_z : morseNorm (m + 1) z ≤ data.R := by
          rw [← hy_z]
          exact hy.2
        change f (data.χ z) ≤ c - ε
        rw [data.normalForm_on z hnorm_z]
        exact (by simpa [sublevel] using hz)
      · intro hcb
        rcases hcb with ⟨hcore, _⟩
        dsimp [morseChartCoreBallImage] at hcore
        have hsrc : y ∈ data.χ.source := data.closedBall_subset_source y hy.2
        rw [data.χ.left_inv hsrc] at hcore
        exact hneg hcore.2
  · right
    exact hx

theorem morseRoundedAttachment_subset_capRoundedLowerUnion {m k : ℕ} (hk : k ≤ m + 1)
    (c ε r δ θ : ℝ) {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M]
    [ChartedSpace H M] {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hε : 0 < ε) (hδ : 0 < δ) (hθ : 0 < θ) (hδr : δ < r ^ 2) (hθr : θ < r ^ 2)
    (hr : 0 < r) (hεr' : Real.sqrt (2 * ε + 2 * r ^ 2) < data.R / 2) :
    morseRoundedAttachment hk c ε r δ data ⊆
      morseCapRoundedLowerSublevel hk c ε r δ θ data ∪
        Set.range (handleRoundEmbedding hk c ε r δ θ data) := by
  intro x hx
  rcases hx with hx | hx
  · rcases hx with ⟨y, hy, hxy⟩
    rw [← hxy]
    have hy_mem : y ∈ modelAttachedRegion hk ε r δ := hy.1
    have hunion : y ∈ modelLowerRoundMap hk ε r δ θ '' (sublevel (morseNormalForm hk c) (c - ε)) ∪
        Set.range (modelHandleRoundMap hk ε r δ θ) := by
      rw [modelAttachedRegion_eq_lowerRound_union_handleRound hk c ε r δ θ hε hδ hθ hδr hθr hr] at hy_mem
      exact hy_mem
    rcases hunion with hyimg | hyhandle
    · left
      left
      refine ⟨y, ?_, rfl⟩
      constructor
      · exact (modelCapRoundedLowerFunctionInner_le_c_iff hk c ε r δ θ hθ hδ hδr hθr y).mpr hyimg
      · have hnorm := morseNorm_lt_of_mem_attached_negPart_lt hk ε r δ data.R (le_of_lt hε) hδ
          hεr' data.radius_pos hy_mem hy.2
        exact le_of_lt hnorm
    · right
      rcases hyhandle with ⟨d, hd⟩
      refine ⟨d, ?_⟩
      dsimp [handleRoundEmbedding]
      rw [← hd]
  · left
    right
    exact hx

theorem morseCapRoundedLowerUnion_eq_roundedAttachment {m k : ℕ} (hk : k ≤ m + 1)
    (c ε r δ θ : ℝ) {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M]
    [ChartedSpace H M] {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hε : 0 < ε) (hδ : 0 < δ) (hθ : 0 < θ) (hδr : δ < r ^ 2) (hθr : θ < r ^ 2)
    (hr : 0 < r) (hεr' : Real.sqrt (2 * ε + 2 * r ^ 2) < data.R / 2)
    (hRbig : r ^ 2 + 2 * ε + δ ≤ (data.R / 2) ^ 2) :
    morseCapRoundedLowerSublevel hk c ε r δ θ data ∪
        Set.range (handleRoundEmbedding hk c ε r δ θ data) =
      morseRoundedAttachment hk c ε r δ data := by
  ext x
  constructor
  · intro hx
    rcases hx with hx | hx
    · exact morseCapRoundedLowerSublevel_subset_roundedAttachment hk c ε r δ θ data hε hδ hθ hδr hθr
        hr hRbig hx
    · rcases hx with ⟨d, hd⟩
      rw [← hd]
      exact handleRoundEmbedding_mem_rounded hk c ε r δ θ data hε hδ hθ hδr hεr' d
  · intro hx
    exact morseRoundedAttachment_subset_capRoundedLowerUnion hk c ε r δ θ data hε hδ hθ hδr hθr hr
      hεr' hx

noncomputable def morseCapRoundedLowerRound {m k : ℕ} (hk : k ≤ m + 1) (c ε r δ θ : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f) (x : M) : M := by
  classical
  exact if hx : x ∈ morseChartBallImage hk c data then
    data.χ (modelLowerRoundMap hk ε r δ θ (data.χ.symm x))
  else x

noncomputable def morseCapRoundedLowerUnround {m k : ℕ} (hk : k ≤ m + 1) (c ε r δ θ : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f) (x : M) : M := by
  classical
  exact if hx : x ∈ morseChartBallImage hk c data then
    data.χ (modelLowerRoundMapUnround hk ε r δ θ (data.χ.symm x))
  else x

theorem handleRoundAttachingEmbedding_mem_capRoundedLowerSublevel {m k : ℕ}
    (hk : k ≤ m + 1) (c ε r δ θ : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hε : 0 < ε) (hδ : 0 < δ) (hθ : 0 < θ) (hδr : δ < r ^ 2) (hθr : θ < r ^ 2)
    (hεr' : Real.sqrt (2 * ε + 2 * r ^ 2) < data.R / 2)
    (p : AttachingRegion k (m + 1 - k)) :
    handleRoundAttachingEmbedding hk c ε r δ θ data p ∈
      morseCapRoundedLowerSublevel hk c ε r δ θ data := by
  dsimp [morseCapRoundedLowerSublevel, handleRoundAttachingEmbedding]
  left
  refine ⟨modelLowerRoundMap hk ε r δ θ (cocoreModelPoint hk ε r p), ?_, rfl⟩
  constructor
  · have himage : modelLowerRoundMap hk ε r δ θ (cocoreModelPoint hk ε r p) ∈
        modelLowerRoundMap hk ε r δ θ '' (sublevel (morseNormalForm hk c) (c - ε)) := by
      refine ⟨cocoreModelPoint hk ε r p, ?_, rfl⟩
      exact le_of_eq (morseNormalForm_cocoreModelPoint hk c ε r (le_of_lt hε) p)
    exact (modelCapRoundedLowerFunctionInner_le_c_iff hk c ε r δ θ hθ hδ hδr hθr
      (modelLowerRoundMap hk ε r δ θ (cocoreModelPoint hk ε r p))).mpr himage
  · exact le_trans (modelLowerRoundMap_cocore_norm_le hk ε r δ θ hε hδ hθ hδr p)
      (le_trans (le_of_lt hεr') (by nlinarith only [data.radius_pos] : data.R / 2 ≤ data.R))

noncomputable def handleRoundAttachingEmbeddingCapSubtype {m k : ℕ}
    (hk : k ≤ m + 1) (c ε r δ θ : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hε : 0 < ε) (hδ : 0 < δ) (hθ : 0 < θ) (hδr : δ < r ^ 2) (hθr : θ < r ^ 2)
    (hεr' : Real.sqrt (2 * ε + 2 * r ^ 2) < data.R / 2) :
    AttachingRegion k (m + 1 - k) →
      {x : M // x ∈ morseCapRoundedLowerSublevel hk c ε r δ θ data} :=
  fun p => ⟨handleRoundAttachingEmbedding hk c ε r δ θ data p,
    handleRoundAttachingEmbedding_mem_capRoundedLowerSublevel hk c ε r δ θ data hε hδ hθ hδr hθr hεr' p⟩

theorem isClosed_morseCapRoundedLowerSublevel {m k : ℕ} (hk : k ≤ m + 1) (c ε r δ θ : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hθ : 0 < θ) (hδ : 0 < δ) (hδr : δ < r ^ 2) (hθr : θ < r ^ 2)
    (hcont : Continuous f) :
    IsClosed (morseCapRoundedLowerSublevel hk c ε r δ θ data) := by
  dsimp [morseCapRoundedLowerSublevel]
  have hinnerCont : Continuous (fun y : MorseModel (m + 1) =>
      modelCapRoundedLowerFunctionInner hk c ε r δ θ y) :=
    (contDiff_modelCapRoundedLowerFunctionInner hk c ε r δ θ hθ hδ hδr hθr).continuous
  have hnormCont : Continuous (fun y : MorseModel (m + 1) => morseNorm (m + 1) y) := by
    dsimp [morseNorm]
    fun_prop
  have hKclosed : IsClosed {y : MorseModel (m + 1) |
      modelCapRoundedLowerFunctionInner hk c ε r δ θ y ≤ c ∧ morseNorm (m + 1) y ≤ data.R} :=
    (isClosed_le hinnerCont continuous_const).inter (isClosed_le hnormCont continuous_const)
  have hKcomp : IsCompact {y : MorseModel (m + 1) |
      modelCapRoundedLowerFunctionInner hk c ε r δ θ y ≤ c ∧ morseNorm (m + 1) y ≤ data.R} :=
    (isCompact_morseCollarClosedBall m data.R).of_isClosed_subset hKclosed (by
      intro y hy
      exact hy.2)
  have hsrc : {y : MorseModel (m + 1) |
      modelCapRoundedLowerFunctionInner hk c ε r δ θ y ≤ c ∧ morseNorm (m + 1) y ≤ data.R} ⊆
      data.χ.source := by
    intro y hy
    exact data.closedBall_subset_source y hy.2
  have hKimg : IsCompact (data.χ '' {y : MorseModel (m + 1) |
      modelCapRoundedLowerFunctionInner hk c ε r δ θ y ≤ c ∧ morseNorm (m + 1) y ≤ data.R}) :=
    hKcomp.image_of_continuousOn (data.χ.continuousOn.mono hsrc)
  have hclosedFirst : IsClosed (data.χ '' {y : MorseModel (m + 1) |
      modelCapRoundedLowerFunctionInner hk c ε r δ θ y ≤ c ∧ morseNorm (m + 1) y ≤ data.R}) :=
    hKimg.isClosed
  have hclosedSecond : IsClosed (sublevel f (c - ε) ∩
      (morseChartCoreBallImage hk c data ∩ morseChartBallImage hk c data)ᶜ) :=
    (isClosed_Iic.preimage hcont).inter
      (isClosed_compl_iff.mpr ((isOpen_morseChartCoreBallImage hk c data).inter
        (isOpen_morseChartBallImage hk c data)))
  exact hclosedFirst.union hclosedSecond

theorem disjoint_handleRoundEmbedding_capRoundedLowerSublevel {m k : ℕ} (hk : k ≤ m + 1)
    (c ε r δ θ : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hε : 0 < ε) (hδ : 0 < δ) (hθ : 0 < θ) (hδr : δ < r ^ 2) (hθr : θ < r ^ 2) (hr : 0 < r)
    (hεr : Real.sqrt (2 * ε + 2 * r ^ 2) ≤ data.R)
    (hεr' : Real.sqrt (2 * ε + 2 * r ^ 2) < data.R / 2) :
    Disjoint (handleRoundEmbedding hk c ε r δ θ data ''
        (Set.univ \ attachingRegion k (m + 1 - k)))
      (morseCapRoundedLowerSublevel hk c ε r δ θ data) := by
  rw [Set.disjoint_left]
  intro x hx hxlower
  rcases hx with ⟨p, hp, hpx⟩
  have hpnot : p ∈ Set.univ \ attachingRegion k (m + 1 - k) := hp
  dsimp [attachingRegion] at hpnot
  have hpne : ‖(p.1 : EuclideanSpace ℝ (Fin k))‖ ≠ 1 := hpnot.2
  rw [← hpx] at hxlower
  rcases hxlower with hA | hB
  · rcases hA with ⟨y, hy, hyx⟩
    have hxsrc : modelHandleRoundMap hk ε r δ θ p ∈ data.χ.source :=
      data.closedBall_subset_source (modelHandleRoundMap hk ε r δ θ p)
        (le_trans (modelHandleRoundMap_norm_le hk ε r δ θ hε hδ hθ hδr hθr hr p) hεr)
    have hysrc : y ∈ data.χ.source := data.closedBall_subset_source y hy.2
    have hyeq : y = modelHandleRoundMap hk ε r δ θ p := data.χ.injOn hysrc hxsrc hyx
    have hinner : modelCapRoundedLowerFunctionInner hk c ε r δ θ
        (modelHandleRoundMap hk ε r δ θ p) ≤ c := by
      simpa [hyeq] using hy.1
    have himage : modelHandleRoundMap hk ε r δ θ p ∈
        modelLowerRoundMap hk ε r δ θ '' (sublevel (morseNormalForm hk c) (c - ε)) :=
      (modelCapRoundedLowerFunctionInner_le_c_iff hk c ε r δ θ hθ hδ hδr hθr
        (modelHandleRoundMap hk ε r δ θ p)).mp hinner
    have hattach := (modelHandleRoundMap_mem_lowerRound_iff hk c ε r δ θ hε hδ hθ hδr hθr hr p).mp himage
    exact hpne hattach
  · exact hB.2 ⟨handleRoundEmbedding_mem_coreBallImage hk c ε r δ θ data hε hδ hθ hδr hθr hr hεr hεr' p,
      handleRoundEmbedding_mem_ballImage hk c ε r δ θ data hε hδ hθ hδr hθr hr hεr' p⟩

noncomputable def morseHandleRoundAdjunctionHomeoUnion {m k : ℕ}
    (hk : k ≤ m + 1) (c ε r δ θ : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hε : 0 < ε) (hδ : 0 < δ) (hθ : 0 < θ) (hδr : δ < r ^ 2) (hθr : θ < r ^ 2) (hr : 0 < r)
    (hεr : Real.sqrt (2 * ε + 2 * r ^ 2) ≤ data.R)
    (hεr' : Real.sqrt (2 * ε + 2 * r ^ 2) < data.R / 2)
    (hcont : Continuous f) :
    Handle.AdjunctionSpace k (m + 1 - k)
      (handleRoundAttachingEmbeddingCapSubtype hk c ε r δ θ data hε hδ hθ hδr hθr hεr') ≃ₜ
      {x : M // x ∈ morseCapRoundedLowerSublevel hk c ε r δ θ data ∪
        Set.range (handleRoundEmbedding hk c ε r δ θ data)} :=
  Handle.adjunctionHomeomorphUnionImage
    (φ := handleRoundAttachingEmbeddingCapSubtype hk c ε r δ θ data hε hδ hθ hδr hθr hεr')
    (c := handleRoundEmbedding hk c ε r δ θ data)
    (by
      intro a
      dsimp [handleRoundAttachingEmbeddingCapSubtype]
      exact (handleRoundEmbedding_attaching_eq_lower hk c ε r δ θ data hε hδ hθ hδr hr a).symm)
    (handleRoundEmbedding_injective hk c ε r δ θ data hε hδ hθ hδr hθr hr hεr)
    (handleRoundEmbedding_continuous hk c ε r δ θ data hε hδ hθ hδr hθr hr hεr)
    (disjoint_handleRoundEmbedding_capRoundedLowerSublevel hk c ε r δ θ data hε hδ hθ hδr hθr hr hεr hεr')
    (isClosed_morseCapRoundedLowerSublevel hk c ε r δ θ data hθ hδ hδr hθr hcont)

theorem morseHandleRoundAdjunctionHomeoUnion_lower {m k : ℕ} (hk : k ≤ m + 1) (c ε r δ θ : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hε : 0 < ε) (hδ : 0 < δ) (hθ : 0 < θ) (hδr : δ < r ^ 2) (hθr : θ < r ^ 2) (hr : 0 < r)
    (hεr : Real.sqrt (2 * ε + 2 * r ^ 2) ≤ data.R)
    (hεr' : Real.sqrt (2 * ε + 2 * r ^ 2) < data.R / 2)
    (hcont : Continuous f)
    (x : {x : M // x ∈ morseCapRoundedLowerSublevel hk c ε r δ θ data}) :
    morseHandleRoundAdjunctionHomeoUnion hk c ε r δ θ data hε hδ hθ hδr hθr hr hεr hεr' hcont
      (Handle.lower (handleRoundAttachingEmbeddingCapSubtype hk c ε r δ θ data hε hδ hθ hδr hθr hεr') x) =
      ⟨x, Or.inl x.2⟩ := by
  exact Handle.adjunctionHomeomorphUnionImage_lower
    (φ := handleRoundAttachingEmbeddingCapSubtype hk c ε r δ θ data hε hδ hθ hδr hθr hεr')
    (c := handleRoundEmbedding hk c ε r δ θ data)
    (hφ := by
      intro a
      dsimp [handleRoundAttachingEmbeddingCapSubtype]
      exact (handleRoundEmbedding_attaching_eq_lower hk c ε r δ θ data hε hδ hθ hδr hr a).symm)
    (hc := handleRoundEmbedding_injective hk c ε r δ θ data hε hδ hθ hδr hθr hr hεr)
    (hcont := handleRoundEmbedding_continuous hk c ε r δ θ data hε hδ hθ hδr hθr hr hεr)
    (hmeet := disjoint_handleRoundEmbedding_capRoundedLowerSublevel hk c ε r δ θ data hε hδ hθ hδr hθr hr hεr hεr')
    (hclosed := isClosed_morseCapRoundedLowerSublevel hk c ε r δ θ data hθ hδ hδr hθr hcont)
    x

theorem morseHandleRoundAdjunctionHomeoUnion_cell {m k : ℕ} (hk : k ≤ m + 1) (c ε r δ θ : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hε : 0 < ε) (hδ : 0 < δ) (hθ : 0 < θ) (hδr : δ < r ^ 2) (hθr : θ < r ^ 2) (hr : 0 < r)
    (hεr : Real.sqrt (2 * ε + 2 * r ^ 2) ≤ data.R)
    (hεr' : Real.sqrt (2 * ε + 2 * r ^ 2) < data.R / 2)
    (hcont : Continuous f)
    (p : StandardHandle k (m + 1 - k)) :
    morseHandleRoundAdjunctionHomeoUnion hk c ε r δ θ data hε hδ hθ hδr hθr hr hεr hεr' hcont
      (Handle.cell (handleRoundAttachingEmbeddingCapSubtype hk c ε r δ θ data hε hδ hθ hδr hθr hεr') p) =
      ⟨handleRoundEmbedding hk c ε r δ θ data p, Or.inr ⟨p, rfl⟩⟩ := by
  exact Handle.adjunctionHomeomorphUnionImage_cell
    (φ := handleRoundAttachingEmbeddingCapSubtype hk c ε r δ θ data hε hδ hθ hδr hθr hεr')
    (c := handleRoundEmbedding hk c ε r δ θ data)
    (hφ := by
      intro a
      dsimp [handleRoundAttachingEmbeddingCapSubtype]
      exact (handleRoundEmbedding_attaching_eq_lower hk c ε r δ θ data hε hδ hθ hδr hr a).symm)
    (hc := handleRoundEmbedding_injective hk c ε r δ θ data hε hδ hθ hδr hθr hr hεr)
    (hcont := handleRoundEmbedding_continuous hk c ε r δ θ data hε hδ hθ hδr hθr hr hεr)
    (hmeet := disjoint_handleRoundEmbedding_capRoundedLowerSublevel hk c ε r δ θ data hε hδ hθ hδr hθr hr hεr hεr')
    (hclosed := isClosed_morseCapRoundedLowerSublevel hk c ε r δ θ data hθ hδ hδr hθr hcont)
    p

theorem morseHandleRoundAdjunctionCell_injective {m k : ℕ} (hk : k ≤ m + 1) (c ε r δ θ : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hε : 0 < ε) (hδ : 0 < δ) (hθ : 0 < θ) (hδr : δ < r ^ 2) (hθr : θ < r ^ 2) (hr : 0 < r)
    (hεr : Real.sqrt (2 * ε + 2 * r ^ 2) ≤ data.R)
    (hεr' : Real.sqrt (2 * ε + 2 * r ^ 2) < data.R / 2)
    (hcont : Continuous f) :
    Function.Injective (Handle.cell
      (handleRoundAttachingEmbeddingCapSubtype hk c ε r δ θ data hε hδ hθ hδr hθr hεr')) := by
  intro d d' hdd'
  have hto := congrArg
    (morseHandleRoundAdjunctionHomeoUnion hk c ε r δ θ data hε hδ hθ hδr hθr hr hεr hεr' hcont) hdd'
  rw [morseHandleRoundAdjunctionHomeoUnion_cell hk c ε r δ θ data hε hδ hθ hδr hθr hr hεr hεr'
    hcont d] at hto
  rw [morseHandleRoundAdjunctionHomeoUnion_cell hk c ε r δ θ data hε hδ hθ hδr hθr hr hεr hεr'
    hcont d'] at hto
  exact handleRoundEmbedding_injective hk c ε r δ θ data hε hδ hθ hδr hθr hr hεr
    (congrArg Subtype.val hto)

theorem morseHandleRoundAdjunctionLower_injective {m k : ℕ} (hk : k ≤ m + 1) (c ε r δ θ : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hε : 0 < ε) (hδ : 0 < δ) (hθ : 0 < θ) (hδr : δ < r ^ 2) (hθr : θ < r ^ 2) (hr : 0 < r)
    (hεr : Real.sqrt (2 * ε + 2 * r ^ 2) ≤ data.R)
    (hεr' : Real.sqrt (2 * ε + 2 * r ^ 2) < data.R / 2)
    (hcont : Continuous f) :
    Function.Injective (Handle.lower
      (handleRoundAttachingEmbeddingCapSubtype hk c ε r δ θ data hε hδ hθ hδr hθr hεr')) := by
  intro x x' h
  have hto := congrArg
    (morseHandleRoundAdjunctionHomeoUnion hk c ε r δ θ data hε hδ hθ hδr hθr hr hεr hεr' hcont) h
  rw [morseHandleRoundAdjunctionHomeoUnion_lower hk c ε r δ θ data hε hδ hθ hδr hθr hr hεr hεr'
    hcont x] at hto
  rw [morseHandleRoundAdjunctionHomeoUnion_lower hk c ε r δ θ data hε hδ hθ hδr hθr hr hεr hεr'
    hcont x'] at hto
  exact Subtype.ext (congrArg (fun z : {y : M // y ∈ morseCapRoundedLowerSublevel hk c ε r δ θ data ∪
    Set.range (handleRoundEmbedding hk c ε r δ θ data)} => z.1) hto)

noncomputable def morseHandleRoundAdjunctionCellRangeHomeo {m k : ℕ} (hk : k ≤ m + 1)
    (c ε r δ θ : ℝ) {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M]
    [T2Space M] [ChartedSpace H M] {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hε : 0 < ε) (hδ : 0 < δ) (hθ : 0 < θ) (hδr : δ < r ^ 2) (hθr : θ < r ^ 2) (hr : 0 < r)
    (hεr : Real.sqrt (2 * ε + 2 * r ^ 2) ≤ data.R)
    (hεr' : Real.sqrt (2 * ε + 2 * r ^ 2) < data.R / 2)
    (hcont : Continuous f) :
    StandardHandle k (m + 1 - k) ≃ₜ
      {z : Handle.AdjunctionSpace k (m + 1 - k)
        (handleRoundAttachingEmbeddingCapSubtype hk c ε r δ θ data hε hδ hθ hδr hθr hεr') //
        z ∈ Set.range (Handle.cell
          (handleRoundAttachingEmbeddingCapSubtype hk c ε r δ θ data hε hδ hθ hδr hθr hεr'))} := by
  let A' : Type := Handle.AdjunctionSpace k (m + 1 - k)
    (handleRoundAttachingEmbeddingCapSubtype hk c ε r δ θ data hε hδ hθ hδr hθr hεr')
  let h : A' ≃ₜ
      {x : M // x ∈ morseCapRoundedLowerSublevel hk c ε r δ θ data ∪
        Set.range (handleRoundEmbedding hk c ε r δ θ data)} :=
    morseHandleRoundAdjunctionHomeoUnion hk c ε r δ θ data hε hδ hθ hδr hθr hr hεr hεr' hcont
  have hT2 : T2Space A' := h.symm.t2Space
  let _ := hT2
  let e : StandardHandle k (m + 1 - k) ≃
      {z : A' // z ∈ Set.range (Handle.cell
        (handleRoundAttachingEmbeddingCapSubtype hk c ε r δ θ data hε hδ hθ hδr hθr hεr'))} :=
    Equiv.ofBijective (fun d =>
      ⟨Handle.cell (handleRoundAttachingEmbeddingCapSubtype hk c ε r δ θ data hε hδ hθ hδr hθr hεr') d,
        ⟨d, rfl⟩⟩)
      (by
        constructor
        · intro d d' hdd'
          apply morseHandleRoundAdjunctionCell_injective hk c ε r δ θ data hε hδ hθ hδr hθr hr hεr hεr'
            hcont
          exact congrArg Subtype.val hdd'
        · intro z
          refine ⟨Classical.choose z.2, ?_⟩
          apply Subtype.ext
          exact Classical.choose_spec z.2)
  have hecont : Continuous e := by
    dsimp [e]
    exact Continuous.subtype_mk
      (continuous_cell (handleRoundAttachingEmbeddingCapSubtype hk c ε r δ θ data hε hδ hθ hδr hθr hεr'))
      (by intro d; exact ⟨d, rfl⟩)
  exact Continuous.homeoOfEquivCompactToT2 (f := e) hecont

noncomputable def morseHandleRoundAdjunctionLowerRangeHomeo {m k : ℕ} (hk : k ≤ m + 1)
    (c ε r δ θ : ℝ) {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M]
    [T2Space M] [ChartedSpace H M] {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hε : 0 < ε) (hδ : 0 < δ) (hθ : 0 < θ) (hδr : δ < r ^ 2) (hθr : θ < r ^ 2) (hr : 0 < r)
    (hεr : Real.sqrt (2 * ε + 2 * r ^ 2) ≤ data.R)
    (hεr' : Real.sqrt (2 * ε + 2 * r ^ 2) < data.R / 2)
    (hcont : Continuous f) :
    {x : M // x ∈ morseCapRoundedLowerSublevel hk c ε r δ θ data} ≃ₜ
      {z : Handle.AdjunctionSpace k (m + 1 - k)
        (handleRoundAttachingEmbeddingCapSubtype hk c ε r δ θ data hε hδ hθ hδr hθr hεr') //
        z ∈ Set.range (Handle.lower
          (handleRoundAttachingEmbeddingCapSubtype hk c ε r δ θ data hε hδ hθ hδr hθr hεr'))} := by
  let A' : Type := Handle.AdjunctionSpace k (m + 1 - k)
    (handleRoundAttachingEmbeddingCapSubtype hk c ε r δ θ data hε hδ hθ hδr hθr hεr')
  let h : A' ≃ₜ
      {x : M // x ∈ morseCapRoundedLowerSublevel hk c ε r δ θ data ∪
        Set.range (handleRoundEmbedding hk c ε r δ θ data)} :=
    morseHandleRoundAdjunctionHomeoUnion hk c ε r δ θ data hε hδ hθ hδr hθr hr hεr hεr' hcont
  let toFun : {x : M // x ∈ morseCapRoundedLowerSublevel hk c ε r δ θ data} →
      {z : A' // z ∈ Set.range (Handle.lower
        (handleRoundAttachingEmbeddingCapSubtype hk c ε r δ θ data hε hδ hθ hδr hθr hεr'))} :=
    fun x => ⟨Handle.lower
      (handleRoundAttachingEmbeddingCapSubtype hk c ε r δ θ data hε hδ hθ hδr hθr hεr') x, ⟨x, rfl⟩⟩
  let invFun : {z : A' // z ∈ Set.range (Handle.lower
        (handleRoundAttachingEmbeddingCapSubtype hk c ε r δ θ data hε hδ hθ hδr hθr hεr'))} →
      {x : M // x ∈ morseCapRoundedLowerSublevel hk c ε r δ θ data} :=
    fun z =>
      ⟨(h z.1).1, by
        rcases z.2 with ⟨x₀, hx₀⟩
        rw [← hx₀]
        rw [morseHandleRoundAdjunctionHomeoUnion_lower hk c ε r δ θ data hε hδ hθ hδr hθr hr hεr hεr'
          hcont x₀]
        exact x₀.2⟩
  let e : {x : M // x ∈ morseCapRoundedLowerSublevel hk c ε r δ θ data} ≃
      {z : A' // z ∈ Set.range (Handle.lower
        (handleRoundAttachingEmbeddingCapSubtype hk c ε r δ θ data hε hδ hθ hδr hθr hεr'))} := by
    refine { toFun := toFun, invFun := invFun, left_inv := ?_, right_inv := ?_ }
    · intro x
      apply Subtype.ext
      have hto := morseHandleRoundAdjunctionHomeoUnion_lower hk c ε r δ θ data hε hδ hθ hδr hθr hr hεr
        hεr' hcont x
      dsimp [invFun, toFun]
      rw [hto]
    · intro z
      rcases z.2 with ⟨x₀, hx₀⟩
      apply Subtype.ext
      apply h.injective
      have hto := morseHandleRoundAdjunctionHomeoUnion_lower hk c ε r δ θ data hε hδ hθ hδr hθr hr hεr
        hεr' hcont x₀
      have hz : h z.1 = ⟨x₀.1, Or.inl x₀.2⟩ := by
        rw [← hx₀]
        exact hto
      have hL := morseHandleRoundAdjunctionHomeoUnion_lower hk c ε r δ θ data hε hδ hθ hδr hθr hr hεr
        hεr' hcont (invFun z)
      dsimp [toFun]
      rw [hL, hz]
      apply Subtype.ext
      change (h z.1).1 = x₀.1
      rw [hz]
  refine { toEquiv := e, continuous_toFun := ?_, continuous_invFun := ?_ }
  · exact Continuous.subtype_mk
      (continuous_lower (handleRoundAttachingEmbeddingCapSubtype hk c ε r δ θ data hε hδ hθ hδr hθr hεr'))
      (by intro x; exact ⟨x, rfl⟩)
  · exact Continuous.subtype_mk
      (continuous_subtype_val.comp (h.continuous.comp continuous_subtype_val)) (by
        intro z
        rcases z.2 with ⟨x₀, hx₀⟩
        change (h z.1).1 ∈ morseCapRoundedLowerSublevel hk c ε r δ θ data
        rw [← hx₀]
        rw [morseHandleRoundAdjunctionHomeoUnion_lower hk c ε r δ θ data hε hδ hθ hδr hθr hr hεr hεr'
          hcont x₀]
        exact x₀.2)

theorem morseHandleRoundAdjunctionHomeoUnion_attachingRegion {m k : ℕ} (hk : k ≤ m + 1) (c ε r δ θ : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hε : 0 < ε) (hδ : 0 < δ) (hθ : 0 < θ) (hδr : δ < r ^ 2) (hθr : θ < r ^ 2) (hr : 0 < r)
    (hεr : Real.sqrt (2 * ε + 2 * r ^ 2) ≤ data.R)
    (hεr' : Real.sqrt (2 * ε + 2 * r ^ 2) < data.R / 2)
    (hcont : Continuous f)
    (a : AttachingRegion k (m + 1 - k)) :
    morseHandleRoundAdjunctionHomeoUnion hk c ε r δ θ data hε hδ hθ hδr hθr hr hεr hεr' hcont
        (Handle.cell (handleRoundAttachingEmbeddingCapSubtype hk c ε r δ θ data hε hδ hθ hδr hθr hεr')
          (attachingInclusion k (m + 1 - k) a)) =
      morseHandleRoundAdjunctionHomeoUnion hk c ε r δ θ data hε hδ hθ hδr hθr hr hεr hεr' hcont
        (Handle.lower (handleRoundAttachingEmbeddingCapSubtype hk c ε r δ θ data hε hδ hθ hδr hθr hεr')
          (handleRoundAttachingEmbeddingCapSubtype hk c ε r δ θ data hε hδ hθ hδr hθr hεr' a)) := by
  rw [Handle.adjunction_coherence]

theorem handleRoundEmbedding_mem_capRoundedLowerSublevel_iff {m k : ℕ} (hk : k ≤ m + 1)
    (c ε r δ θ : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hε : 0 < ε) (hδ : 0 < δ) (hθ : 0 < θ) (hδr : δ < r ^ 2) (hθr : θ < r ^ 2) (hr : 0 < r)
    (hεr : Real.sqrt (2 * ε + 2 * r ^ 2) ≤ data.R)
    (hεr' : Real.sqrt (2 * ε + 2 * r ^ 2) < data.R / 2)
    (p : StandardHandle k (m + 1 - k)) :
    handleRoundEmbedding hk c ε r δ θ data p ∈
        morseCapRoundedLowerSublevel hk c ε r δ θ data ↔
      ‖(p.1 : EuclideanSpace ℝ (Fin k))‖ = 1 := by
  constructor
  · intro hmem
    by_contra hne
    have hpnot : p ∈ Set.univ \ attachingRegion k (m + 1 - k) := by
      constructor
      · trivial
      · intro ha
        exact hne ha
    have hdis := disjoint_handleRoundEmbedding_capRoundedLowerSublevel hk c ε r δ θ data hε hδ hθ hδr hθr hr hεr hεr'
    exact (Set.disjoint_left.mp hdis) ⟨p, hpnot, rfl⟩ hmem
  · intro hp
    let a : AttachingRegion k (m + 1 - k) :=
      ⟨⟨(p.1 : EuclideanSpace ℝ (Fin k)), hp⟩, p.2⟩
    have heq : handleRoundEmbedding hk c ε r δ θ data p =
        handleRoundAttachingEmbedding hk c ε r δ θ data a := by
      have hattach := handleRoundEmbedding_attaching_eq_lower hk c ε r δ θ data hε hδ hθ hδr hr a
      have ha : attachingInclusion k (m + 1 - k) a = p := by
        apply Prod.ext
        · apply Subtype.ext
          rfl
        · rfl
      rw [ha] at hattach
      exact hattach
    rw [heq]
    exact handleRoundAttachingEmbedding_mem_capRoundedLowerSublevel hk c ε r δ θ data hε hδ hθ hδr hθr hεr' a

theorem range_handleEmbedding_subset_ballImage {m k : ℕ} (hk : k ≤ m + 1) (c ε r : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hε : 0 < ε)
    (hεr' : Real.sqrt (2 * ε + 2 * r ^ 2) < data.R / 2) :
    Set.range (handleEmbedding hk c ε r data) ⊆ morseChartCoreBallImage hk c data := by
  intro x hx
  rcases hx with ⟨d, hd⟩
  rw [← hd]
  dsimp [morseChartCoreBallImage]
  have hsrc : modelHandleMap hk ε r d ∈ data.χ.source := data.closedBall_subset_source (modelHandleMap hk ε r d)
    (le_trans (modelHandleMap_norm_le hk ε r (le_of_lt hε) d)
      (le_trans (le_of_lt hεr') (by nlinarith only [data.radius_pos] : data.R / 2 ≤ data.R)))
  constructor
  · change data.χ (modelHandleMap hk ε r d) ∈ data.χ.target
    exact data.χ.map_source hsrc
  · change ‖negPart hk (data.χ.symm (data.χ (modelHandleMap hk ε r d)))‖ < data.R / 2
    rw [data.χ.left_inv hsrc]
    have hle : ‖negPart hk (modelHandleMap hk ε r d)‖ ^ 2 ≤ 2 * ε + r ^ 2 :=
      modelHandleMap_negPart_norm_sq_le hk ε r (le_of_lt hε) d
    have hlt : 2 * ε + r ^ 2 < (data.R / 2) ^ 2 := by
      have h1 : 2 * ε + 2 * r ^ 2 < (data.R / 2) ^ 2 := by
        have hsc : (Real.sqrt (2 * ε + 2 * r ^ 2)) ^ 2 < (data.R / 2) ^ 2 := by
          have habs : |Real.sqrt (2 * ε + 2 * r ^ 2)| < |data.R / 2| := by
            rw [abs_of_nonneg (Real.sqrt_nonneg _)]
            rw [abs_of_nonneg (div_nonneg (le_of_lt data.radius_pos) (by norm_num))]
            exact hεr'
          exact sq_lt_sq.mpr habs
        simpa [Real.sq_sqrt (by positivity : 0 ≤ 2 * ε + 2 * r ^ 2)] using hsc
      nlinarith only [h1, sq_nonneg r]
    have hsq : ‖negPart hk (modelHandleMap hk ε r d)‖ ^ 2 < (data.R / 2) ^ 2 :=
      lt_of_le_of_lt hle hlt
    have habs := sq_lt_sq.mp hsq
    rwa [abs_of_nonneg (norm_nonneg (negPart hk (modelHandleMap hk ε r d))),
      abs_of_nonneg (by nlinarith only [data.radius_pos] : 0 ≤ data.R / 2)] at habs

theorem chartSymm_norm_lt_of_mem_ballImage {m k : ℕ} (hk : k ≤ m + 1) (c : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    {x : M} (hx : x ∈ morseChartBallImage hk c data) :
    morseNorm (m + 1) (data.χ.symm x) < data.R := by
  rcases hx with ⟨y, hy, hxy⟩
  have hsrc0 : y ∈ data.χ.source := data.closedBall_subset_source y (le_of_lt hy)
  have hsymm : data.χ.symm x = y := by
    rw [← hxy]
    exact data.χ.left_inv hsrc0
  rwa [hsymm]

theorem chartSymm_mem_source_of_mem_ballImage {m k : ℕ} (hk : k ≤ m + 1) (c : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    {x : M} (hx : x ∈ morseChartBallImage hk c data) :
    data.χ.symm x ∈ data.χ.source := by
  exact data.closedBall_subset_source (data.χ.symm x) (le_of_lt (chartSymm_norm_lt_of_mem_ballImage hk c data hx))

theorem chartSymm_right_inv_of_mem_ballImage {m k : ℕ} (hk : k ≤ m + 1) (c : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    {x : M} (hx : x ∈ morseChartBallImage hk c data) :
    data.χ (data.χ.symm x) = x := by
  exact data.χ.right_inv (by
    rcases hx with ⟨y, hy, hxy⟩
    have hsrc0 : y ∈ data.χ.source := data.closedBall_subset_source y (le_of_lt hy)
    rw [← hxy]
    exact data.χ.map_source hsrc0)

theorem chartSymm_mem_target_of_mem_ballImage {m k : ℕ} (hk : k ≤ m + 1) (c : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    {x : M} (hx : x ∈ morseChartBallImage hk c data) :
    x ∈ data.χ.target := by
  rcases hx with ⟨y, hy, hxy⟩
  have hsrc0 : y ∈ data.χ.source := data.closedBall_subset_source y (le_of_lt hy)
  rw [← hxy]
  exact data.χ.map_source hsrc0

theorem chartSymm_mem_sharpUnion_model {m k : ℕ} (hk : k ≤ m + 1) (c ε r : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hε : 0 < ε)
    (hεr' : Real.sqrt (2 * ε + 2 * r ^ 2) < data.R / 2)
    {x : M} (hx : x ∈ morseChartBallImage hk c data)
    (hxU : x ∈ sublevel f (c - ε) ∪ Set.range (handleEmbedding hk c ε r data)) :
    data.χ.symm x ∈
      (sublevel (morseNormalForm hk c) (c - ε) : Set (MorseModel (m + 1))) ∪ modelHandle hk ε r := by
  rcases hxU with hf | hh
  · left
    have hfx : f x = morseNormalForm hk c (data.χ.symm x) := by
      rcases hx with ⟨y, hy, hxy⟩
      have hsrc0 : y ∈ data.χ.source := data.closedBall_subset_source y (le_of_lt hy)
      have hxy' : data.χ.symm x = y := by
        rw [← hxy]
        exact data.χ.left_inv hsrc0
      calc
        f x = morseNormalForm hk c y := by
          rw [← hxy]
          exact data.normalForm_on y (le_of_lt hy)
        _ = morseNormalForm hk c (data.χ.symm x) := by rw [hxy']
    change morseNormalForm hk c (data.χ.symm x) ≤ c - ε
    rw [← hfx]
    exact (by simpa [sublevel] using hf : f x ≤ c - ε)
  · right
    rcases hh with ⟨d, hd⟩
    have hd' : data.χ.symm x = modelHandleMap hk ε r d := by
      rw [← hd]
      have hsrc' : modelHandleMap hk ε r d ∈ data.χ.source :=
        data.closedBall_subset_source (modelHandleMap hk ε r d)
          (le_trans (modelHandleMap_norm_le hk ε r (le_of_lt hε) d)
            (le_trans (le_of_lt hεr') (by nlinarith only [data.radius_pos] : data.R / 2 ≤ data.R)))
      exact data.χ.left_inv hsrc'
    rw [hd']
    exact modelHandleMap_mem hk ε r (le_of_lt hε) d

theorem negPart_norm_sq_ge_of_lower_bound {m k : ℕ} (hk : k ≤ m + 1) (c ε r δ : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hbig : r ^ 2 + ε + δ ≤ data.R ^ 2 / 8)
    {x : M} (hx : x ∈ sublevel f (c - ε))
    {y : MorseModel (m + 1)} (hxy : data.χ y = x)
    (hynorm : morseNorm (m + 1) y ≤ data.R)
    (hyfar : data.R / 2 ≤ ‖negPart hk y‖) :
    r ^ 2 + 2 * ε + δ ≤ ‖negPart hk y‖ ^ 2 := by
  have hlower : ‖posPart hk y‖ ^ 2 ≤ ‖negPart hk y‖ ^ 2 - 2 * ε := by
    have hf' : morseNormalForm hk c y ≤ c - ε := by
      rw [← data.normalForm_on y hynorm]
      rw [hxy]
      exact (by simpa [sublevel] using hx : f x ≤ c - ε)
    rw [morseNormalForm_split] at hf'
    nlinarith
  have hnorm_sq : ‖negPart hk y‖ ^ 2 + ‖posPart hk y‖ ^ 2 ≥ (data.R / 2) ^ 2 := by
    have hsqn : (data.R / 2) ^ 2 ≤ ‖negPart hk y‖ ^ 2 := by
      have hR2nonneg : 0 ≤ data.R / 2 := by nlinarith only [data.radius_pos]
      exact sq_le_sq.mpr (by
        rw [abs_of_nonneg hR2nonneg, abs_of_nonneg (norm_nonneg (negPart hk y))]
        exact hyfar)
    nlinarith only [hsqn, sq_nonneg (‖posPart hk y‖)]
  nlinarith only [hbig, hlower, hnorm_sq]

theorem chartSymm_mem_lowerSublevel_model {m k : ℕ} (hk : k ≤ m + 1) (c ε : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    {x : M} (hx : x ∈ morseChartBallImage hk c data) (hxlow : x ∈ sublevel f (c - ε)) :
    data.χ.symm x ∈ sublevel (morseNormalForm hk c) (c - ε) := by
  have hfx : f x = morseNormalForm hk c (data.χ.symm x) := by
    rcases hx with ⟨y, hy, hxy⟩
    have hsrc0 : y ∈ data.χ.source := data.closedBall_subset_source y (le_of_lt hy)
    have hxy' : data.χ.symm x = y := by
      rw [← hxy]
      exact data.χ.left_inv hsrc0
    calc
      f x = morseNormalForm hk c y := by
        rw [← hxy]
        exact data.normalForm_on y (le_of_lt hy)
      _ = morseNormalForm hk c (data.χ.symm x) := by rw [hxy']
  change morseNormalForm hk c (data.χ.symm x) ≤ c - ε
  rw [← hfx]
  exact (by simpa [sublevel] using hxlow : f x ≤ c - ε)

theorem morseCapRoundedLowerRound_mem_ballImage {m k : ℕ} (hk : k ≤ m + 1) (c ε r δ θ R₀ : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hε : 0 < ε) (hδ : 0 < δ) (hθ : 0 < θ) (hδr : δ < r ^ 2)
    (hR0 : 0 ≤ R₀) (hR0lt : R₀ < data.R)
    (hbig : 2 * (r ^ 2 + 2 * ε + δ) ≤ R₀ ^ 2)
    {x : M} (hxlow : x ∈ sublevel f (c - ε)) (hx : x ∈ morseChartBallImage hk c data) :
    morseCapRoundedLowerRound hk c ε r δ θ data x ∈ morseChartBallImage hk c data := by
  have hsymm_low : data.χ.symm x ∈ sublevel (morseNormalForm hk c) (c - ε) :=
    chartSymm_mem_lowerSublevel_model hk c ε data hx hxlow
  have hnormy : morseNorm (m + 1) (data.χ.symm x) < data.R :=
    chartSymm_norm_lt_of_mem_ballImage hk c data hx
  dsimp [morseCapRoundedLowerRound]
  rw [ite_eq_left hx]
  dsimp [morseChartBallImage]
  refine ⟨modelLowerRoundMap hk ε r δ θ (data.χ.symm x), ?_, rfl⟩
  by_cases hle : ‖negPart hk (data.χ.symm x)‖ ^ 2 ≤ r ^ 2 + 2 * ε + δ
  · have hnormle := modelLowerRoundMap_norm_sq_le_of_negPart_le hk c ε r δ θ
      (le_of_lt hε) hδ hθ hδr hsymm_low hle
    have hR0sq : R₀ ^ 2 < data.R ^ 2 := by
      exact sq_lt_sq.mpr (by
        rw [abs_of_nonneg hR0, abs_of_nonneg (le_of_lt data.radius_pos)]
        exact hR0lt)
    have hsq : morseNorm (m + 1) (modelLowerRoundMap hk ε r δ θ (data.χ.symm x)) ^ 2 <
        data.R ^ 2 := by
      nlinarith only [hnormle, hbig, hR0sq]
    have habs := sq_lt_sq.mp hsq
    rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (le_of_lt data.radius_pos)] at habs
  · have hgt : r ^ 2 + 2 * ε + δ ≤ ‖negPart hk (data.χ.symm x)‖ ^ 2 := le_of_not_ge hle
    have hself : modelLowerRoundMap hk ε r δ θ (data.χ.symm x) = data.χ.symm x :=
      modelLowerRoundMap_eq_self_of_ge hk ε r δ θ hθ hδ (data.χ.symm x) hgt
    rw [hself]
    exact hnormy

theorem morseCapRoundedLowerRound_mem_capRounded {m k : ℕ} (hk : k ≤ m + 1) (c ε r δ θ R₀ : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hε : 0 < ε) (hδ : 0 < δ) (hθ : 0 < θ) (hδr : δ < r ^ 2) (hθr : θ < r ^ 2)
    (hR0 : 0 ≤ R₀) (hR0lt : R₀ < data.R)
    (hbig : 2 * (r ^ 2 + 2 * ε + δ) ≤ R₀ ^ 2)
    {x : M} (hxlow : x ∈ sublevel f (c - ε)) :
    morseCapRoundedLowerRound hk c ε r δ θ data x ∈
      morseCapRoundedLowerSublevel hk c ε r δ θ data := by
  by_cases hb : x ∈ morseChartBallImage hk c data
  · have hsymm_low : data.χ.symm x ∈ sublevel (morseNormalForm hk c) (c - ε) :=
      chartSymm_mem_lowerSublevel_model hk c ε data hb hxlow
    dsimp [morseCapRoundedLowerRound]
    rw [ite_eq_left hb]
    dsimp [morseCapRoundedLowerSublevel]
    left
    refine ⟨modelLowerRoundMap hk ε r δ θ (data.χ.symm x), ?_, rfl⟩
    constructor
    · have himage : modelLowerRoundMap hk ε r δ θ (data.χ.symm x) ∈
          modelLowerRoundMap hk ε r δ θ '' (sublevel (morseNormalForm hk c) (c - ε)) :=
        ⟨data.χ.symm x, hsymm_low, rfl⟩
      exact (modelCapRoundedLowerFunctionInner_le_c_iff hk c ε r δ θ hθ hδ hδr hθr
        (modelLowerRoundMap hk ε r δ θ (data.χ.symm x))).mpr himage
    · have hlemax := modelLowerRoundMap_morseNorm_le_max hk c ε r δ θ R₀ (le_of_lt hε) hδ hθ hδr
        hR0 hbig hsymm_low
      have hylt : morseNorm (m + 1) (data.χ.symm x) < data.R :=
        chartSymm_norm_lt_of_mem_ballImage hk c data hb
      have hmaxlt : max R₀ (morseNorm (m + 1) (data.χ.symm x)) < data.R :=
        max_lt hR0lt hylt
      exact le_of_lt (lt_of_le_of_lt hlemax hmaxlt)
  · dsimp [morseCapRoundedLowerRound]
    rw [ite_eq_right hb]
    dsimp [morseCapRoundedLowerSublevel]
    right
    constructor
    · exact hxlow
    · intro hcb
      exact hb hcb.2

theorem morseCapRoundedLowerRound_mem_roundedAttachment {m k : ℕ} (hk : k ≤ m + 1)
    (c ε r δ θ R₀ : ℝ) {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M]
    [ChartedSpace H M] {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hε : 0 < ε) (hδ : 0 < δ) (hθ : 0 < θ) (hδr : δ < r ^ 2) (hθr : θ < r ^ 2)
    (hr : 0 < r) (hR0 : 0 ≤ R₀) (hR0lt : R₀ < data.R)
    (hbig : 2 * (r ^ 2 + 2 * ε + δ) ≤ R₀ ^ 2)
    (hRbig : r ^ 2 + 2 * ε + δ ≤ (data.R / 2) ^ 2)
    {x : M} (hxlow : x ∈ sublevel f (c - ε)) :
    morseCapRoundedLowerRound hk c ε r δ θ data x ∈ morseRoundedAttachment hk c ε r δ data := by
  exact morseCapRoundedLowerSublevel_subset_roundedAttachment hk c ε r δ θ data hε hδ hθ hδr hθr hr
    hRbig
    (morseCapRoundedLowerRound_mem_capRounded hk c ε r δ θ R₀ data hε hδ hθ hδr hθr hR0 hR0lt hbig hxlow)

theorem morseCapRoundedLowerUnround_round {m k : ℕ} (hk : k ≤ m + 1) (c ε r δ θ R₀ : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hε : 0 < ε) (hδ : 0 < δ) (hθ : 0 < θ) (hδr : δ < r ^ 2) (hθr : θ < r ^ 2)
    (hR0 : 0 ≤ R₀) (hR0lt : R₀ < data.R)
    (hbig : 2 * (r ^ 2 + 2 * ε + δ) ≤ R₀ ^ 2)
    {x : M} (hxlow : x ∈ sublevel f (c - ε)) :
    morseCapRoundedLowerUnround hk c ε r δ θ data
        (morseCapRoundedLowerRound hk c ε r δ θ data x) = x := by
  by_cases hb : x ∈ morseChartBallImage hk c data
  · have hsymm_low : data.χ.symm x ∈ sublevel (morseNormalForm hk c) (c - ε) :=
      chartSymm_mem_lowerSublevel_model hk c ε data hb hxlow
    have hball : morseCapRoundedLowerRound hk c ε r δ θ data x ∈ morseChartBallImage hk c data :=
      morseCapRoundedLowerRound_mem_ballImage hk c ε r δ θ R₀ data hε hδ hθ hδr hR0 hR0lt hbig hxlow hb
    have hround : morseCapRoundedLowerRound hk c ε r δ θ data x =
        data.χ (modelLowerRoundMap hk ε r δ θ (data.χ.symm x)) := by
      dsimp [morseCapRoundedLowerRound]
      rw [ite_eq_left hb]
    rw [hround]
    rw [hround] at hball
    have hnorm_round : morseNorm (m + 1) (modelLowerRoundMap hk ε r δ θ (data.χ.symm x)) < data.R := by
      have hlemax := modelLowerRoundMap_morseNorm_le_max hk c ε r δ θ R₀ (le_of_lt hε) hδ hθ hδr
        hR0 hbig hsymm_low
      have hylt : morseNorm (m + 1) (data.χ.symm x) < data.R :=
        chartSymm_norm_lt_of_mem_ballImage hk c data hb
      have hmaxlt : max R₀ (morseNorm (m + 1) (data.χ.symm x)) < data.R :=
        max_lt hR0lt hylt
      exact lt_of_le_of_lt hlemax hmaxlt
    have hsrc : modelLowerRoundMap hk ε r δ θ (data.χ.symm x) ∈ data.χ.source :=
      data.closedBall_subset_source (modelLowerRoundMap hk ε r δ θ (data.χ.symm x)) (le_of_lt hnorm_round)
    have hunround : morseCapRoundedLowerUnround hk c ε r δ θ data
        (data.χ (modelLowerRoundMap hk ε r δ θ (data.χ.symm x))) =
        data.χ (modelLowerRoundMapUnround hk ε r δ θ
          (modelLowerRoundMap hk ε r δ θ (data.χ.symm x))) := by
      dsimp [morseCapRoundedLowerUnround]
      rw [ite_eq_left hball]
      congr 1
      rw [data.χ.left_inv hsrc]
    rw [hunround]
    rw [modelLowerRoundMapUnround_round hk ε r δ θ hθ hδ hδr hθr (z := data.χ.symm x)]
    exact chartSymm_right_inv_of_mem_ballImage hk c data hb
  · have hround : morseCapRoundedLowerRound hk c ε r δ θ data x = x := by
      dsimp [morseCapRoundedLowerRound]
      rw [ite_eq_right hb]
    rw [hround]
    dsimp [morseCapRoundedLowerUnround]
    rw [ite_eq_right hb]

theorem chartSymm_mem_lowerRound_image_of_mem_capRounded {m k : ℕ} (hk : k ≤ m + 1)
    (c ε r δ θ R₀ : ℝ) {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M]
    [ChartedSpace H M] {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hε : 0 < ε) (hδ : 0 < δ) (hθ : 0 < θ) (hδr : δ < r ^ 2) (hθr : θ < r ^ 2)
    (hR0 : 0 ≤ R₀) (hR0lt : R₀ < data.R)
    (hbig : 2 * (r ^ 2 + 2 * ε + δ) ≤ R₀ ^ 2)
    (hRbig : r ^ 2 + 2 * ε + δ ≤ (data.R / 2) ^ 2)
    {x : M} (hx : x ∈ morseCapRoundedLowerSublevel hk c ε r δ θ data)
    (hb : x ∈ morseChartBallImage hk c data) :
    data.χ.symm x ∈
      modelLowerRoundMap hk ε r δ θ '' (sublevel (morseNormalForm hk c) (c - ε)) := by
  rcases hx with hx | hx
  · rcases hx with ⟨z, hz, hzx⟩
    have hsrc_z : z ∈ data.χ.source := data.closedBall_subset_source z hz.2
    have hsymm : data.χ.symm x = z := by
      rw [← hzx]
      exact data.χ.left_inv hsrc_z
    rw [hsymm]
    exact (modelCapRoundedLowerFunctionInner_le_c_iff hk c ε r δ θ hθ hδ hδr hθr z).mp hz.1
  · rcases hx with ⟨hxlow, hcomp⟩
    have hsymm_low : data.χ.symm x ∈ sublevel (morseNormalForm hk c) (c - ε) :=
      chartSymm_mem_lowerSublevel_model hk c ε data hb hxlow
    have hmem_closed : x ∈ data.χ '' {y : MorseModel (m + 1) | morseNorm (m + 1) y ≤ data.R} := by
      rcases hb with ⟨y, hy, hxy⟩
      change morseNorm (m + 1) y < data.R at hy
      exact ⟨y, le_of_lt hy, hxy⟩
    have hnegl : r ^ 2 + 2 * ε + δ ≤ ‖negPart hk (data.χ.symm x)‖ ^ 2 :=
      negPart_ge_of_mem_closedBall_not_core_ball_lower hk c ε r δ R₀ data hε hR0 hR0lt hbig hRbig
        hmem_closed (by simpa [sublevel] using hxlow : f x ≤ c - ε) hcomp
    have hinner : modelCapRoundedLowerFunctionInner hk c ε r δ θ (data.χ.symm x) ≤ c := by
      rw [modelCapRoundedLowerFunctionInner_eq_morse_add_eps_of_negPart_large hk c ε r δ θ hθ hδ hnegl]
      have hlow : morseNormalForm hk c (data.χ.symm x) ≤ c - ε := by
        simpa [sublevel] using hsymm_low
      nlinarith
    exact (modelCapRoundedLowerFunctionInner_le_c_iff hk c ε r δ θ hθ hδ hδr hθr
      (data.χ.symm x)).mp hinner

theorem morseCapRoundedLowerUnround_mem_lowerSublevel {m k : ℕ} (hk : k ≤ m + 1)
    (c ε r δ θ R₀ : ℝ) {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M]
    [ChartedSpace H M] {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hε : 0 < ε) (hδ : 0 < δ) (hθ : 0 < θ) (hδr : δ < r ^ 2) (hθr : θ < r ^ 2)
    (hR0 : 0 ≤ R₀) (hR0lt : R₀ < data.R)
    (hbig : 2 * (r ^ 2 + 2 * ε + δ) ≤ R₀ ^ 2)
    (hRbig : r ^ 2 + 2 * ε + δ ≤ (data.R / 2) ^ 2)
    {x : M} (hx : x ∈ morseCapRoundedLowerSublevel hk c ε r δ θ data) :
    morseCapRoundedLowerUnround hk c ε r δ θ data x ∈ sublevel f (c - ε) := by
  by_cases hb : x ∈ morseChartBallImage hk c data
  · have hy_image := chartSymm_mem_lowerRound_image_of_mem_capRounded hk c ε r δ θ R₀ data
      hε hδ hθ hδr hθr hR0 hR0lt hbig hRbig hx hb
    have hunround_low : modelLowerRoundMapUnround hk ε r δ θ (data.χ.symm x) ∈
        sublevel (morseNormalForm hk c) (c - ε) :=
      modelLowerRoundMapUnround_mem_sublevel hk c ε r δ θ hθ hδ hδr hθr hy_image
    have hnorm : morseNorm (m + 1) (modelLowerRoundMapUnround hk ε r δ θ (data.χ.symm x)) < data.R := by
      have hlemax := modelLowerRoundMapUnround_morseNorm_le_max hk c ε r δ θ R₀ (le_of_lt hε) hθ hδ
        hδr hθr hR0 hbig hy_image
      have hylt : morseNorm (m + 1) (data.χ.symm x) < data.R :=
        chartSymm_norm_lt_of_mem_ballImage hk c data hb
      have hmaxlt : max R₀ (morseNorm (m + 1) (data.χ.symm x)) < data.R :=
        max_lt hR0lt hylt
      exact lt_of_le_of_lt hlemax hmaxlt
    have hval : morseCapRoundedLowerUnround hk c ε r δ θ data x =
        data.χ (modelLowerRoundMapUnround hk ε r δ θ (data.χ.symm x)) := by
      dsimp [morseCapRoundedLowerUnround]
      rw [ite_eq_left hb]
    rw [hval]
    change f (data.χ (modelLowerRoundMapUnround hk ε r δ θ (data.χ.symm x))) ≤ c - ε
    rw [data.normalForm_on (modelLowerRoundMapUnround hk ε r δ θ (data.χ.symm x)) (le_of_lt hnorm)]
    exact hunround_low
  · dsimp [morseCapRoundedLowerUnround]
    rw [ite_eq_right hb]
    rcases hx with hx | hx
    · rcases hx with ⟨z, hz, hzx⟩
      have hsrc : z ∈ data.χ.source := data.closedBall_subset_source z hz.2
      have hnotball : z ∉ {y : MorseModel (m + 1) | morseNorm (m + 1) y < data.R} := by
        intro hzlt
        exact hb ⟨z, hzlt, hzx⟩
      have hnorm_eq : morseNorm (m + 1) z = data.R := le_antisymm hz.2 (le_of_not_gt hnotball)
      have hz_image : z ∈ modelLowerRoundMap hk ε r δ θ ''
          (sublevel (morseNormalForm hk c) (c - ε)) :=
        (modelCapRoundedLowerFunctionInner_le_c_iff hk c ε r δ θ hθ hδ hδr hθr z).mp hz.1
      have ht_ge : r ^ 2 + 2 * ε + δ ≤ ‖negPart hk z‖ ^ 2 := by
        by_contra h
        have ht_lt : ‖negPart hk z‖ ^ 2 < r ^ 2 + 2 * ε + δ := lt_of_not_ge h
        have hnorm_le := modelLowerRoundMap_image_norm_sq_le_of_negPart_le hk c ε r δ θ
          (le_of_lt hε) hδ hθ hδr hz_image (le_of_lt ht_lt)
        have hR0sq : R₀ ^ 2 < data.R ^ 2 := by
          exact sq_lt_sq.mpr (by
            rw [abs_of_nonneg hR0, abs_of_nonneg (le_of_lt data.radius_pos)]
            exact hR0lt)
        have hsq : morseNorm (m + 1) z ^ 2 = data.R ^ 2 := by rw [hnorm_eq]
        nlinarith only [hnorm_le, hbig, hsq, hR0sq]
      have hinner_eq : modelCapRoundedLowerFunctionInner hk c ε r δ θ z =
          morseNormalForm hk c z + ε :=
        modelCapRoundedLowerFunctionInner_eq_morse_add_eps_of_negPart_large hk c ε r δ θ hθ hδ ht_ge
      have hlow : morseNormalForm hk c z ≤ c - ε := by
        have hz1 : modelCapRoundedLowerFunctionInner hk c ε r δ θ z ≤ c := hz.1
        rw [hinner_eq] at hz1
        nlinarith
      change f x ≤ c - ε
      rw [← hzx]
      rw [data.normalForm_on z hz.2]
      exact hlow
    · exact hx.1

theorem morseCapRoundedLowerRound_unround {m k : ℕ} (hk : k ≤ m + 1) (c ε r δ θ R₀ : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hε : 0 < ε) (hδ : 0 < δ) (hθ : 0 < θ) (hδr : δ < r ^ 2) (hθr : θ < r ^ 2)
    (hR0 : 0 ≤ R₀) (hR0lt : R₀ < data.R)
    (hbig : 2 * (r ^ 2 + 2 * ε + δ) ≤ R₀ ^ 2)
    (hRbig : r ^ 2 + 2 * ε + δ ≤ (data.R / 2) ^ 2)
    {x : M} (hx : x ∈ morseCapRoundedLowerSublevel hk c ε r δ θ data) :
    morseCapRoundedLowerRound hk c ε r δ θ data
        (morseCapRoundedLowerUnround hk c ε r δ θ data x) = x := by
  by_cases hb : x ∈ morseChartBallImage hk c data
  · have hy_image := chartSymm_mem_lowerRound_image_of_mem_capRounded hk c ε r δ θ R₀ data
      hε hδ hθ hδr hθr hR0 hR0lt hbig hRbig hx hb
    have hnorm : morseNorm (m + 1) (modelLowerRoundMapUnround hk ε r δ θ (data.χ.symm x)) < data.R := by
      have hlemax := modelLowerRoundMapUnround_morseNorm_le_max hk c ε r δ θ R₀ (le_of_lt hε) hθ hδ
        hδr hθr hR0 hbig hy_image
      have hylt : morseNorm (m + 1) (data.χ.symm x) < data.R :=
        chartSymm_norm_lt_of_mem_ballImage hk c data hb
      have hmaxlt : max R₀ (morseNorm (m + 1) (data.χ.symm x)) < data.R :=
        max_lt hR0lt hylt
      exact lt_of_le_of_lt hlemax hmaxlt
    have hsrc : modelLowerRoundMapUnround hk ε r δ θ (data.χ.symm x) ∈ data.χ.source :=
      data.closedBall_subset_source (modelLowerRoundMapUnround hk ε r δ θ (data.χ.symm x)) (le_of_lt hnorm)
    have hunround : morseCapRoundedLowerUnround hk c ε r δ θ data x =
        data.χ (modelLowerRoundMapUnround hk ε r δ θ (data.χ.symm x)) := by
      dsimp [morseCapRoundedLowerUnround]
      rw [ite_eq_left hb]
    rw [hunround]
    have hball_unround : data.χ (modelLowerRoundMapUnround hk ε r δ θ (data.χ.symm x)) ∈
        morseChartBallImage hk c data := by
      dsimp [morseChartBallImage]
      refine ⟨modelLowerRoundMapUnround hk ε r δ θ (data.χ.symm x), hnorm, rfl⟩
    have hround : morseCapRoundedLowerRound hk c ε r δ θ data
        (data.χ (modelLowerRoundMapUnround hk ε r δ θ (data.χ.symm x))) =
        data.χ (modelLowerRoundMap hk ε r δ θ
          (modelLowerRoundMapUnround hk ε r δ θ (data.χ.symm x))) := by
      dsimp [morseCapRoundedLowerRound]
      rw [ite_eq_left hball_unround]
      congr 1
      rw [data.χ.left_inv hsrc]
    rw [hround]
    rw [modelLowerRoundMap_unround hk c ε r δ θ hθ hδ hδr hθr hy_image]
    exact chartSymm_right_inv_of_mem_ballImage hk c data hb
  · dsimp [morseCapRoundedLowerUnround]
    rw [ite_eq_right hb]
    dsimp [morseCapRoundedLowerRound]
    rw [ite_eq_right hb]

theorem continuousOn_morseCapRoundedLowerRound {m k : ℕ} (hk : k ≤ m + 1) (c ε r δ θ R₀ : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hε : 0 < ε) (hδ : 0 < δ) (hθ : 0 < θ) (hδr : δ < r ^ 2) (hθr : θ < r ^ 2)
    (hR0 : 0 ≤ R₀) (hR0lt : R₀ < data.R)
    (hbig : 2 * (r ^ 2 + 2 * ε + δ) ≤ R₀ ^ 2)
    (hRbig : r ^ 2 + 2 * ε + δ ≤ (data.R / 2) ^ 2)
    (hcont : Continuous f) :
    ContinuousOn (morseCapRoundedLowerRound hk c ε r δ θ data) (sublevel f (c - ε)) := by
  let CB : Set M := data.χ '' {y : MorseModel (m + 1) | morseNorm (m + 1) y ≤ data.R}
  have hCBclosed : IsClosed CB := by
    dsimp [CB]
    exact isClosed_morseChartClosedBallImage hk c data
  have hsubclosed : IsClosed (sublevel f (c - ε)) := isClosed_Iic.preimage hcont
  have hballopen : IsOpen (morseChartBallImage hk c data) :=
    isOpen_chiBallImage data.χ data.R (fun y hy => data.closedBall_subset_source y (le_of_lt hy))
  have hballcompl_closed : IsClosed (morseChartBallImage hk c data)ᶜ :=
    isClosed_compl_iff.mpr hballopen
  have h1 : ContinuousOn (morseCapRoundedLowerRound hk c ε r δ θ data)
      (sublevel f (c - ε) ∩ CB) := by
    have hχsymm : ContinuousOn data.χ.symm data.χ.target := data.χ.continuousOn_invFun
    have hχ : ContinuousOn data.χ data.χ.source := data.χ.continuousOn_toFun
    have hmodel : ContinuousOn (modelLowerRoundMap hk ε r δ θ) Set.univ :=
      (contDiff_modelLowerRoundMap hk ε r δ θ hθ hδ hδr hθr).continuous.continuousOn
    have h1a : ContinuousOn (fun x : M => modelLowerRoundMap hk ε r δ θ (data.χ.symm x))
        (sublevel f (c - ε) ∩ CB) := by
      refine hmodel.comp (hχsymm.mono ?_) ?_
      · intro x hx
        rcases hx.2 with ⟨y, hy, hxy⟩
        have hsrc0 : y ∈ data.χ.source := data.closedBall_subset_source y hy
        rw [← hxy]
        exact data.χ.map_source hsrc0
      · intro x hx
        trivial
    have h1b : ContinuousOn (fun x : M => data.χ (modelLowerRoundMap hk ε r δ θ (data.χ.symm x)))
        (sublevel f (c - ε) ∩ CB) := by
      refine hχ.comp h1a ?_
      intro x hx
      change modelLowerRoundMap hk ε r δ θ (data.χ.symm x) ∈ data.χ.source
      rcases hx.2 with ⟨y, hy, hxy⟩
      have hsrc0 : y ∈ data.χ.source := data.closedBall_subset_source y hy
      have hsymm : data.χ.symm x = y := by
        rw [← hxy]
        exact data.χ.left_inv hsrc0
      have hlow : y ∈ sublevel (morseNormalForm hk c) (c - ε) := by
        change morseNormalForm hk c y ≤ c - ε
        rw [← data.normalForm_on y hy]
        rw [hxy]
        exact (by simpa [sublevel] using hx.1 : f x ≤ c - ε)
      have hlemax := modelLowerRoundMap_morseNorm_le_max hk c ε r δ θ R₀ (le_of_lt hε) hδ hθ hδr
        hR0 hbig hlow
      have hnorm : morseNorm (m + 1) (modelLowerRoundMap hk ε r δ θ y) ≤ data.R := by
        have hmaxle : max R₀ (morseNorm (m + 1) y) ≤ data.R := max_le (le_of_lt hR0lt) hy
        exact le_trans hlemax hmaxle
      rw [hsymm]
      exact data.closedBall_subset_source (modelLowerRoundMap hk ε r δ θ y) hnorm
    exact h1b.congr (s := sublevel f (c - ε) ∩ CB)
      (g := morseCapRoundedLowerRound hk c ε r δ θ data) (by
        intro x hx
        by_cases hball : x ∈ morseChartBallImage hk c data
        · dsimp [morseCapRoundedLowerRound]
          rw [ite_eq_left hball]
        · dsimp [morseCapRoundedLowerRound]
          rw [ite_eq_right hball]
          rcases hx.2 with ⟨y, hy, hxy⟩
          have hsrc0 : y ∈ data.χ.source := data.closedBall_subset_source y hy
          have hsymm : data.χ.symm x = y := by
            rw [← hxy]
            exact data.χ.left_inv hsrc0
          have hnegl : r ^ 2 + 2 * ε + δ ≤ ‖negPart hk y‖ ^ 2 := by
            have hflow : f x ≤ c - ε := by simpa [sublevel] using hx.1
            have hcomp : x ∈ (morseChartCoreBallImage hk c data ∩ morseChartBallImage hk c data)ᶜ := by
              intro hcb
              exact hball hcb.2
            have hnegx := negPart_ge_of_mem_closedBall_not_core_ball_lower hk c ε r δ R₀ data
              hε hR0 hR0lt hbig hRbig hx.2 hflow hcomp
            rwa [hsymm] at hnegx
          have hself : modelLowerRoundMap hk ε r δ θ y = y :=
            modelLowerRoundMap_eq_self_of_ge hk ε r δ θ hθ hδ y hnegl
          rw [hsymm, hself]
          exact hxy.symm)
  have h2 : ContinuousOn (morseCapRoundedLowerRound hk c ε r δ θ data)
      (sublevel f (c - ε) ∩ (morseChartBallImage hk c data)ᶜ) := by
    refine continuousOn_id.congr (s := sublevel f (c - ε) ∩ (morseChartBallImage hk c data)ᶜ)
      (g := morseCapRoundedLowerRound hk c ε r δ θ data) ?_
    intro x hx
    dsimp [morseCapRoundedLowerRound]
    rw [ite_eq_right hx.2]
  have hunion := h1.union_of_isClosed h2 (hsubclosed.inter hCBclosed)
    (hsubclosed.inter hballcompl_closed)
  exact hunion.mono (by
    intro x hx
    by_cases h : x ∈ CB
    · exact Or.inl ⟨hx, h⟩
    · exact Or.inr ⟨hx, by
        intro hball
        rcases hball with ⟨y, hy, hxy⟩
        change morseNorm (m + 1) y < data.R at hy
        exact h ⟨y, le_of_lt hy, hxy⟩⟩)

theorem morseCapRoundedLowerRound_eq_self_of_negPart_gt {m k : ℕ} (hk : k ≤ m + 1) (c ε r δ θ : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hθ : 0 < θ) (hδ : 0 < δ) {x : M} (hx : x ∈ data.χ.target)
    (hneg : r ^ 2 + 2 * ε + δ < ‖negPart hk (data.χ.symm x)‖ ^ 2) :
    morseCapRoundedLowerRound hk c ε r δ θ data x = x := by
  by_cases hball : x ∈ morseChartBallImage hk c data
  · dsimp [morseCapRoundedLowerRound]
    rw [ite_eq_left hball]
    have hself : modelLowerRoundMap hk ε r δ θ (data.χ.symm x) = data.χ.symm x :=
      modelLowerRoundMap_eq_self_of_ge hk ε r δ θ hθ hδ (data.χ.symm x) (le_of_lt hneg)
    rw [hself]
    exact data.χ.right_inv hx
  · dsimp [morseCapRoundedLowerRound]
    rw [ite_eq_right hball]

theorem morseCapRoundedLowerRound_eq_self_of_not_mem_CB {m k : ℕ} (hk : k ≤ m + 1) (c ε r δ θ : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    {x : M} (hx : x ∉ data.χ '' {y : MorseModel (m + 1) | morseNorm (m + 1) y ≤ data.R}) :
    morseCapRoundedLowerRound hk c ε r δ θ data x = x := by
  dsimp [morseCapRoundedLowerRound]
  rw [ite_eq_right (by
    intro hball
    rcases hball with ⟨y, hy, hxy⟩
    change morseNorm (m + 1) y < data.R at hy
    exact hx ⟨y, le_of_lt hy, hxy⟩)]

theorem morseCapRoundedLowerUnround_eq_self_of_negPart_gt {m k : ℕ} (hk : k ≤ m + 1)
    (c ε r δ θ : ℝ) {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M]
    [ChartedSpace H M] {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hθ : 0 < θ) (hδ : 0 < δ) {x : M} (hx : x ∈ data.χ.target)
    (hneg : r ^ 2 + 2 * ε + δ < ‖negPart hk (data.χ.symm x)‖ ^ 2) :
    morseCapRoundedLowerUnround hk c ε r δ θ data x = x := by
  by_cases hball : x ∈ morseChartBallImage hk c data
  · dsimp [morseCapRoundedLowerUnround]
    rw [ite_eq_left hball]
    have hself : modelLowerRoundMapUnround hk ε r δ θ (data.χ.symm x) = data.χ.symm x :=
      modelLowerRoundMapUnround_eq_self_of_ge hk ε r δ θ hθ hδ (le_of_lt hneg)
    rw [hself]
    exact data.χ.right_inv hx
  · dsimp [morseCapRoundedLowerUnround]
    rw [ite_eq_right hball]

theorem morseCapRoundedLowerUnround_eq_self_of_not_mem_CB {m k : ℕ} (hk : k ≤ m + 1)
    (c ε r δ θ : ℝ) {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M]
    [ChartedSpace H M] {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    {x : M} (hx : x ∉ data.χ '' {y : MorseModel (m + 1) | morseNorm (m + 1) y ≤ data.R}) :
    morseCapRoundedLowerUnround hk c ε r δ θ data x = x := by
  dsimp [morseCapRoundedLowerUnround]
  rw [ite_eq_right (by
    intro hball
    rcases hball with ⟨y, hy, hxy⟩
    change morseNorm (m + 1) y < data.R at hy
    exact hx ⟨y, le_of_lt hy, hxy⟩)]

theorem contMDiffOn_morseCapRoundedLowerRound {m k : ℕ} (hk : k ≤ m + 1) (c ε r δ θ R₀ R₁ : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hε : 0 < ε) (hδ : 0 < δ) (hθ : 0 < θ) (hδr : δ < r ^ 2) (hθr : θ < r ^ 2)
    (hR0 : 0 ≤ R₀) (hR0lt1 : R₀ < R₁) (hR1R : R₁ ≤ data.R) (hR1R' : R₁ ≤ data.smoothRadius)
    (hbig : 2 * (r ^ 2 + 2 * ε + δ) ≤ R₀ ^ 2)
    :
    ContMDiffOn I I (↑(⊤ : ℕ∞) : WithTop ℕ∞)
      (morseCapRoundedLowerRound hk c ε r δ θ data) (sublevel f (c - ε)) := by
  let CB : Set M := data.χ '' {y : MorseModel (m + 1) | morseNorm (m + 1) y ≤ data.R}
  let A : Set M := data.χ '' {y : MorseModel (m + 1) | morseNorm (m + 1) y < R₁}
  let U : Set M :=
    {z : M | z ∈ data.χ.target ∧ r ^ 2 + 2 * ε + δ < ‖negPart hk (data.χ.symm z)‖ ^ 2} ∪ CBᶜ
  have hcontNorm : Continuous (fun y : MorseModel (m + 1) => morseNorm (m + 1) y) := by
    dsimp [morseNorm]
    exact continuous_norm.comp (PiLp.continuous_toLp (p := (2 : ENNReal)) (β := fun _ : Fin (m + 1) => ℝ))
  have hA_sub : A ⊆ data.χ '' Metric.ball (0 : MorseModel (m + 1)) data.smoothRadius := by
    intro x hx
    rcases hx with ⟨y, hy, hxy⟩
    refine ⟨y, Metric.mem_ball.mpr (by
      simpa [dist_zero_right, dist_eq_norm] using
        lt_of_le_of_lt (morseNorm_piNorm_le y) (lt_of_lt_of_le hy hR1R')), hxy⟩
  have hAsrc : {y : MorseModel (m + 1) | morseNorm (m + 1) y < R₁} ⊆ data.χ.source := by
    intro y hy
    exact data.closedBall_subset_source y (le_trans (le_of_lt hy) hR1R)
  have hAopen : IsOpen A := by
    dsimp [A]
    exact data.χ.isOpen_image_of_subset_source (isOpen_lt hcontNorm continuous_const) hAsrc
  have hfar_open : IsOpen {z : M | z ∈ data.χ.target ∧
      r ^ 2 + 2 * ε + δ < ‖negPart hk (data.χ.symm z)‖ ^ 2} := by
    rw [isOpen_iff_mem_nhds]
    intro z hz
    rcases hz with ⟨hztgt, hzneg⟩
    have hcontSymm : ContinuousAt data.χ.symm z := by
      exact (data.χ.continuousOn_invFun z hztgt).continuousAt
        (IsOpen.mem_nhds data.χ.open_target hztgt)
    have hcontNeg : Continuous (fun y : MorseModel (m + 1) => ‖negPart hk y‖ ^ 2) :=
      (continuous_norm.comp (continuous_negPart hk)).pow 2
    have hcomp : ContinuousAt (fun w : M => ‖negPart hk (data.χ.symm w)‖ ^ 2) z :=
      hcontNeg.continuousAt.comp hcontSymm
    have hpre : (fun w : M => ‖negPart hk (data.χ.symm w)‖ ^ 2) ⁻¹'
        (Set.Ioi (r ^ 2 + 2 * ε + δ)) ∈ nhds z :=
      hcomp.preimage_mem_nhds (isOpen_Ioi.mem_nhds hzneg)
    simpa [Set.inter_def] using
      (Filter.inter_mem (IsOpen.mem_nhds data.χ.open_target hztgt) hpre)
  have hUopen : IsOpen U := by
    dsimp [U]
    exact hfar_open.union (isOpen_compl_iff.mpr (isClosed_morseChartClosedBallImage hk c data))
  have hχsymmOnA : ContMDiffOn I 𝓘(ℝ, MorseModel (m + 1)) (↑(⊤ : ℕ∞) : WithTop ℕ∞)
      data.χ.symm A := data.symm_contMDiffOn.mono hA_sub
  have hχOnA : ContMDiffOn 𝓘(ℝ, MorseModel (m + 1)) I (↑(⊤ : ℕ∞) : WithTop ℕ∞) data.χ
      {y : MorseModel (m + 1) | morseNorm (m + 1) y < R₁} :=
    data.contMDiffOn.mono (by
      intro y hy
      exact Metric.mem_ball.mpr (by
        simpa [dist_zero_right, dist_eq_norm] using
          lt_of_le_of_lt (morseNorm_piNorm_le y) (lt_of_lt_of_le hy hR1R')))
  intro x hx
  by_cases hA : x ∈ A
  · have hAt : ContMDiffAt I I (↑(⊤ : ℕ∞) : WithTop ℕ∞)
        (morseCapRoundedLowerRound hk c ε r δ θ data) x := by
      have hχsymmAt : ContMDiffAt I 𝓘(ℝ, MorseModel (m + 1)) (↑(⊤ : ℕ∞) : WithTop ℕ∞)
          data.χ.symm x := hχsymmOnA.contMDiffAt (hAopen.mem_nhds hA)
      have hmodelAt : ContMDiffAt 𝓘(ℝ, MorseModel (m + 1)) 𝓘(ℝ, MorseModel (m + 1))
          (↑(⊤ : ℕ∞) : WithTop ℕ∞) (modelLowerRoundMap hk ε r δ θ) (data.χ.symm x) :=
        (contMDiff_modelLowerRoundMap hk ε r δ θ hθ hδ hδr hθr).contMDiffAt
      have hχAt : ContMDiffAt 𝓘(ℝ, MorseModel (m + 1)) I (↑(⊤ : ℕ∞) : WithTop ℕ∞) data.χ
          (modelLowerRoundMap hk ε r δ θ (data.χ.symm x)) := by
        rcases hA with ⟨y, hy, hxy⟩
        have hsrc0 : y ∈ data.χ.source := data.closedBall_subset_source y (le_trans (le_of_lt hy) hR1R)
        have hsymm : data.χ.symm x = y := by
          rw [← hxy]
          exact data.χ.left_inv hsrc0
        have hlow : y ∈ sublevel (morseNormalForm hk c) (c - ε) := by
          change morseNormalForm hk c y ≤ c - ε
          rw [← data.normalForm_on y (le_trans (le_of_lt hy) hR1R)]
          rw [hxy]
          exact (by simpa [sublevel] using hx : f x ≤ c - ε)
        have hlemax := modelLowerRoundMap_morseNorm_le_max hk c ε r δ θ R₀ (le_of_lt hε) hδ hθ hδr
          hR0 hbig hlow
        have hnorm : morseNorm (m + 1) (modelLowerRoundMap hk ε r δ θ y) < R₁ := by
          have hmaxlt : max R₀ (morseNorm (m + 1) y) < R₁ := max_lt hR0lt1 hy
          exact lt_of_le_of_lt hlemax hmaxlt
        rw [hsymm]
        exact hχOnA.contMDiffAt ((isOpen_lt hcontNorm continuous_const).mem_nhds hnorm)
      have hcomp : ContMDiffAt I I (↑(⊤ : ℕ∞) : WithTop ℕ∞)
          (fun z : M => data.χ (modelLowerRoundMap hk ε r δ θ (data.χ.symm z))) x :=
        hχAt.comp x (hmodelAt.comp x hχsymmAt)
      exact hcomp.congr_of_eventuallyEq (Filter.eventually_of_mem (hAopen.mem_nhds hA) (fun z hz => by
        dsimp [morseCapRoundedLowerRound]
        rw [ite_eq_left (by
          dsimp [morseChartBallImage]
          rcases hz with ⟨y, hy, hxy⟩
          exact ⟨y, lt_of_lt_of_le hy hR1R, hxy⟩)]))
    exact hAt.contMDiffWithinAt
  · have hxU : x ∈ U := by
      dsimp [U]
      by_cases hCB : x ∈ CB
      · left
        rcases hCB with ⟨y, hy, hxy⟩
        change morseNorm (m + 1) y ≤ data.R at hy
        have hsrc0 : y ∈ data.χ.source := data.closedBall_subset_source y hy
        have hsymm : data.χ.symm x = y := by
          rw [← hxy]
          exact data.χ.left_inv hsrc0
        have hnotA : x ∉ A := hA
        have hnorm_ge : R₁ ≤ morseNorm (m + 1) y := by
          by_contra h
          exact hnotA (by dsimp [A]; exact ⟨y, lt_of_not_ge h, hxy⟩)
        have hnegl_gt : r ^ 2 + 2 * ε + δ < ‖negPart hk y‖ ^ 2 := by
          have hflow : f x ≤ c - ε := by simpa [sublevel] using hx
          have hlow : ‖posPart hk y‖ ^ 2 ≤ ‖negPart hk y‖ ^ 2 - 2 * ε := by
            have hf' : morseNormalForm hk c y ≤ c - ε := by
              rw [← data.normalForm_on y hy]
              rw [hxy]
              exact hflow
            rw [morseNormalForm_split] at hf'
            nlinarith only [hf']
          have hnorm_sq : ‖negPart hk y‖ ^ 2 + ‖posPart hk y‖ ^ 2 ≥ R₁ ^ 2 := by
            have hsq : R₁ ^ 2 ≤ morseNorm (m + 1) y ^ 2 := by
              have hnon : 0 ≤ morseNorm (m + 1) y := norm_nonneg _
              have hR1' : 0 ≤ R₁ := le_trans hR0 hR0lt1.le
              exact sq_le_sq.mpr (by
                rw [abs_of_nonneg hR1', abs_of_nonneg hnon]
                exact hnorm_ge)
            have hsq' : morseNorm (m + 1) y ^ 2 = ‖negPart hk y‖ ^ 2 + ‖posPart hk y‖ ^ 2 := by
              exact morseNorm_sq_eq_negPart_add_posPart hk y
            nlinarith only [hsq, hsq']
          have hR0sq : R₀ ^ 2 < R₁ ^ 2 := by
            exact sq_lt_sq.mpr (by
              rw [abs_of_nonneg hR0, abs_of_nonneg (le_trans hR0 hR0lt1.le)]
              exact hR0lt1)
          nlinarith only [hlow, hnorm_sq, hbig, hR0sq, hε]
        constructor
        · rw [← hxy]
          exact data.χ.map_source hsrc0
        · rw [hsymm]
          exact hnegl_gt
      · right
        exact hCB
    have hAt : ContMDiffAt I I (↑(⊤ : ℕ∞) : WithTop ℕ∞)
        (morseCapRoundedLowerRound hk c ε r δ θ data) x := by
      refine (contMDiffAt_id (I := I) (M := M) (n := (↑(⊤ : ℕ∞) : WithTop ℕ∞)) (x := x)).congr_of_eventuallyEq ?_
      refine Filter.eventually_of_mem (hUopen.mem_nhds hxU) ?_
      intro z hz
      dsimp [U] at hz
      rcases hz with hz | hz
      · exact morseCapRoundedLowerRound_eq_self_of_negPart_gt hk c ε r δ θ data hθ hδ hz.1 hz.2
      · exact morseCapRoundedLowerRound_eq_self_of_not_mem_CB hk c ε r δ θ data hz
    exact hAt.contMDiffWithinAt

noncomputable def morseCapRoundedLowerRoundGlobal {m k : ℕ} (hk : k ≤ m + 1)
    (c ε r δ θ η : ℝ) {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M]
    [ChartedSpace H M] {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f) (x : M) : M := by
  classical
  exact if hx : x ∈ morseChartBallImage hk c data then
    data.χ (modelLowerRoundMapGlobal hk c ε r δ θ η (data.χ.symm x))
  else x

theorem morseCapRoundedLowerRoundGlobal_eq_self_of_negPart_gt {m k : ℕ} (hk : k ≤ m + 1)
    (c ε r δ θ η : ℝ) {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M]
    [ChartedSpace H M] {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hθ : 0 < θ) (hδ : 0 < δ) {x : M} (hx : x ∈ data.χ.target)
    (hneg : r ^ 2 + 2 * ε + δ < ‖negPart hk (data.χ.symm x)‖ ^ 2) :
    morseCapRoundedLowerRoundGlobal hk c ε r δ θ η data x = x := by
  by_cases hball : x ∈ morseChartBallImage hk c data
  · dsimp [morseCapRoundedLowerRoundGlobal]
    rw [ite_eq_left hball]
    have hself : modelLowerRoundMapGlobal hk c ε r δ θ η (data.χ.symm x) = data.χ.symm x := by
      dsimp [modelLowerRoundMapGlobal, modelLowerRoundScaleGlobal]
      have hsc : modelRoundScale ε r δ θ (‖negPart hk (data.χ.symm x)‖ ^ 2) = 1 :=
        modelRoundScale_eq_one_of_ge hθ hδ (le_of_lt hneg)
      rw [hsc]
      ring_nf
      simp only [one_smul]
      rw [recombine_decompose hk (data.χ.symm x)]
    rw [hself]
    exact data.χ.right_inv hx
  · dsimp [morseCapRoundedLowerRoundGlobal]
    rw [ite_eq_right hball]

theorem morseCapRoundedLowerRoundGlobal_eq_self_of_not_mem_CB {m k : ℕ} (hk : k ≤ m + 1)
    (c ε r δ θ η : ℝ) {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M]
    [ChartedSpace H M] {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    {x : M} (hx : x ∉ data.χ '' {y : MorseModel (m + 1) | morseNorm (m + 1) y ≤ data.R}) :
    morseCapRoundedLowerRoundGlobal hk c ε r δ θ η data x = x := by
  dsimp [morseCapRoundedLowerRoundGlobal]
  rw [ite_eq_right (by
    intro hball
    rcases hball with ⟨y, hy, hxy⟩
    change morseNorm (m + 1) y < data.R at hy
    exact hx ⟨y, le_of_lt hy, hxy⟩)]

theorem morseCapRoundedLowerRoundGlobal_eq_self_of_above {m k : ℕ} (hk : k ≤ m + 1)
    (c ε r δ θ η : ℝ) {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M]
    [ChartedSpace H M] {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hη : 0 < η) {x : M} (hx : x ∈ data.χ.target) (habove : c - ε + η ≤ f x) :
    morseCapRoundedLowerRoundGlobal hk c ε r δ θ η data x = x := by
  by_cases hball : x ∈ morseChartBallImage hk c data
  · dsimp [morseCapRoundedLowerRoundGlobal]
    rw [ite_eq_left hball]
    rcases hball with ⟨y, hy, hxy⟩
    have hsrc0 : y ∈ data.χ.source := data.closedBall_subset_source y (le_of_lt hy)
    have hsymm : data.χ.symm x = y := by
      rw [← hxy]
      exact data.χ.left_inv hsrc0
    have habove_model : c - ε + η ≤ morseNormalForm hk c y := by
      rw [← data.normalForm_on y (le_of_lt hy)]
      rw [hxy]
      exact habove
    have hself : modelLowerRoundMapGlobal hk c ε r δ θ η (data.χ.symm x) = data.χ.symm x := by
      rw [hsymm]
      exact modelLowerRoundMapGlobal_eq_self_of_above hk c ε r δ θ η hη habove_model
    rw [hself]
    exact data.χ.right_inv hx
  · dsimp [morseCapRoundedLowerRoundGlobal]
    rw [ite_eq_right hball]

theorem morseCapRoundedLowerRoundGlobal_eq_round_of_sublevel {m k : ℕ} (hk : k ≤ m + 1)
    (c ε r δ θ η : ℝ) {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M]
    [ChartedSpace H M] {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hη : 0 < η) {x : M} (hx : x ∈ sublevel f (c - ε)) :
    morseCapRoundedLowerRoundGlobal hk c ε r δ θ η data x =
      morseCapRoundedLowerRound hk c ε r δ θ data x := by
  by_cases hball : x ∈ morseChartBallImage hk c data
  · dsimp [morseCapRoundedLowerRoundGlobal, morseCapRoundedLowerRound]
    rw [ite_eq_left hball, ite_eq_left hball]
    rcases hball with ⟨y, hy, hxy⟩
    have hsrc : y ∈ data.χ.source := data.closedBall_subset_source y (le_of_lt hy)
    have hsymm : data.χ.symm x = y := by
      rw [← hxy]
      exact data.χ.left_inv hsrc
    have hlow : morseNormalForm hk c y ≤ c - ε := by
      rw [← data.normalForm_on y (le_of_lt hy)]
      rw [hxy]
      exact (by simpa [sublevel] using hx : f x ≤ c - ε)
    rw [hsymm]
    exact congrArg (fun z : MorseModel (m + 1) => data.χ z)
      (modelLowerRoundMapGlobal_eq_modelLowerRoundMap_of_sublevel hk c ε r δ θ η hη hlow)
  · dsimp [morseCapRoundedLowerRoundGlobal, morseCapRoundedLowerRound]
    rw [ite_eq_right hball, ite_eq_right hball]

theorem contMDiff_morseCapRoundedLowerRoundGlobal {m k : ℕ} (hk : k ≤ m + 1)
    (c ε r δ θ η R₀ R₁ : ℝ) {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M]
    [T2Space M] [ChartedSpace H M] {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hε : 0 < ε) (hδ : 0 < δ) (hθ : 0 < θ) (hδr : δ < r ^ 2) (hθr : θ < r ^ 2)
    (hη : 0 < η) (hηθ : 2 * η ≤ r ^ 2 - θ) (hηε : η < ε)
    (hR0 : 0 ≤ R₀) (hR0lt1 : R₀ < R₁) (hR1R : R₁ ≤ data.R) (hR1R' : R₁ ≤ data.smoothRadius)
    (h2R0lt1 : 2 * R₀ < R₁) (hbig : 2 * (r ^ 2 + 2 * ε + δ) ≤ R₀ ^ 2)
    (hcont : Continuous f) :
    ContMDiff I I (↑(⊤ : ℕ∞) : WithTop ℕ∞)
      (morseCapRoundedLowerRoundGlobal hk c ε r δ θ η data) := by
  let CB : Set M := data.χ '' {y : MorseModel (m + 1) | morseNorm (m + 1) y ≤ data.R}
  let A : Set M := data.χ '' {y : MorseModel (m + 1) | morseNorm (m + 1) y < R₁}
  let U₁ : Set M := {z : M | c - ε + η < f z} ∩ data.χ.target
  let U₂ : Set M := {z : M | z ∈ data.χ.target ∧ r ^ 2 + 2 * ε + δ < ‖negPart hk (data.χ.symm z)‖ ^ 2}
  let U : Set M := U₁ ∪ U₂ ∪ CBᶜ
  have hcontNorm : Continuous (fun y : MorseModel (m + 1) => morseNorm (m + 1) y) := by
    dsimp [morseNorm]
    exact continuous_norm.comp (PiLp.continuous_toLp (p := (2 : ENNReal)) (β := fun _ : Fin (m + 1) => ℝ))
  have hA_sub : A ⊆ data.χ '' Metric.ball (0 : MorseModel (m + 1)) data.smoothRadius := by
    intro x hx
    rcases hx with ⟨y, hy, hxy⟩
    refine ⟨y, Metric.mem_ball.mpr (by
      simpa [dist_zero_right, dist_eq_norm] using
        lt_of_le_of_lt (morseNorm_piNorm_le y) (lt_of_lt_of_le hy hR1R')), hxy⟩
  have hAsrc : {y : MorseModel (m + 1) | morseNorm (m + 1) y < R₁} ⊆ data.χ.source := by
    intro y hy
    exact data.closedBall_subset_source y (le_trans (le_of_lt hy) hR1R)
  have hAopen : IsOpen A := by
    dsimp [A]
    exact data.χ.isOpen_image_of_subset_source (isOpen_lt hcontNorm continuous_const) hAsrc
  have hU₁open : IsOpen U₁ := by
    dsimp [U₁]
    have hlt : IsOpen {z : M | c - ε + η < f z} :=
      isOpen_lt (continuous_const : Continuous (fun _ : M => c - ε + η)) hcont
    exact hlt.inter data.χ.open_target
  have hU₂open : IsOpen U₂ := by
    rw [isOpen_iff_mem_nhds]
    intro z hz
    rcases hz with ⟨hztgt, hzneg⟩
    have hcontSymm : ContinuousAt data.χ.symm z := by
      exact (data.χ.continuousOn_invFun z hztgt).continuousAt
        (IsOpen.mem_nhds data.χ.open_target hztgt)
    have hcontNeg : Continuous (fun y : MorseModel (m + 1) => ‖negPart hk y‖ ^ 2) :=
      (continuous_norm.comp (continuous_negPart hk)).pow 2
    have hcomp : ContinuousAt (fun w : M => ‖negPart hk (data.χ.symm w)‖ ^ 2) z :=
      hcontNeg.continuousAt.comp hcontSymm
    have hpre : (fun w : M => ‖negPart hk (data.χ.symm w)‖ ^ 2) ⁻¹'
        (Set.Ioi (r ^ 2 + 2 * ε + δ)) ∈ nhds z :=
      hcomp.preimage_mem_nhds (isOpen_Ioi.mem_nhds hzneg)
    simpa [Set.inter_def] using
      (Filter.inter_mem (IsOpen.mem_nhds data.χ.open_target hztgt) hpre)
  have hUopen : IsOpen U := by
    dsimp [U]
    exact (hU₁open.union hU₂open).union
      (isOpen_compl_iff.mpr (isClosed_morseChartClosedBallImage hk c data))
  have hχsymmOnA : ContMDiffOn I 𝓘(ℝ, MorseModel (m + 1)) (↑(⊤ : ℕ∞) : WithTop ℕ∞)
      data.χ.symm A := data.symm_contMDiffOn.mono hA_sub
  have hχOnA : ContMDiffOn 𝓘(ℝ, MorseModel (m + 1)) I (↑(⊤ : ℕ∞) : WithTop ℕ∞) data.χ
      {y : MorseModel (m + 1) | morseNorm (m + 1) y < R₁} :=
    data.contMDiffOn.mono (by
      intro y hy
      exact Metric.mem_ball.mpr (by
        simpa [dist_zero_right, dist_eq_norm] using
          lt_of_le_of_lt (morseNorm_piNorm_le y) (lt_of_lt_of_le hy hR1R')))
  have hmdl : ContMDiff (𝓘(ℝ, MorseModel (m + 1))) (𝓘(ℝ, MorseModel (m + 1)))
      (↑(⊤ : ℕ∞) : WithTop ℕ∞) (modelLowerRoundMapGlobal hk c ε r δ θ η) :=
    contMDiff_iff_contDiff.mpr (contDiff_modelLowerRoundMapGlobal hk c ε r δ θ η hθ hδ hδr hθr)
  intro x
  by_cases hA : x ∈ A
  · have hAt : ContMDiffAt I I (↑(⊤ : ℕ∞) : WithTop ℕ∞)
        (morseCapRoundedLowerRoundGlobal hk c ε r δ θ η data) x := by
      have hχsymmAt : ContMDiffAt I 𝓘(ℝ, MorseModel (m + 1)) (↑(⊤ : ℕ∞) : WithTop ℕ∞)
          data.χ.symm x := hχsymmOnA.contMDiffAt (hAopen.mem_nhds hA)
      have hmodelAt : ContMDiffAt 𝓘(ℝ, MorseModel (m + 1)) 𝓘(ℝ, MorseModel (m + 1))
          (↑(⊤ : ℕ∞) : WithTop ℕ∞) (modelLowerRoundMapGlobal hk c ε r δ θ η) (data.χ.symm x) :=
        hmdl.contMDiffAt
      have hχAt : ContMDiffAt 𝓘(ℝ, MorseModel (m + 1)) I (↑(⊤ : ℕ∞) : WithTop ℕ∞) data.χ
          (modelLowerRoundMapGlobal hk c ε r δ θ η (data.χ.symm x)) := by
        rcases hA with ⟨y, hy, hxy⟩
        have hsrc0 : y ∈ data.χ.source := data.closedBall_subset_source y (le_trans (le_of_lt hy) hR1R)
        have hsymm : data.χ.symm x = y := by
          rw [← hxy]
          exact data.χ.left_inv hsrc0
        have hnormle := modelLowerRoundMapGlobal_morseNorm_le_max_two hk c ε r δ θ η R₀
          (le_of_lt hε) hδ hθ hδr hη hηθ hR0 hbig y
        have hnorm : morseNorm (m + 1) (modelLowerRoundMapGlobal hk c ε r δ θ η y) < R₁ := by
          have hmaxlt : max (2 * R₀) (morseNorm (m + 1) y) < R₁ := max_lt h2R0lt1 hy
          exact lt_of_le_of_lt hnormle hmaxlt
        rw [hsymm]
        exact hχOnA.contMDiffAt ((isOpen_lt hcontNorm continuous_const).mem_nhds hnorm)
      have hcomp : ContMDiffAt I I (↑(⊤ : ℕ∞) : WithTop ℕ∞)
          (fun z : M => data.χ (modelLowerRoundMapGlobal hk c ε r δ θ η (data.χ.symm z))) x :=
        hχAt.comp x (hmodelAt.comp x hχsymmAt)
      exact hcomp.congr_of_eventuallyEq (Filter.eventually_of_mem (hAopen.mem_nhds hA) (fun z hz => by
        dsimp [morseCapRoundedLowerRoundGlobal]
        rw [ite_eq_left (by
          dsimp [morseChartBallImage]
          rcases hz with ⟨y, hy, hxy⟩
          exact ⟨y, lt_of_lt_of_le hy hR1R, hxy⟩)]))
    exact hAt.contMDiffWithinAt
  · have hxU : x ∈ U := by
      dsimp [U]
      by_cases hCB : x ∈ CB
      · rcases hCB with ⟨y, hy, hxy⟩
        change morseNorm (m + 1) y ≤ data.R at hy
        have hsrc0 : y ∈ data.χ.source := data.closedBall_subset_source y hy
        have hsymm : data.χ.symm x = y := by
          rw [← hxy]
          exact data.χ.left_inv hsrc0
        have hnotA : x ∉ A := hA
        have hnorm_ge : R₁ ≤ morseNorm (m + 1) y := by
          by_contra h
          exact hnotA (by dsimp [A]; exact ⟨y, lt_of_not_ge h, hxy⟩)
        by_cases hneg_gt : r ^ 2 + 2 * ε + δ < ‖negPart hk y‖ ^ 2
        · left
          right
          constructor
          · rw [← hxy]
            exact data.χ.map_source hsrc0
          · rw [hsymm]
            exact hneg_gt
        · left
          left
          have hneg_le : ‖negPart hk y‖ ^ 2 ≤ r ^ 2 + 2 * ε + δ := le_of_not_gt hneg_gt
          have hnorm_sq : ‖negPart hk y‖ ^ 2 + ‖posPart hk y‖ ^ 2 ≥ R₁ ^ 2 := by
            have hsq : R₁ ^ 2 ≤ morseNorm (m + 1) y ^ 2 := by
              have hnon : 0 ≤ morseNorm (m + 1) y := norm_nonneg _
              have hR1' : 0 ≤ R₁ := le_trans hR0 hR0lt1.le
              exact sq_le_sq.mpr (by
                rw [abs_of_nonneg hR1', abs_of_nonneg hnon]
                exact hnorm_ge)
            have hsq' : morseNorm (m + 1) y ^ 2 = ‖negPart hk y‖ ^ 2 + ‖posPart hk y‖ ^ 2 := by
              exact morseNorm_sq_eq_negPart_add_posPart hk y
            nlinarith only [hsq, hsq']
          have hR0sq : R₀ ^ 2 < R₁ ^ 2 := by
            exact sq_lt_sq.mpr (by
              rw [abs_of_nonneg hR0, abs_of_nonneg (le_trans hR0 hR0lt1.le)]
              exact hR0lt1)
          have hf_ge : c - ε + η < f x := by
            rw [← hxy]
            rw [data.normalForm_on y hy]
            rw [morseNormalForm_split hk c y]
            nlinarith only [hnorm_sq, hneg_le, hbig, hR0sq, hηε, hε]
          constructor
          · exact hf_ge
          · rw [← hxy]
            exact data.χ.map_source hsrc0
      · right
        exact hCB
    have hAt : ContMDiffAt I I (↑(⊤ : ℕ∞) : WithTop ℕ∞)
        (morseCapRoundedLowerRoundGlobal hk c ε r δ θ η data) x := by
      refine (contMDiffAt_id (I := I) (M := M) (n := (↑(⊤ : ℕ∞) : WithTop ℕ∞)) (x := x)).congr_of_eventuallyEq ?_
      refine Filter.eventually_of_mem (hUopen.mem_nhds hxU) ?_
      intro z hz
      dsimp [U, U₁, U₂] at hz
      rcases hz with hz | hz
      · rcases hz with hz | hz
        · rcases hz with ⟨habove, hztgt⟩
          exact morseCapRoundedLowerRoundGlobal_eq_self_of_above hk c ε r δ θ η data hη hztgt
            (le_of_lt habove)
        · exact morseCapRoundedLowerRoundGlobal_eq_self_of_negPart_gt hk c ε r δ θ η data hθ hδ hz.1 hz.2
      · exact morseCapRoundedLowerRoundGlobal_eq_self_of_not_mem_CB hk c ε r δ θ η data hz
    exact hAt.contMDiffWithinAt

theorem chartSymm_mem_lowerRound_image_of_mem_capRounded_closedBall {m k : ℕ} (hk : k ≤ m + 1)
    (c ε r δ θ R₀ : ℝ) {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M]
    [ChartedSpace H M] {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hε : 0 < ε) (hδ : 0 < δ) (hθ : 0 < θ) (hδr : δ < r ^ 2) (hθr : θ < r ^ 2)
    (hR0 : 0 ≤ R₀) (hR0lt : R₀ < data.R)
    (hbig : 2 * (r ^ 2 + 2 * ε + δ) ≤ R₀ ^ 2)
    (hRbig : r ^ 2 + 2 * ε + δ ≤ (data.R / 2) ^ 2)
    {x : M} (hx : x ∈ morseCapRoundedLowerSublevel hk c ε r δ θ data)
    (hcb : x ∈ data.χ '' {y : MorseModel (m + 1) | morseNorm (m + 1) y ≤ data.R}) :
    data.χ.symm x ∈
      modelLowerRoundMap hk ε r δ θ '' (sublevel (morseNormalForm hk c) (c - ε)) := by
  rcases hx with hx | hx
  · rcases hx with ⟨z, hz, hzx⟩
    have hsrc_z : z ∈ data.χ.source := data.closedBall_subset_source z hz.2
    have hsymm : data.χ.symm x = z := by
      rw [← hzx]
      exact data.χ.left_inv hsrc_z
    rw [hsymm]
    exact (modelCapRoundedLowerFunctionInner_le_c_iff hk c ε r δ θ hθ hδ hδr hθr z).mp hz.1
  · rcases hx with ⟨hxlow, hcomp⟩
    have hsymm_low : data.χ.symm x ∈ sublevel (morseNormalForm hk c) (c - ε) := by
      rcases hcb with ⟨y, hy, hxy⟩
      have hsrc0 : y ∈ data.χ.source := data.closedBall_subset_source y hy
      have hsymm : data.χ.symm x = y := by
        rw [← hxy]
        exact data.χ.left_inv hsrc0
      change morseNormalForm hk c (data.χ.symm x) ≤ c - ε
      rw [hsymm]
      rw [← data.normalForm_on y hy]
      rw [hxy]
      exact (by simpa [sublevel] using hxlow : f x ≤ c - ε)
    have hnegl : r ^ 2 + 2 * ε + δ ≤ ‖negPart hk (data.χ.symm x)‖ ^ 2 :=
      negPart_ge_of_mem_closedBall_not_core_ball_lower hk c ε r δ R₀ data hε hR0 hR0lt hbig hRbig
        hcb (by simpa [sublevel] using hxlow : f x ≤ c - ε) hcomp
    have hinner : modelCapRoundedLowerFunctionInner hk c ε r δ θ (data.χ.symm x) ≤ c := by
      rw [modelCapRoundedLowerFunctionInner_eq_morse_add_eps_of_negPart_large hk c ε r δ θ hθ hδ hnegl]
      have hlow : morseNormalForm hk c (data.χ.symm x) ≤ c - ε := by
        simpa [sublevel] using hsymm_low
      nlinarith
    exact (modelCapRoundedLowerFunctionInner_le_c_iff hk c ε r δ θ hθ hδ hδr hθr
      (data.χ.symm x)).mp hinner

theorem contMDiffOn_morseCapRoundedLowerUnround {m k : ℕ} (hk : k ≤ m + 1) (c ε r δ θ R₀ R₁ : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hε : 0 < ε) (hδ : 0 < δ) (hθ : 0 < θ) (hδr : δ < r ^ 2) (hθr : θ < r ^ 2)
    (hR0 : 0 ≤ R₀) (hR0lt1 : R₀ < R₁) (hR1R : R₁ ≤ data.R) (hR1R' : R₁ ≤ data.smoothRadius)
    (hbig : 2 * (r ^ 2 + 2 * ε + δ) ≤ R₀ ^ 2)
    (hRbig : r ^ 2 + 2 * ε + δ ≤ (data.R / 2) ^ 2) :
    ContMDiffOn I I (↑(⊤ : ℕ∞) : WithTop ℕ∞)
      (morseCapRoundedLowerUnround hk c ε r δ θ data)
      (morseCapRoundedLowerSublevel hk c ε r δ θ data) := by
  let CB : Set M := data.χ '' {y : MorseModel (m + 1) | morseNorm (m + 1) y ≤ data.R}
  let A : Set M := data.χ '' {y : MorseModel (m + 1) | morseNorm (m + 1) y < R₁}
  let U : Set M :=
    {z : M | z ∈ data.χ.target ∧ r ^ 2 + 2 * ε + δ < ‖negPart hk (data.χ.symm z)‖ ^ 2} ∪ CBᶜ
  have hcontNorm : Continuous (fun y : MorseModel (m + 1) => morseNorm (m + 1) y) := by
    dsimp [morseNorm]
    exact continuous_norm.comp (PiLp.continuous_toLp (p := (2 : ENNReal)) (β := fun _ : Fin (m + 1) => ℝ))
  have hR0ltR : R₀ < data.R := lt_of_lt_of_le hR0lt1 hR1R
  have hA_sub : A ⊆ data.χ '' Metric.ball (0 : MorseModel (m + 1)) data.smoothRadius := by
    intro x hx
    rcases hx with ⟨y, hy, hxy⟩
    refine ⟨y, Metric.mem_ball.mpr (by
      simpa [dist_zero_right, dist_eq_norm] using
        lt_of_le_of_lt (morseNorm_piNorm_le y) (lt_of_lt_of_le hy hR1R')), hxy⟩
  have hAsrc : {y : MorseModel (m + 1) | morseNorm (m + 1) y < R₁} ⊆ data.χ.source := by
    intro y hy
    exact data.closedBall_subset_source y (le_trans (le_of_lt hy) hR1R)
  have hAopen : IsOpen A := by
    dsimp [A]
    exact data.χ.isOpen_image_of_subset_source (isOpen_lt hcontNorm continuous_const) hAsrc
  have hfar_open : IsOpen {z : M | z ∈ data.χ.target ∧
      r ^ 2 + 2 * ε + δ < ‖negPart hk (data.χ.symm z)‖ ^ 2} := by
    rw [isOpen_iff_mem_nhds]
    intro z hz
    rcases hz with ⟨hztgt, hzneg⟩
    have hcontSymm : ContinuousAt data.χ.symm z := by
      exact (data.χ.continuousOn_invFun z hztgt).continuousAt
        (IsOpen.mem_nhds data.χ.open_target hztgt)
    have hcontNeg : Continuous (fun y : MorseModel (m + 1) => ‖negPart hk y‖ ^ 2) :=
      (continuous_norm.comp (continuous_negPart hk)).pow 2
    have hcomp : ContinuousAt (fun w : M => ‖negPart hk (data.χ.symm w)‖ ^ 2) z :=
      hcontNeg.continuousAt.comp hcontSymm
    have hpre : (fun w : M => ‖negPart hk (data.χ.symm w)‖ ^ 2) ⁻¹'
        (Set.Ioi (r ^ 2 + 2 * ε + δ)) ∈ nhds z :=
      hcomp.preimage_mem_nhds (isOpen_Ioi.mem_nhds hzneg)
    simpa [Set.inter_def] using
      (Filter.inter_mem (IsOpen.mem_nhds data.χ.open_target hztgt) hpre)
  have hUopen : IsOpen U := by
    dsimp [U]
    exact hfar_open.union (isOpen_compl_iff.mpr (isClosed_morseChartClosedBallImage hk c data))
  have hχsymmOnA : ContMDiffOn I 𝓘(ℝ, MorseModel (m + 1)) (↑(⊤ : ℕ∞) : WithTop ℕ∞)
      data.χ.symm A := data.symm_contMDiffOn.mono hA_sub
  have hχOnA : ContMDiffOn 𝓘(ℝ, MorseModel (m + 1)) I (↑(⊤ : ℕ∞) : WithTop ℕ∞) data.χ
      {y : MorseModel (m + 1) | morseNorm (m + 1) y < R₁} :=
    data.contMDiffOn.mono (by
      intro y hy
      exact Metric.mem_ball.mpr (by
        simpa [dist_zero_right, dist_eq_norm] using
          lt_of_le_of_lt (morseNorm_piNorm_le y) (lt_of_lt_of_le hy hR1R')))
  intro x hx
  by_cases hA : x ∈ A
  · have hAt : ContMDiffAt I I (↑(⊤ : ℕ∞) : WithTop ℕ∞)
        (morseCapRoundedLowerUnround hk c ε r δ θ data) x := by
      have hχsymmAt : ContMDiffAt I 𝓘(ℝ, MorseModel (m + 1)) (↑(⊤ : ℕ∞) : WithTop ℕ∞)
          data.χ.symm x := hχsymmOnA.contMDiffAt (hAopen.mem_nhds hA)
      have hmodelAt : ContMDiffAt 𝓘(ℝ, MorseModel (m + 1)) 𝓘(ℝ, MorseModel (m + 1))
          (↑(⊤ : ℕ∞) : WithTop ℕ∞) (modelLowerRoundMapUnround hk ε r δ θ) (data.χ.symm x) :=
        (contMDiff_modelLowerRoundMapUnround hk ε r δ θ hθ hδ hδr hθr).contMDiffAt
      have hχAt : ContMDiffAt 𝓘(ℝ, MorseModel (m + 1)) I (↑(⊤ : ℕ∞) : WithTop ℕ∞) data.χ
          (modelLowerRoundMapUnround hk ε r δ θ (data.χ.symm x)) := by
        rcases hA with ⟨y, hy, hxy⟩
        have hsrc0 : y ∈ data.χ.source := data.closedBall_subset_source y (le_trans (le_of_lt hy) hR1R)
        have hsymm : data.χ.symm x = y := by
          rw [← hxy]
          exact data.χ.left_inv hsrc0
        have hxCB : x ∈ CB := by
          dsimp [CB]
          exact ⟨y, le_trans (le_of_lt hy) hR1R, hxy⟩
        have hy_image := chartSymm_mem_lowerRound_image_of_mem_capRounded_closedBall hk c ε r δ θ R₀
          data hε hδ hθ hδr hθr hR0 hR0ltR hbig hRbig hx hxCB
        have hlemax := modelLowerRoundMapUnround_morseNorm_le_max hk c ε r δ θ R₀ (le_of_lt hε) hθ hδ
          hδr hθr hR0 hbig hy_image
        rw [hsymm] at hlemax
        have hnorm : morseNorm (m + 1) (modelLowerRoundMapUnround hk ε r δ θ y) < R₁ := by
          have hmaxlt : max R₀ (morseNorm (m + 1) y) < R₁ := max_lt hR0lt1 hy
          exact lt_of_le_of_lt hlemax hmaxlt
        rw [hsymm]
        exact hχOnA.contMDiffAt ((isOpen_lt hcontNorm continuous_const).mem_nhds hnorm)
      have hcomp : ContMDiffAt I I (↑(⊤ : ℕ∞) : WithTop ℕ∞)
          (fun z : M => data.χ (modelLowerRoundMapUnround hk ε r δ θ (data.χ.symm z))) x :=
        hχAt.comp x (hmodelAt.comp x hχsymmAt)
      exact hcomp.congr_of_eventuallyEq (Filter.eventually_of_mem (hAopen.mem_nhds hA) (fun z hz => by
        dsimp [morseCapRoundedLowerUnround]
        rw [ite_eq_left (by
          dsimp [morseChartBallImage]
          rcases hz with ⟨y, hy, hxy⟩
          exact ⟨y, lt_of_lt_of_le hy hR1R, hxy⟩)]))
    exact hAt.contMDiffWithinAt
  · have hxU : x ∈ U := by
      dsimp [U]
      by_cases hCB : x ∈ CB
      · left
        have hCB_keep : x ∈ CB := hCB
        rcases hCB with ⟨y, hy, hxy⟩
        change morseNorm (m + 1) y ≤ data.R at hy
        have hsrc0 : y ∈ data.χ.source := data.closedBall_subset_source y hy
        have hsymm : data.χ.symm x = y := by
          rw [← hxy]
          exact data.χ.left_inv hsrc0
        have hnotA : x ∉ A := hA
        have hnorm_ge : R₁ ≤ morseNorm (m + 1) y := by
          by_contra h
          exact hnotA (by dsimp [A]; exact ⟨y, lt_of_not_ge h, hxy⟩)
        have hnegl_gt : r ^ 2 + 2 * ε + δ < ‖negPart hk y‖ ^ 2 := by
          have hy_image := chartSymm_mem_lowerRound_image_of_mem_capRounded_closedBall hk c ε r δ θ R₀
            data hε hδ hθ hδr hθr hR0 hR0ltR hbig hRbig hx hCB_keep
          have hy_image' : y ∈ modelLowerRoundMap hk ε r δ θ '' (sublevel (morseNormalForm hk c) (c - ε)) := by
            simpa [hsymm] using hy_image
          by_contra hneg
          have hneg_le : ‖negPart hk y‖ ^ 2 ≤ r ^ 2 + 2 * ε + δ := le_of_not_gt hneg
          have hnorm_le := modelLowerRoundMap_image_norm_sq_le_of_negPart_le hk c ε r δ θ
            (le_of_lt hε) hδ hθ hδr hy_image' hneg_le
          have hR0sq : R₀ ^ 2 < R₁ ^ 2 := by
            exact sq_lt_sq.mpr (by
              rw [abs_of_nonneg hR0, abs_of_nonneg (le_trans hR0 hR0lt1.le)]
              exact hR0lt1)
          have hnorm_ge_sq : R₁ ^ 2 ≤ morseNorm (m + 1) y ^ 2 := by
            have hnon : 0 ≤ morseNorm (m + 1) y := norm_nonneg _
            have hR1' : 0 ≤ R₁ := le_trans hR0 hR0lt1.le
            exact sq_le_sq.mpr (by
              rw [abs_of_nonneg hR1', abs_of_nonneg hnon]
              exact hnorm_ge)
          nlinarith only [hnorm_le, hbig, hR0sq, hnorm_ge_sq]
        constructor
        · rw [← hxy]
          exact data.χ.map_source hsrc0
        · rw [hsymm]
          exact hnegl_gt
      · right
        exact hCB
    have hAt : ContMDiffAt I I (↑(⊤ : ℕ∞) : WithTop ℕ∞)
        (morseCapRoundedLowerUnround hk c ε r δ θ data) x := by
      refine (contMDiffAt_id (I := I) (M := M) (n := (↑(⊤ : ℕ∞) : WithTop ℕ∞)) (x := x)).congr_of_eventuallyEq ?_
      refine Filter.eventually_of_mem (hUopen.mem_nhds hxU) ?_
      intro z hz
      dsimp [U] at hz
      rcases hz with hz | hz
      · exact morseCapRoundedLowerUnround_eq_self_of_negPart_gt hk c ε r δ θ data hθ hδ hz.1 hz.2
      · exact morseCapRoundedLowerUnround_eq_self_of_not_mem_CB hk c ε r δ θ data hz
    exact hAt.contMDiffWithinAt

theorem continuousOn_morseCapRoundedLowerUnround {m k : ℕ} (hk : k ≤ m + 1) (c ε r δ θ R₀ : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hε : 0 < ε) (hδ : 0 < δ) (hθ : 0 < θ) (hδr : δ < r ^ 2) (hθr : θ < r ^ 2)
    (hR0 : 0 ≤ R₀) (hR0lt : R₀ < data.R)
    (hbig : 2 * (r ^ 2 + 2 * ε + δ) ≤ R₀ ^ 2)
    (hRbig : r ^ 2 + 2 * ε + δ ≤ (data.R / 2) ^ 2)
    (hcont : Continuous f) :
    ContinuousOn (morseCapRoundedLowerUnround hk c ε r δ θ data)
      (morseCapRoundedLowerSublevel hk c ε r δ θ data) := by
  let CB : Set M := data.χ '' {y : MorseModel (m + 1) | morseNorm (m + 1) y ≤ data.R}
  have hCBclosed : IsClosed CB := by
    dsimp [CB]
    exact isClosed_morseChartClosedBallImage hk c data
  have hsubclosed : IsClosed (morseCapRoundedLowerSublevel hk c ε r δ θ data) :=
    isClosed_morseCapRoundedLowerSublevel hk c ε r δ θ data hθ hδ hδr hθr hcont
  have hballopen : IsOpen (morseChartBallImage hk c data) :=
    isOpen_chiBallImage data.χ data.R (fun y hy => data.closedBall_subset_source y (le_of_lt hy))
  have hballcompl_closed : IsClosed (morseChartBallImage hk c data)ᶜ :=
    isClosed_compl_iff.mpr hballopen
  have h1 : ContinuousOn (morseCapRoundedLowerUnround hk c ε r δ θ data)
      (morseCapRoundedLowerSublevel hk c ε r δ θ data ∩ CB) := by
    have hχsymm : ContinuousOn data.χ.symm data.χ.target := data.χ.continuousOn_invFun
    have hχ : ContinuousOn data.χ data.χ.source := data.χ.continuousOn_toFun
    have hmodel : ContinuousOn (modelLowerRoundMapUnround hk ε r δ θ) Set.univ :=
      (contDiff_modelLowerRoundMapUnround hk ε r δ θ hθ hδ hδr hθr).continuous.continuousOn
    have h1a : ContinuousOn (fun x : M => modelLowerRoundMapUnround hk ε r δ θ (data.χ.symm x))
        (morseCapRoundedLowerSublevel hk c ε r δ θ data ∩ CB) := by
      refine hmodel.comp (hχsymm.mono ?_) ?_
      · intro x hx
        rcases hx.2 with ⟨y, hy, hxy⟩
        have hsrc0 : y ∈ data.χ.source := data.closedBall_subset_source y hy
        rw [← hxy]
        exact data.χ.map_source hsrc0
      · intro x hx
        trivial
    have h1b : ContinuousOn (fun x : M => data.χ (modelLowerRoundMapUnround hk ε r δ θ (data.χ.symm x)))
        (morseCapRoundedLowerSublevel hk c ε r δ θ data ∩ CB) := by
      refine hχ.comp h1a ?_
      intro x hx
      change modelLowerRoundMapUnround hk ε r δ θ (data.χ.symm x) ∈ data.χ.source
      rcases hx.2 with ⟨y, hy, hxy⟩
      have hsrc0 : y ∈ data.χ.source := data.closedBall_subset_source y hy
      have hsymm : data.χ.symm x = y := by
        rw [← hxy]
        exact data.χ.left_inv hsrc0
      have hy_image := chartSymm_mem_lowerRound_image_of_mem_capRounded_closedBall hk c ε r δ θ R₀
        data hε hδ hθ hδr hθr hR0 hR0lt hbig hRbig hx.1 hx.2
      have hlemax := modelLowerRoundMapUnround_morseNorm_le_max hk c ε r δ θ R₀ (le_of_lt hε) hθ hδ
        hδr hθr hR0 hbig hy_image
      rw [hsymm] at hlemax
      have hnorm : morseNorm (m + 1) (modelLowerRoundMapUnround hk ε r δ θ y) ≤ data.R := by
        have hmaxle : max R₀ (morseNorm (m + 1) y) ≤ data.R := max_le (le_of_lt hR0lt) hy
        exact le_trans hlemax hmaxle
      rw [hsymm]
      exact data.closedBall_subset_source (modelLowerRoundMapUnround hk ε r δ θ y) hnorm
    exact h1b.congr (s := morseCapRoundedLowerSublevel hk c ε r δ θ data ∩ CB)
      (g := morseCapRoundedLowerUnround hk c ε r δ θ data) (by
        intro x hx
        by_cases hball : x ∈ morseChartBallImage hk c data
        · dsimp [morseCapRoundedLowerUnround]
          rw [ite_eq_left hball]
        · dsimp [morseCapRoundedLowerUnround]
          rw [ite_eq_right hball]
          rcases hx.2 with ⟨y, hy, hxy⟩
          have hsrc0 : y ∈ data.χ.source := data.closedBall_subset_source y hy
          have hsymm : data.χ.symm x = y := by
            rw [← hxy]
            exact data.χ.left_inv hsrc0
          have hy_image := chartSymm_mem_lowerRound_image_of_mem_capRounded_closedBall hk c ε r δ θ R₀
            data hε hδ hθ hδr hθr hR0 hR0lt hbig hRbig hx.1 hx.2
          have ht_ge : r ^ 2 + 2 * ε + δ ≤ ‖negPart hk y‖ ^ 2 := by
            by_contra h
            have ht_lt : ‖negPart hk y‖ ^ 2 < r ^ 2 + 2 * ε + δ := lt_of_not_ge h
            have ht_le_x : ‖negPart hk (data.χ.symm x)‖ ^ 2 ≤ r ^ 2 + 2 * ε + δ := by
              rw [hsymm]
              exact le_of_lt ht_lt
            have hnorm_le := modelLowerRoundMap_image_norm_sq_le_of_negPart_le hk c ε r δ θ
              (le_of_lt hε) hδ hθ hδr hy_image ht_le_x
            rw [hsymm] at hnorm_le
            have hnotball_y : y ∉ {z : MorseModel (m + 1) | morseNorm (m + 1) z < data.R} := by
              intro hylt
              exact hball ⟨y, hylt, hxy⟩
            have hnorm_eq : morseNorm (m + 1) y = data.R := le_antisymm hy (le_of_not_gt hnotball_y)
            have hsq : morseNorm (m + 1) y ^ 2 = data.R ^ 2 := by rw [hnorm_eq]
            have hR0sq : R₀ ^ 2 < data.R ^ 2 := by
              exact sq_lt_sq.mpr (by
                rw [abs_of_nonneg hR0, abs_of_nonneg (le_of_lt data.radius_pos)]
                exact hR0lt)
            nlinarith only [hnorm_le, hbig, hsq, hR0sq]
          have hself : modelLowerRoundMapUnround hk ε r δ θ y = y :=
            modelLowerRoundMapUnround_eq_self_of_ge hk ε r δ θ hθ hδ ht_ge
          rw [hsymm, hself]
          exact hxy.symm)
  have h2 : ContinuousOn (morseCapRoundedLowerUnround hk c ε r δ θ data)
      (morseCapRoundedLowerSublevel hk c ε r δ θ data ∩ (morseChartBallImage hk c data)ᶜ) := by
    refine continuousOn_id.congr
      (s := morseCapRoundedLowerSublevel hk c ε r δ θ data ∩ (morseChartBallImage hk c data)ᶜ)
      (g := morseCapRoundedLowerUnround hk c ε r δ θ data) ?_
    intro x hx
    dsimp [morseCapRoundedLowerUnround]
    rw [ite_eq_right hx.2]
  have hunion := h1.union_of_isClosed h2 (hsubclosed.inter hCBclosed)
    (hsubclosed.inter hballcompl_closed)
  exact hunion.mono (by
    intro x hx
    by_cases h : x ∈ CB
    · exact Or.inl ⟨hx, h⟩
    · exact Or.inr ⟨hx, by
        intro hball
        rcases hball with ⟨y, hy, hxy⟩
        change morseNorm (m + 1) y < data.R at hy
        exact h ⟨y, le_of_lt hy, hxy⟩⟩)

noncomputable def morseCapRoundedLowerRoundingHomeo {m k : ℕ} (hk : k ≤ m + 1)
    (c ε r δ θ R₀ : ℝ) {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace H M] {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hε : 0 < ε) (hδ : 0 < δ) (hθ : 0 < θ) (hδr : δ < r ^ 2) (hθr : θ < r ^ 2)
    (hR0 : 0 ≤ R₀) (hR0lt : R₀ < data.R)
    (hbig : 2 * (r ^ 2 + 2 * ε + δ) ≤ R₀ ^ 2)
    (hRbig : r ^ 2 + 2 * ε + δ ≤ (data.R / 2) ^ 2)
    (hcont : Continuous f) :
    SublevelSpace f (c - ε) ≃ₜ
      {x : M // x ∈ morseCapRoundedLowerSublevel hk c ε r δ θ data} where
  toFun := fun x => ⟨morseCapRoundedLowerRound hk c ε r δ θ data x.1,
    morseCapRoundedLowerRound_mem_capRounded hk c ε r δ θ R₀ data hε hδ hθ hδr hθr hR0 hR0lt hbig x.2⟩
  invFun := fun x => ⟨morseCapRoundedLowerUnround hk c ε r δ θ data x.1,
    morseCapRoundedLowerUnround_mem_lowerSublevel hk c ε r δ θ R₀ data hε hδ hθ hδr hθr hR0 hR0lt hbig hRbig x.2⟩
  left_inv := by
    intro x
    apply Subtype.ext
    exact morseCapRoundedLowerUnround_round hk c ε r δ θ R₀ data hε hδ hθ hδr hθr hR0 hR0lt hbig x.2
  right_inv := by
    intro x
    apply Subtype.ext
    exact morseCapRoundedLowerRound_unround hk c ε r δ θ R₀ data hε hδ hθ hδr hθr hR0 hR0lt hbig hRbig x.2
  continuous_toFun := by
    have hrest : Continuous (fun x : SublevelSpace f (c - ε) =>
        morseCapRoundedLowerRound hk c ε r δ θ data x.1) :=
      continuousOn_iff_continuous_domRestrict.mp
        (continuousOn_morseCapRoundedLowerRound hk c ε r δ θ R₀ data hε hδ hθ hδr hθr hR0 hR0lt hbig hRbig hcont)
    exact Continuous.subtype_mk hrest (fun x =>
      morseCapRoundedLowerRound_mem_capRounded hk c ε r δ θ R₀ data hε hδ hθ hδr hθr hR0 hR0lt hbig x.2)
  continuous_invFun := by
    have hrest : Continuous
        (fun x : {x : M // x ∈ morseCapRoundedLowerSublevel hk c ε r δ θ data} =>
          morseCapRoundedLowerUnround hk c ε r δ θ data x.1) :=
      continuousOn_iff_continuous_domRestrict.mp
        (continuousOn_morseCapRoundedLowerUnround hk c ε r δ θ R₀ data hε hδ hθ hδr hθr hR0 hR0lt hbig hRbig hcont)
    exact Continuous.subtype_mk hrest (fun x =>
      morseCapRoundedLowerUnround_mem_lowerSublevel hk c ε r δ θ R₀ data hε hδ hθ hδr hθr hR0 hR0lt hbig hRbig x.2)

theorem morseCapRoundedLowerRound_attaching_eq {m k : ℕ} (hk : k ≤ m + 1) (c ε r δ θ : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hε : 0 < ε) (hεr : Real.sqrt (2 * ε + 2 * r ^ 2) ≤ data.R)
    (hεr' : Real.sqrt (2 * ε + 2 * r ^ 2) < data.R / 2)
    (a : AttachingRegion k (m + 1 - k)) :
    morseCapRoundedLowerRound hk c ε r δ θ data
        (morseAttachingEmbedding hk c ε r data hε hεr a).1 =
      handleRoundAttachingEmbedding hk c ε r δ θ data a := by
  have hnorm : morseNorm (m + 1) (cocoreModelPoint hk ε r a) ≤ Real.sqrt (2 * ε + 2 * r ^ 2) :=
    cocoreModelPoint_norm_le hk ε r (le_of_lt hε) a
  have hball : data.χ (cocoreModelPoint hk ε r a) ∈ morseChartBallImage hk c data := by
    dsimp [morseChartBallImage]
    refine ⟨cocoreModelPoint hk ε r a, ?_, rfl⟩
    exact lt_of_le_of_lt hnorm (lt_trans hεr' (by nlinarith only [data.radius_pos] : data.R / 2 < data.R))
  dsimp [morseAttachingEmbedding, cocoreAttachingEmbedding]
  dsimp [morseCapRoundedLowerRound, handleRoundAttachingEmbedding]
  rw [ite_eq_left hball]
  congr 1
  have hsrc : cocoreModelPoint hk ε r a ∈ data.χ.source :=
    data.closedBall_subset_source (cocoreModelPoint hk ε r a) (le_trans hnorm hεr)
  rw [data.χ.left_inv hsrc]

noncomputable def morseHandleRoundAdjunctionHomeoCapRounded {m k : ℕ} (hk : k ≤ m + 1)
    (c ε r δ θ R₀ : ℝ) {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace H M] {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hε : 0 < ε) (hδ : 0 < δ) (hθ : 0 < θ) (hδr : δ < r ^ 2) (hθr : θ < r ^ 2) (hr : 0 < r)
    (hεr : Real.sqrt (2 * ε + 2 * r ^ 2) ≤ data.R)
    (hεr' : Real.sqrt (2 * ε + 2 * r ^ 2) < data.R / 2)
    (hR0 : 0 ≤ R₀) (hR0lt : R₀ < data.R)
    (hbig : 2 * (r ^ 2 + 2 * ε + δ) ≤ R₀ ^ 2)
    (hRbig : r ^ 2 + 2 * ε + δ ≤ (data.R / 2) ^ 2)
    (hcont : Continuous f) :
    Handle.AdjunctionSpace k (m + 1 - k)
        (morseAttachingEmbedding hk c ε r data hε hεr) ≃ₜ
      {x : M // x ∈ morseCapRoundedLowerSublevel hk c ε r δ θ data ∪
        Set.range (handleRoundEmbedding hk c ε r δ θ data)} :=
  (Handle.adjunctionCongr
    (φ := morseAttachingEmbedding hk c ε r data hε hεr)
    (φ' := handleRoundAttachingEmbeddingCapSubtype hk c ε r δ θ data hε hδ hθ hδr hθr hεr')
    (h := morseCapRoundedLowerRoundingHomeo hk c ε r δ θ R₀ data hε hδ hθ hδr hθr hR0 hR0lt hbig hRbig hcont)
    (hφ := by
      intro a
      apply Subtype.ext
      change morseCapRoundedLowerRound hk c ε r δ θ data
          (morseAttachingEmbedding hk c ε r data hε hεr a).1 =
        handleRoundAttachingEmbedding hk c ε r δ θ data a
      exact morseCapRoundedLowerRound_attaching_eq hk c ε r δ θ data hε hεr hεr' a)).trans
    (morseHandleRoundAdjunctionHomeoUnion hk c ε r δ θ data hε hδ hθ hδr hθr hr hεr hεr' hcont)

theorem morseHandleRoundAdjunctionHomeoCapRounded_comm {m k : ℕ} (hk : k ≤ m + 1)
    (c ε r δ θ R₀ : ℝ) {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace H M] {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hε : 0 < ε) (hδ : 0 < δ) (hθ : 0 < θ) (hδr : δ < r ^ 2) (hθr : θ < r ^ 2) (hr : 0 < r)
    (hεr : Real.sqrt (2 * ε + 2 * r ^ 2) ≤ data.R)
    (hεr' : Real.sqrt (2 * ε + 2 * r ^ 2) < data.R / 2)
    (hR0 : 0 ≤ R₀) (hR0lt : R₀ < data.R)
    (hbig : 2 * (r ^ 2 + 2 * ε + δ) ≤ R₀ ^ 2)
    (hRbig : r ^ 2 + 2 * ε + δ ≤ (data.R / 2) ^ 2)
    (hcont : Continuous f)
    (z : Handle.AdjunctionSpace k (m + 1 - k)
      (morseAttachingEmbedding hk c ε r data hε hεr)) :
    (morseHandleRoundAdjunctionHomeoUnion hk c ε r δ θ data hε hδ hθ hδr hθr hr hεr hεr' hcont).toFun
        ((Handle.adjunctionCongr
          (φ := morseAttachingEmbedding hk c ε r data hε hεr)
          (φ' := handleRoundAttachingEmbeddingCapSubtype hk c ε r δ θ data hε hδ hθ hδr hθr hεr')
          (h := morseCapRoundedLowerRoundingHomeo hk c ε r δ θ R₀ data hε hδ hθ hδr hθr hR0 hR0lt hbig hRbig hcont)
          (hφ := by
            intro a
            apply Subtype.ext
            change morseCapRoundedLowerRound hk c ε r δ θ data
                (morseAttachingEmbedding hk c ε r data hε hεr a).1 =
              handleRoundAttachingEmbedding hk c ε r δ θ data a
            exact morseCapRoundedLowerRound_attaching_eq hk c ε r δ θ data hε hεr hεr' a)).toFun z) =
    (morseHandleRoundAdjunctionHomeoCapRounded hk c ε r δ θ R₀ data hε hδ hθ hδr hθr hr hεr hεr'
        hR0 hR0lt hbig hRbig hcont).toFun z := by
  dsimp [morseHandleRoundAdjunctionHomeoCapRounded]

theorem morseHandleRoundAdjunctionHomeoCapRounded_lower {m k : ℕ} (hk : k ≤ m + 1)
    (c ε r δ θ R₀ : ℝ) {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M]
    [T2Space M] [ChartedSpace H M] {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hε : 0 < ε) (hδ : 0 < δ) (hθ : 0 < θ) (hδr : δ < r ^ 2) (hθr : θ < r ^ 2) (hr : 0 < r)
    (hεr : Real.sqrt (2 * ε + 2 * r ^ 2) ≤ data.R)
    (hεr' : Real.sqrt (2 * ε + 2 * r ^ 2) < data.R / 2)
    (hR0 : 0 ≤ R₀) (hR0lt : R₀ < data.R)
    (hbig : 2 * (r ^ 2 + 2 * ε + δ) ≤ R₀ ^ 2)
    (hRbig : r ^ 2 + 2 * ε + δ ≤ (data.R / 2) ^ 2)
    (hcont : Continuous f)
    (x : SublevelSpace f (c - ε)) :
    (morseHandleRoundAdjunctionHomeoCapRounded hk c ε r δ θ R₀ data hε hδ hθ hδr hθr hr hεr hεr'
      hR0 hR0lt hbig hRbig hcont
      (Handle.lower (morseAttachingEmbedding hk c ε r data hε hεr) x)).1 =
      morseCapRoundedLowerRound hk c ε r δ θ data x.1 := by
  dsimp [morseHandleRoundAdjunctionHomeoCapRounded]
  rw [Handle.adjunctionCongr_lower]
  rw [morseHandleRoundAdjunctionHomeoUnion_lower]
  rfl

theorem morseHandleRoundAdjunctionHomeoCapRounded_cell {m k : ℕ} (hk : k ≤ m + 1)
    (c ε r δ θ R₀ : ℝ) {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M]
    [T2Space M] [ChartedSpace H M] {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hε : 0 < ε) (hδ : 0 < δ) (hθ : 0 < θ) (hδr : δ < r ^ 2) (hθr : θ < r ^ 2) (hr : 0 < r)
    (hεr : Real.sqrt (2 * ε + 2 * r ^ 2) ≤ data.R)
    (hεr' : Real.sqrt (2 * ε + 2 * r ^ 2) < data.R / 2)
    (hR0 : 0 ≤ R₀) (hR0lt : R₀ < data.R)
    (hbig : 2 * (r ^ 2 + 2 * ε + δ) ≤ R₀ ^ 2)
    (hRbig : r ^ 2 + 2 * ε + δ ≤ (data.R / 2) ^ 2)
    (hcont : Continuous f)
    (d : StandardHandle k (m + 1 - k)) :
    (morseHandleRoundAdjunctionHomeoCapRounded hk c ε r δ θ R₀ data hε hδ hθ hδr hθr hr hεr hεr'
      hR0 hR0lt hbig hRbig hcont
      (Handle.cell (morseAttachingEmbedding hk c ε r data hε hεr) d)).1 =
      handleRoundEmbedding hk c ε r δ θ data d := by
  dsimp [morseHandleRoundAdjunctionHomeoCapRounded]
  rw [Handle.adjunctionCongr_cell]
  rw [morseHandleRoundAdjunctionHomeoUnion_cell]

/-! ## Rounding the sharp union in the chart -/

theorem morseSharpUnionRound_eq_self_of_not_mem_halfBall {m k : ℕ} (hk : k ≤ m + 1) (c ε r δ : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hε : 0 < ε) (hδ0 : 0 < δ)
    (hεr' : Real.sqrt (2 * ε + 2 * r ^ 2) < data.R / 2)
    (hbig : r ^ 2 + ε + δ ≤ data.R ^ 2 / 8)
    {x : M} (hx : x ∈ sublevel f (c - ε) ∪ Set.range (handleEmbedding hk c ε r data))
    (hxball : x ∉ morseChartCoreBallImage hk c data) :
    morseSharpUnionRound hk c ε r δ data x = x := by
  by_cases hb : x ∈ morseChartBallImage hk c data
  · have hxlow : x ∈ sublevel f (c - ε) := by
      rcases hx with hf | hh
      · exact hf
      · exact False.elim (hxball (range_handleEmbedding_subset_ballImage hk c ε r data hε hεr' hh))
    dsimp [morseChartBallImage] at hb
    rcases hb with ⟨y, hy, hxy⟩
    have hsrc0 : y ∈ data.χ.source := data.closedBall_subset_source y (le_of_lt hy)
    have hsymm : data.χ.symm x = y := by
      rw [← hxy]
      exact data.χ.left_inv hsrc0
    have hneg : r ^ 2 + 2 * ε + δ ≤ ‖negPart hk y‖ ^ 2 :=
      negPart_norm_sq_ge_of_lower_bound hk c ε r δ data hbig hxlow hxy
        (le_of_lt hy) (by
          have hnot : ¬ ‖negPart hk (data.χ.symm x)‖ < data.R / 2 := by
            intro hlt
            exact hxball ⟨chartSymm_mem_target_of_mem_ballImage hk c data (by
              exact ⟨y, hy, hxy⟩), hlt⟩
          have hge : data.R / 2 ≤ ‖negPart hk (data.χ.symm x)‖ := by nlinarith only [hnot]
          rw [hsymm] at hge
          exact hge)
    have hmap : modelSharpUnionRound hk ε r δ (data.χ.symm x) = data.χ.symm x := by
      rw [hsymm]
      exact modelSharpUnionRound_eq_self_of_negPart_large hk ε r δ hδ0 hneg
    calc
      morseSharpUnionRound hk c ε r δ data x = data.χ (modelSharpUnionRound hk ε r δ (data.χ.symm x)) := by
        dsimp [morseSharpUnionRound]
        rw [ite_eq_left (by exact ⟨y, hy, hxy⟩)]
      _ = data.χ (data.χ.symm x) := by rw [hmap]
      _ = x := by
        rw [← hxy]
        exact data.χ.right_inv (data.χ.map_source hsrc0)
  · dsimp [morseSharpUnionRound]
    rw [ite_eq_right hb]

theorem morseSharpUnionRound_mem_rounded {m k : ℕ} (hk : k ≤ m + 1) (c ε r δ : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hε : 0 < ε) (hδ0 : 0 < δ) (hδr : δ < r ^ 2)
    (hεr' : Real.sqrt (2 * ε + 2 * r ^ 2) < data.R / 2)
    (hbig : r ^ 2 + ε + δ ≤ data.R ^ 2 / 8)
    {x : M} (hx : x ∈ sublevel f (c - ε) ∪ Set.range (handleEmbedding hk c ε r data)) :
    morseSharpUnionRound hk c ε r δ data x ∈ morseRoundedAttachment hk c ε r δ data := by
  by_cases hb : x ∈ morseChartBallImage hk c data
  · by_cases hb2 : x ∈ morseChartCoreBallImage hk c data
    · left
      refine ⟨modelSharpUnionRound hk ε r δ (data.χ.symm x), ?_, ?_⟩
      · constructor
        · exact modelSharpUnionRound_mem_attached hk c ε r δ hδ0 hδr
            (chartSymm_mem_sharpUnion_model hk c ε r data hε hεr' hb hx)
        · dsimp [morseChartCoreBallImage] at hb2
          change ‖negPart hk (modelSharpUnionRound hk ε r δ (data.χ.symm x))‖ < data.R / 2
          rw [modelSharpUnionRound_negPart]
          exact hb2.2
      · dsimp [morseSharpUnionRound]
        rw [ite_eq_left hb]
    · right
      have hxlow : x ∈ sublevel f (c - ε) := by
        rcases hx with hf | hh
        · exact hf
        · exact False.elim (hb2 (range_handleEmbedding_subset_ballImage hk c ε r data hε hεr' hh))
      have hfix : morseSharpUnionRound hk c ε r δ data x = x :=
        morseSharpUnionRound_eq_self_of_not_mem_halfBall hk c ε r δ data hε hδ0 hεr' hbig hx hb2
      constructor
      · rw [hfix]
        exact hxlow
      · rw [hfix]
        intro hx
        exact hb2 hx.1
  · right
    constructor
    · dsimp [morseSharpUnionRound]
      rw [ite_eq_right hb]
      have hnot : x ∉ Set.range (handleEmbedding hk c ε r data) := by
        intro hh
        exact hb (by
          rcases hh with ⟨d, hd⟩
          rw [← hd]
          dsimp [morseChartBallImage, handleEmbedding]
          refine ⟨modelHandleMap hk ε r d, ?_, rfl⟩
          have hle : morseNorm (m + 1) (modelHandleMap hk ε r d) ≤ Real.sqrt (2 * ε + 2 * r ^ 2) :=
            modelHandleMap_norm_le hk ε r (le_of_lt hε) d
          exact lt_of_le_of_lt hle (lt_trans hεr' (by nlinarith only [data.radius_pos] : data.R / 2 < data.R)))
      rcases hx with hf | hh
      · exact hf
      · exact False.elim (hnot hh)
    · dsimp [morseSharpUnionRound]
      rw [ite_eq_right hb]
      intro hx
      exact hb hx.2

theorem chart_mem_sharpUnion_ambient {m k : ℕ} (hk : k ≤ m + 1) (c ε r : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hε : 0 < ε) (hr : 0 < r)
    {y : MorseModel (m + 1)}
    (hy : y ∈ (sublevel (morseNormalForm hk c) (c - ε) : Set (MorseModel (m + 1))) ∪ modelHandle hk ε r)
    (hnorm : morseNorm (m + 1) y ≤ data.R) :
    data.χ y ∈ sublevel f (c - ε) ∪ Set.range (handleEmbedding hk c ε r data) := by
  rcases hy with hy | hy
  · left
    change f (data.χ y) ≤ c - ε
    rw [data.normalForm_on y hnorm]
    exact (by simpa [sublevel] using hy : morseNormalForm hk c y ≤ c - ε)
  · right
    have hrange : y ∈ Set.range (modelHandleMap hk ε r) := by
      simpa [← modelHandleMap_range hk ε r hε hr] using hy
    rcases hrange with ⟨d, hd⟩
    refine ⟨d, ?_⟩
    rw [← hd]
    rfl

theorem morseSharpUnionUnround_mem_sharpUnion {m k : ℕ} (hk : k ≤ m + 1) (c ε r δ : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hε : 0 < ε) (hδ0 : 0 < δ) (hδr : δ < r ^ 2) (hr : 0 < r)
    (hεr' : Real.sqrt (2 * ε + 2 * r ^ 2) < data.R / 2)
    {x : M} (hx : x ∈ morseRoundedAttachment hk c ε r δ data) :
    morseSharpUnionUnround hk c ε r δ data x ∈
      sublevel f (c - ε) ∪ Set.range (handleEmbedding hk c ε r data) := by
  by_cases hb : x ∈ morseChartCoreBallImage hk c data ∩ morseChartBallImage hk c data
  · rcases hx with hx' | hx'
    · rcases hx' with ⟨y, hy, hxy⟩
      have hyU : modelSharpUnionUnround hk ε r δ y ∈
          (sublevel (morseNormalForm hk c) (c - ε) : Set (MorseModel (m + 1))) ∪ modelHandle hk ε r :=
        modelSharpUnionUnround_mem_sharpUnion hk c ε r δ hδ0 hδr hy.1
      have hnorm_le : morseNorm (m + 1) (modelSharpUnionUnround hk ε r δ y) ≤ data.R := by
        have hsq := modelSharpUnionUnround_norm_sq_le hk ε r δ hδ0 hδr (ne_of_gt hr) hy.1
        have ht : ‖negPart hk y‖ ^ 2 < (data.R / 2) ^ 2 := by
          have habs : |‖negPart hk y‖| < |data.R / 2| := by
            rw [abs_of_nonneg (norm_nonneg (negPart hk y)),
              abs_of_nonneg (by nlinarith only [data.radius_pos] : 0 ≤ data.R / 2)]
            exact hy.2
          exact sq_lt_sq.mpr habs
        have hB : modelSharpUnionBound ε r (‖negPart hk y‖ ^ 2) ≤ (data.R / 2) ^ 2 := by
          change max (r ^ 2) (‖negPart hk y‖ ^ 2 - 2 * ε) ≤ (data.R / 2) ^ 2
          have hle1 : r ^ 2 ≤ (data.R / 2) ^ 2 := by
            have h1 : 2 * ε + 2 * r ^ 2 < (data.R / 2) ^ 2 := by
              have hsc : (Real.sqrt (2 * ε + 2 * r ^ 2)) ^ 2 < (data.R / 2) ^ 2 := by
                have habs : |Real.sqrt (2 * ε + 2 * r ^ 2)| < |data.R / 2| := by
                  rw [abs_of_nonneg (Real.sqrt_nonneg _)]
                  rw [abs_of_nonneg (div_nonneg (le_of_lt data.radius_pos) (by norm_num))]
                  exact hεr'
                exact sq_lt_sq.mpr habs
              simpa [Real.sq_sqrt (by positivity : 0 ≤ 2 * ε + 2 * r ^ 2)] using hsc
            nlinarith only [hε, h1]
          have hle2 : ‖negPart hk y‖ ^ 2 - 2 * ε ≤ (data.R / 2) ^ 2 := by
            nlinarith only [ht, hε]
          exact max_le hle1 hle2
        have hsum : ‖negPart hk y‖ ^ 2 + modelSharpUnionBound ε r (‖negPart hk y‖ ^ 2) ≤ data.R ^ 2 := by
          nlinarith only [ht, hB]
        have hsq' : morseNorm (m + 1) (modelSharpUnionUnround hk ε r δ y) ^ 2 ≤ data.R ^ 2 := by
          nlinarith only [hsq, hsum]
        have habs := sq_le_sq.mp hsq'
        rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (le_of_lt data.radius_pos)] at habs
      have hχ : data.χ (modelSharpUnionUnround hk ε r δ y) ∈
          sublevel f (c - ε) ∪ Set.range (handleEmbedding hk c ε r data) :=
        chart_mem_sharpUnion_ambient hk c ε r data hε hr hyU hnorm_le
      have hval : morseSharpUnionUnround hk c ε r δ data x = data.χ (modelSharpUnionUnround hk ε r δ y) := by
        dsimp [morseSharpUnionUnround]
        rw [ite_eq_left hb]
        congr 1
        rw [← hxy]
        have hsrc0 : y ∈ data.χ.source := data.closedBall_subset_source y (le_of_lt
          (morseNorm_lt_of_mem_attached_negPart_lt hk ε r δ data.R (le_of_lt hε) hδ0 hεr'
            data.radius_pos hy.1 hy.2))
        exact congrArg (modelSharpUnionUnround hk ε r δ) (data.χ.left_inv hsrc0)
      rw [hval]
      exact hχ
    · exact False.elim (hx'.2 hb)
  · have hx' : x ∈ sublevel f (c - ε) := by
      rcases hx with hx' | hx'
      · exact False.elim (hb (by
          rcases hx' with ⟨y, hy, hxy⟩
          have hyb : morseNorm (m + 1) y < data.R :=
            morseNorm_lt_of_mem_attached_negPart_lt hk ε r δ data.R (le_of_lt hε) hδ0 hεr'
              data.radius_pos hy.1 hy.2
          have hsrc0 : y ∈ data.χ.source := data.closedBall_subset_source y (le_of_lt hyb)
          constructor
          · constructor
            · rw [← hxy]
              exact data.χ.map_source hsrc0
            · rw [← hxy]
              rw [data.χ.left_inv hsrc0]
              exact hy.2
          · dsimp [morseChartBallImage]
            refine ⟨y, hyb, hxy⟩))
      · exact hx'.1
    have hval : morseSharpUnionUnround hk c ε r δ data x = x := by
      dsimp [morseSharpUnionUnround]
      rw [ite_eq_right hb]
    rw [hval]
    exact Or.inl hx'

theorem morseSharpUnionUnround_round {m k : ℕ} (hk : k ≤ m + 1) (c ε r δ : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hε : 0 < ε) (hδ0 : 0 < δ) (hδr : δ < r ^ 2)
    (hεr' : Real.sqrt (2 * ε + 2 * r ^ 2) < data.R / 2)
    (hbig : r ^ 2 + ε + δ ≤ data.R ^ 2 / 8)
    {x : M} (hx : x ∈ sublevel f (c - ε) ∪ Set.range (handleEmbedding hk c ε r data)) :
    morseSharpUnionUnround hk c ε r δ data (morseSharpUnionRound hk c ε r δ data x) = x := by
  by_cases hb : x ∈ morseChartCoreBallImage hk c data ∩ morseChartBallImage hk c data
  · have hbFull : x ∈ morseChartBallImage hk c data := hb.2
    have hneg : ‖negPart hk (data.χ.symm x)‖ < data.R / 2 := hb.1.2
    have hnormx : morseNorm (m + 1) (data.χ.symm x) < data.R :=
      chartSymm_norm_lt_of_mem_ballImage hk c data hbFull
    have hsrcRound : modelSharpUnionRound hk ε r δ (data.χ.symm x) ∈ data.χ.source :=
      data.closedBall_subset_source (modelSharpUnionRound hk ε r δ (data.χ.symm x))
        (le_trans (modelSharpUnionRound_morseNorm_le hk ε r δ hδ0 hδr (data.χ.symm x))
          (le_of_lt hnormx))
    have hmemCore : data.χ (modelSharpUnionRound hk ε r δ (data.χ.symm x)) ∈
        morseChartCoreBallImage hk c data := by
      dsimp [morseChartCoreBallImage]
      constructor
      · exact data.χ.map_source hsrcRound
      · rw [data.χ.left_inv hsrcRound]
        rw [modelSharpUnionRound_negPart]
        exact hneg
    have hmemFull : data.χ (modelSharpUnionRound hk ε r δ (data.χ.symm x)) ∈
        morseChartBallImage hk c data := by
      dsimp [morseChartBallImage]
      refine ⟨modelSharpUnionRound hk ε r δ (data.χ.symm x),
        (lt_of_le_of_lt (modelSharpUnionRound_morseNorm_le hk ε r δ hδ0 hδr (data.χ.symm x))
          hnormx), rfl⟩
    have hround : morseSharpUnionRound hk c ε r δ data x =
        data.χ (modelSharpUnionRound hk ε r δ (data.χ.symm x)) := by
      dsimp [morseSharpUnionRound]
      rw [ite_eq_left hbFull]
    rw [hround]
    have hunround : morseSharpUnionUnround hk c ε r δ data
        (data.χ (modelSharpUnionRound hk ε r δ (data.χ.symm x))) =
        data.χ (modelSharpUnionUnround hk ε r δ (modelSharpUnionRound hk ε r δ (data.χ.symm x))) := by
      dsimp [morseSharpUnionUnround]
      rw [ite_eq_left ⟨hmemCore, hmemFull⟩]
      congr 1
      rw [data.χ.left_inv hsrcRound]
    rw [hunround]
    rw [modelSharpUnionUnround_round hk ε r δ hδ0 hδr (y := data.χ.symm x)]
    exact chartSymm_right_inv_of_mem_ballImage hk c data hbFull
  · by_cases hbF : x ∈ morseChartBallImage hk c data
    · have hfix : morseSharpUnionRound hk c ε r δ data x = x :=
        morseSharpUnionRound_eq_self_of_not_mem_halfBall hk c ε r δ data hε hδ0 hεr' hbig hx (by
          intro hc
          exact hb ⟨hc, hbF⟩)
      rw [hfix]
      dsimp [morseSharpUnionUnround]
      rw [ite_eq_right hb]
    · have hfix : morseSharpUnionRound hk c ε r δ data x = x := by
        dsimp [morseSharpUnionRound]
        rw [ite_eq_right hbF]
      rw [hfix]
      dsimp [morseSharpUnionUnround]
      rw [ite_eq_right hb]

theorem morseSharpUnionRound_unround {m k : ℕ} (hk : k ≤ m + 1) (c ε r δ : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hε : 0 < ε) (hδ0 : 0 < δ) (hδr : δ < r ^ 2) (hr : 0 < r)
    (hεr' : Real.sqrt (2 * ε + 2 * r ^ 2) < data.R / 2)
    (hbig : r ^ 2 + ε + δ ≤ data.R ^ 2 / 8)
    {x : M} (hx : x ∈ morseRoundedAttachment hk c ε r δ data) :
    morseSharpUnionRound hk c ε r δ data (morseSharpUnionUnround hk c ε r δ data x) = x := by
  by_cases hb : x ∈ morseChartCoreBallImage hk c data ∩ morseChartBallImage hk c data
  · have hbFull : x ∈ morseChartBallImage hk c data := hb.2
    have hyatt : data.χ.symm x ∈ modelAttachedRegion hk ε r δ := by
      rcases hx with hx' | hx'
      · rcases hx' with ⟨z, hz, hzy⟩
        have hsrcz : z ∈ data.χ.source := data.closedBall_subset_source z
          (le_of_lt (morseNorm_lt_of_mem_attached_negPart_lt hk ε r δ data.R (le_of_lt hε) hδ0 hεr'
            data.radius_pos hz.1 hz.2))
        have hz' : z = data.χ.symm x := by
          rw [← hzy]
          exact (data.χ.left_inv hsrcz).symm
        rw [← hz']
        exact hz.1
      · exact False.elim (hx'.2 hb)
    have hnegx : ‖negPart hk (data.χ.symm x)‖ < data.R / 2 := hb.1.2
    have hbound : morseNorm (m + 1) (modelSharpUnionUnround hk ε r δ (data.χ.symm x)) < data.R := by
      have hsq := modelSharpUnionUnround_norm_sq_le hk ε r δ hδ0 hδr (ne_of_gt hr) hyatt
      have ht : ‖negPart hk (data.χ.symm x)‖ ^ 2 < (data.R / 2) ^ 2 := by
        have habs : |‖negPart hk (data.χ.symm x)‖| < |data.R / 2| := by
          rw [abs_of_nonneg (norm_nonneg (negPart hk (data.χ.symm x))),
            abs_of_nonneg (by nlinarith only [data.radius_pos] : 0 ≤ data.R / 2)]
          exact hnegx
        exact sq_lt_sq.mpr habs
      have hB : modelSharpUnionBound ε r (‖negPart hk (data.χ.symm x)‖ ^ 2) ≤ (data.R / 2) ^ 2 := by
        change max (r ^ 2) (‖negPart hk (data.χ.symm x)‖ ^ 2 - 2 * ε) ≤ (data.R / 2) ^ 2
        have hle1 : r ^ 2 ≤ (data.R / 2) ^ 2 := by
          have h1 : 2 * ε + 2 * r ^ 2 < (data.R / 2) ^ 2 := by
            have hsc : (Real.sqrt (2 * ε + 2 * r ^ 2)) ^ 2 < (data.R / 2) ^ 2 := by
              have habs : |Real.sqrt (2 * ε + 2 * r ^ 2)| < |data.R / 2| := by
                rw [abs_of_nonneg (Real.sqrt_nonneg _)]
                rw [abs_of_nonneg (div_nonneg (le_of_lt data.radius_pos) (by norm_num))]
                exact hεr'
              exact sq_lt_sq.mpr habs
            simpa [Real.sq_sqrt (by positivity : 0 ≤ 2 * ε + 2 * r ^ 2)] using hsc
          nlinarith only [hε, h1]
        have hle2 : ‖negPart hk (data.χ.symm x)‖ ^ 2 - 2 * ε ≤ (data.R / 2) ^ 2 := by
          nlinarith only [ht, hε]
        exact max_le hle1 hle2
      have hsum : ‖negPart hk (data.χ.symm x)‖ ^ 2 + modelSharpUnionBound ε r
          (‖negPart hk (data.χ.symm x)‖ ^ 2) < data.R ^ 2 := by
        nlinarith only [ht, hB, data.radius_pos]
      have hsq' : morseNorm (m + 1) (modelSharpUnionUnround hk ε r δ (data.χ.symm x)) ^ 2 <
          data.R ^ 2 := by
        nlinarith only [hsq, hsum]
      have habs := sq_lt_sq.mp hsq'
      rwa [abs_of_nonneg (norm_nonneg (WithLp.toLp 2 (modelSharpUnionUnround hk ε r δ (data.χ.symm x))
        : EuclideanSpace ℝ (Fin (m + 1)))),
        abs_of_nonneg (le_of_lt data.radius_pos)] at habs
    have hunround : morseSharpUnionUnround hk c ε r δ data x =
        data.χ (modelSharpUnionUnround hk ε r δ (data.χ.symm x)) := by
      dsimp [morseSharpUnionUnround]
      rw [ite_eq_left hb]
    rw [hunround]
    have hmemFull : data.χ (modelSharpUnionUnround hk ε r δ (data.χ.symm x)) ∈
        morseChartBallImage hk c data := by
      dsimp [morseChartBallImage]
      refine ⟨modelSharpUnionUnround hk ε r δ (data.χ.symm x), hbound, rfl⟩
    have hsrcUnround : modelSharpUnionUnround hk ε r δ (data.χ.symm x) ∈ data.χ.source :=
      data.closedBall_subset_source (modelSharpUnionUnround hk ε r δ (data.χ.symm x)) (le_of_lt hbound)
    have hround : morseSharpUnionRound hk c ε r δ data
        (data.χ (modelSharpUnionUnround hk ε r δ (data.χ.symm x))) =
        data.χ (modelSharpUnionRound hk ε r δ (modelSharpUnionUnround hk ε r δ (data.χ.symm x))) := by
      dsimp [morseSharpUnionRound]
      rw [ite_eq_left hmemFull]
      congr 1
      rw [data.χ.left_inv hsrcUnround]
    rw [hround]
    rw [modelSharpUnionRound_unround hk ε r δ hδ0 hδr (z := data.χ.symm x)]
    exact chartSymm_right_inv_of_mem_ballImage hk c data hbFull
  · have hunround : morseSharpUnionUnround hk c ε r δ data x = x := by
      dsimp [morseSharpUnionUnround]
      rw [ite_eq_right hb]
    rw [hunround]
    have hxlow : x ∈ sublevel f (c - ε) := by
      rcases hx with hx' | hx'
      · exact False.elim (hb (by
          rcases hx' with ⟨y, hy, hxy⟩
          have hyb : morseNorm (m + 1) y < data.R :=
            morseNorm_lt_of_mem_attached_negPart_lt hk ε r δ data.R (le_of_lt hε) hδ0 hεr'
              data.radius_pos hy.1 hy.2
          have hsrc0 : y ∈ data.χ.source := data.closedBall_subset_source y (le_of_lt hyb)
          constructor
          · constructor
            · rw [← hxy]
              exact data.χ.map_source hsrc0
            · rw [← hxy]
              rw [data.χ.left_inv hsrc0]
              exact hy.2
          · dsimp [morseChartBallImage]
            refine ⟨y, hyb, hxy⟩))
      · exact hx'.1
    by_cases hbF : x ∈ morseChartBallImage hk c data
    · exact morseSharpUnionRound_eq_self_of_not_mem_halfBall hk c ε r δ data hε hδ0 hεr' hbig
        (Or.inl hxlow) (by intro hc; exact hb ⟨hc, hbF⟩)
    · dsimp [morseSharpUnionRound]
      rw [ite_eq_right hbF]

private lemma continuousAt_piecewise_open_compl {X : Type} [TopologicalSpace X]
    (f g : X → X) (U : Set X) (x : X) (hxU : x ∉ U)
    (hU : ∀ y ∈ U, f y = g y)
    (hcompl : ∀ y ∈ Uᶜ, f y = y)
    (hg : Filter.Tendsto g (nhdsWithin x U) (nhds x)) :
    ContinuousAt f x := by
  rw [ContinuousAt, hcompl x hxU]
  have hI : Set.univ = U ∪ Uᶜ := by
    ext y
    simp
  have h1 : Filter.Tendsto f (nhdsWithin x U) (nhds x) := by
    have hEq : f =ᶠ[nhdsWithin x U] g :=
      Filter.eventually_inf_principal.mpr (Filter.Eventually.of_forall (fun y => hU y))
    exact Filter.Tendsto.congr' hEq.symm hg
  have h2 : Filter.Tendsto f (nhdsWithin x Uᶜ) (nhds x) := by
    have hid : Filter.Tendsto (fun y : X => y) (nhdsWithin x Uᶜ) (nhds x) :=
      (continuousAt_id.tendsto).mono_left nhdsWithin_le_nhds
    have hEq : (fun y : X => y) =ᶠ[nhdsWithin x Uᶜ] f :=
      Filter.eventually_inf_principal.mpr
        (Filter.Eventually.of_forall (fun y => fun hyUc => (hcompl y hyUc).symm))
    exact Filter.Tendsto.congr' hEq hid
  have hgoal : Filter.Tendsto f (nhdsWithin x U ⊔ nhdsWithin x Uᶜ) (nhds x) :=
    Filter.tendsto_sup.mpr ⟨h1, h2⟩
  rwa [← nhds_eq_nhdsWithin_sup_nhdsWithin x hI] at hgoal

theorem continuousOn_morseSharpUnionRound {m k : ℕ} (hk : k ≤ m + 1) (c ε r δ : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hε : 0 < ε) (hδ0 : 0 < δ) (hδr : δ < r ^ 2)
    (hεr' : Real.sqrt (2 * ε + 2 * r ^ 2) < data.R / 2)
    (hbig : r ^ 2 + ε + δ ≤ data.R ^ 2 / 8)
    (hcont : Continuous f) :
    ContinuousOn (morseSharpUnionRound hk c ε r δ data)
      (sublevel f (c - ε) ∪ Set.range (handleEmbedding hk c ε r data)) := by
  let S : Set M := sublevel f (c - ε) ∪ Set.range (handleEmbedding hk c ε r data)
  let U : Set M := morseChartBallImage hk c data
  let V : Set M := morseChartCoreBallImage hk c data
  let C : Set M := sublevel f (c - ε) ∩ (V ∩ U)ᶜ
  have hUopen : IsOpen U := by
    dsimp [U]
    exact isOpen_chiBallImage data.χ data.R (fun y hy => data.closedBall_subset_source y (le_of_lt hy))
  have hVopen : IsOpen V := by
    dsimp [V]
    rw [isOpen_iff_mem_nhds]
    intro x hx
    rcases hx with ⟨hxtgt, hxneg⟩
    have hcontSymm : ContinuousAt data.χ.symm x := by
      exact (data.χ.continuousOn_invFun x hxtgt).continuousAt
        (IsOpen.mem_nhds data.χ.open_target hxtgt)
    have hnormCont : Continuous (fun y : MorseModel (m + 1) => ‖negPart hk y‖) :=
      continuous_norm.comp (continuous_negPart hk)
    have hcomp : ContinuousAt (fun y : M => ‖negPart hk (data.χ.symm y)‖) x :=
      hnormCont.continuousAt.comp hcontSymm
    have hpre : (fun y : M => ‖negPart hk (data.χ.symm y)‖) ⁻¹' (Set.Iio (data.R / 2)) ∈
        nhds x :=
      hcomp.preimage_mem_nhds (IsOpen.mem_nhds isOpen_Iio hxneg)
    change (data.χ.target ∩
      (fun y : M => ‖negPart hk (data.χ.symm y)‖) ⁻¹' Set.Iio (data.R / 2)) ∈ nhds x
    exact Filter.inter_mem (IsOpen.mem_nhds data.χ.open_target hxtgt) hpre
  have hCclosed : IsClosed C := by
    dsimp [C]
    exact IsClosed.inter (isClosed_Iic.preimage hcont) (isClosed_compl_iff.mpr (hVopen.inter hUopen))
  have hU : ContinuousOn (morseSharpUnionRound hk c ε r δ data) U := by
    have hχsymm : ContinuousOn data.χ.symm data.χ.target := data.χ.continuousOn_invFun
    have hχ : ContinuousOn data.χ data.χ.source := data.χ.continuousOn_toFun
    have hmodel : ContinuousOn (modelSharpUnionRound hk ε r δ) Set.univ :=
      (continuous_modelSharpUnionRound hk ε r δ hδ0 hδr).continuousOn
    have h1 : ContinuousOn (fun x : M => modelSharpUnionRound hk ε r δ (data.χ.symm x)) U := by
      refine hmodel.comp (hχsymm.mono ?_) ?_
      · intro x hx
        rcases hx with ⟨y, hy, hxy⟩
        have hsrc0 : y ∈ data.χ.source := data.closedBall_subset_source y (le_of_lt hy)
        rw [← hxy]
        exact data.χ.map_source hsrc0
      · intro x hx
        trivial
    have h2 : ContinuousOn (fun x : M => data.χ (modelSharpUnionRound hk ε r δ (data.χ.symm x))) U := by
      refine hχ.comp h1 ?_
      intro x hx
      rcases hx with ⟨y, hy, hxy⟩
      change modelSharpUnionRound hk ε r δ (data.χ.symm x) ∈ data.χ.source
      rw [← hxy]
      rw [data.χ.left_inv (data.closedBall_subset_source y (le_of_lt hy))]
      exact data.closedBall_subset_source (modelSharpUnionRound hk ε r δ y)
        (le_trans (modelSharpUnionRound_morseNorm_le hk ε r δ hδ0 hδr y) (le_of_lt hy))
    exact h2.congr (s := U) (g := morseSharpUnionRound hk c ε r δ data) (fun x hx => by
      dsimp [morseSharpUnionRound]
      rw [ite_eq_left hx])
  have hC : ContinuousOn (morseSharpUnionRound hk c ε r δ data) C := by
    refine continuousOn_id.congr (s := C) (g := morseSharpUnionRound hk c ε r δ data) ?_
    intro x hx
    by_cases hbF : x ∈ morseChartBallImage hk c data
    · exact morseSharpUnionRound_eq_self_of_not_mem_halfBall hk c ε r δ data hε hδ0 hεr' hbig
        (Or.inl hx.1) (by intro hc; exact hx.2 ⟨hc, hbF⟩)
    · dsimp [morseSharpUnionRound]
      rw [ite_eq_right hbF]
  have hboundary : ∀ x ∈ C, ContinuousAt (morseSharpUnionRound hk c ε r δ data) x := by
    intro x hx
    by_cases hbF : x ∈ morseChartBallImage hk c data
    · have hnotCore : x ∉ morseChartCoreBallImage hk c data := by
        intro hc
        exact hx.2 ⟨hc, hbF⟩
      have hxlow : x ∈ sublevel f (c - ε) := hx.1
      rcases hbF with ⟨y, hy, hxy⟩
      have hsrc0 : y ∈ data.χ.source := data.closedBall_subset_source y (le_of_lt hy)
      have hxtgt : x ∈ data.χ.target := by
        rw [← hxy]
        exact data.χ.map_source hsrc0
      have hdeep : modelSharpUnionRound hk ε r δ (data.χ.symm x) = data.χ.symm x := by
        have hsymm : data.χ.symm x = y := by
          rw [← hxy]
          exact data.χ.left_inv hsrc0
        rw [hsymm]
        have hneg : r ^ 2 + 2 * ε + δ ≤ ‖negPart hk y‖ ^ 2 :=
          negPart_norm_sq_ge_of_lower_bound hk c ε r δ data hbig hxlow hxy
            (le_of_lt hy) (by
              have hnot : ¬ ‖negPart hk (data.χ.symm x)‖ < data.R / 2 := by
                intro hlt
                exact hnotCore ⟨chartSymm_mem_target_of_mem_ballImage hk c data (by
                  exact ⟨y, hy, hxy⟩), hlt⟩
              have hge : data.R / 2 ≤ ‖negPart hk (data.χ.symm x)‖ := by nlinarith only [hnot]
              rw [hsymm] at hge
              exact hge)
        exact modelSharpUnionRound_eq_self_of_negPart_large hk ε r δ hδ0 hneg
      have hsrcModel : modelSharpUnionRound hk ε r δ (data.χ.symm x) ∈ data.χ.source := by
        rw [hdeep]
        rw [← hxy]
        rw [data.χ.left_inv hsrc0]
        exact hsrc0
      have hchart : ContinuousAt (fun z : M => data.χ (modelSharpUnionRound hk ε r δ (data.χ.symm z))) x := by
        have hcontSymm : ContinuousAt data.χ.symm x := by
          exact (data.χ.continuousOn_invFun x hxtgt).continuousAt
            (IsOpen.mem_nhds data.χ.open_target hxtgt)
        have hcontModel : ContinuousAt (modelSharpUnionRound hk ε r δ) (data.χ.symm x) :=
          (continuous_modelSharpUnionRound hk ε r δ hδ0 hδr).continuousAt
        have hcontχ : ContinuousAt data.χ (modelSharpUnionRound hk ε r δ (data.χ.symm x)) := by
          exact (data.χ.continuousOn_toFun (modelSharpUnionRound hk ε r δ (data.χ.symm x)) hsrcModel).continuousAt
            (IsOpen.mem_nhds data.χ.open_source hsrcModel)
        exact (hcontχ.comp hcontModel).comp hcontSymm
      exact hchart.congr_of_eventuallyEq (Filter.eventually_of_mem
        (IsOpen.mem_nhds hUopen (by exact ⟨y, hy, hxy⟩)) (fun z hz => by
          dsimp [morseSharpUnionRound]
          rw [ite_eq_left hz]))
    · have hg : Filter.Tendsto (fun z : M => data.χ (modelSharpUnionRound hk ε r δ (data.χ.symm z)))
        (nhdsWithin x U) (nhds x) := by
        by_cases hclose : x ∈ closure U
        · have hxA : x ∈ data.χ '' {y : MorseModel (m + 1) | morseNorm (m + 1) y ≤ data.R} :=
            ((closure_mono (by
                intro y hy
                rcases hy with ⟨w, hw, hwy⟩
                have hw' : morseNorm (m + 1) w < data.R := by simpa using hw
                exact ⟨w, (le_of_lt hw'), hwy⟩)).trans
              (isClosed_morseChartClosedBallImage hk c data).closure_subset) hclose
          rcases hxA with ⟨y, hy, hxy⟩
          have hsrc0 : y ∈ data.χ.source := data.closedBall_subset_source y hy
          have hxtgt : x ∈ data.χ.target := by
            rw [← hxy]
            exact data.χ.map_source hsrc0
          have hdeep : modelSharpUnionRound hk ε r δ (data.χ.symm x) = data.χ.symm x := by
            have hsymm : data.χ.symm x = y := by
              rw [← hxy]
              exact data.χ.left_inv hsrc0
            rw [hsymm]
            have hneg : r ^ 2 + 2 * ε + δ ≤ ‖negPart hk y‖ ^ 2 := by
              have hnormy : data.R ≤ morseNorm (m + 1) y := by
                have hnot : ¬ morseNorm (m + 1) y < data.R := by
                  intro hylt
                  exact hbF (by dsimp [morseChartBallImage]; refine ⟨y, hylt, hxy⟩)
                nlinarith only [hnot]
              exact negPart_norm_sq_ge_of_lower_bound hk c ε r δ data hbig hx.1 hxy hy
                (by
                  have hpos : ‖posPart hk y‖ ^ 2 ≤ ‖negPart hk y‖ ^ 2 - 2 * ε := by
                    have hf' : morseNormalForm hk c y ≤ c - ε := by
                      rw [← data.normalForm_on y hy]
                      rw [hxy]
                      exact (by simpa [sublevel] using hx.1 : f x ≤ c - ε)
                    rw [morseNormalForm_split] at hf'
                    nlinarith
                  have hnorm_sq : ‖negPart hk y‖ ^ 2 + ‖posPart hk y‖ ^ 2 ≥ data.R ^ 2 := by
                    have hsqy : data.R ^ 2 ≤ morseNorm (m + 1) y ^ 2 := by
                      have hRnonneg : 0 ≤ data.R := le_of_lt data.radius_pos
                      exact sq_le_sq.mpr (by
                        rw [abs_of_nonneg hRnonneg, abs_of_nonneg (norm_nonneg _)]
                        exact hnormy)
                    have hnorm_sq' : morseNorm (m + 1) y ^ 2 = ‖negPart hk y‖ ^ 2 + ‖posPart hk y‖ ^ 2 := by
                      calc
                        morseNorm (m + 1) y ^ 2 =
                            morseNorm (m + 1) (recombine hk (negPart hk y) (posPart hk y)) ^ 2 := by
                          rw [recombine_decompose hk y]
                        _ = ‖negPart hk y‖ ^ 2 + ‖posPart hk y‖ ^ 2 :=
                          morseNorm_recombine_sq hk (negPart hk y) (posPart hk y)
                    nlinarith only [hsqy, hnorm_sq']
                  have hsqneg : (data.R / 2) ^ 2 ≤ ‖negPart hk y‖ ^ 2 := by
                    nlinarith only [hpos, hnorm_sq, hε, sq_nonneg (‖posPart hk y‖)]
                  have habs := sq_le_sq.mp hsqneg
                  rwa [abs_of_nonneg (by nlinarith only [data.radius_pos] : 0 ≤ data.R / 2),
                    abs_of_nonneg (norm_nonneg (negPart hk y))] at habs)
            exact modelSharpUnionRound_eq_self_of_negPart_large hk ε r δ hδ0 hneg
          have hsrcModel : modelSharpUnionRound hk ε r δ (data.χ.symm x) ∈ data.χ.source := by
            rw [hdeep]
            rw [← hxy]
            rw [data.χ.left_inv hsrc0]
            exact hsrc0
          have hchart : ContinuousAt (fun z : M => data.χ (modelSharpUnionRound hk ε r δ (data.χ.symm z))) x := by
            have hcontSymm : ContinuousAt data.χ.symm x := by
              exact (data.χ.continuousOn_invFun x hxtgt).continuousAt
                (IsOpen.mem_nhds data.χ.open_target hxtgt)
            have hcontModel : ContinuousAt (modelSharpUnionRound hk ε r δ) (data.χ.symm x) :=
              (continuous_modelSharpUnionRound hk ε r δ hδ0 hδr).continuousAt
            have hcontχ : ContinuousAt data.χ (modelSharpUnionRound hk ε r δ (data.χ.symm x)) := by
              exact (data.χ.continuousOn_toFun (modelSharpUnionRound hk ε r δ (data.χ.symm x)) hsrcModel).continuousAt
                (IsOpen.mem_nhds data.χ.open_source hsrcModel)
            exact (hcontχ.comp hcontModel).comp hcontSymm
          have hchartx : data.χ (modelSharpUnionRound hk ε r δ (data.χ.symm x)) = x := by
            rw [hdeep]
            exact data.χ.right_inv hxtgt
          have hT : Filter.Tendsto (fun z : M => data.χ (modelSharpUnionRound hk ε r δ (data.χ.symm z)))
              (nhdsWithin x U) (nhds (data.χ (modelSharpUnionRound hk ε r δ (data.χ.symm x)))) :=
            hchart.tendsto.mono_left nhdsWithin_le_nhds
          simpa [hchartx] using hT
        · rw [(notMem_closure_iff_nhdsWithin_eq_bot).mp hclose]
          exact Filter.tendsto_bot
      exact continuousAt_piecewise_open_compl (morseSharpUnionRound hk c ε r δ data)
        (fun z : M => data.χ (modelSharpUnionRound hk ε r δ (data.χ.symm z))) U x hbF
        (fun z hzU => by
          dsimp [morseSharpUnionRound]
          rw [ite_eq_left hzU])
        (fun z hzUc => by
          dsimp [morseSharpUnionRound]
          rw [ite_eq_right hzUc])
        hg
  exact (ContinuousOn.union_continuousAt hUopen hU hboundary).mono (by
    intro x hx
    by_cases hxU : x ∈ U
    · exact Or.inl hxU
    · rcases hx with hflow | hcell
      · exact Or.inr ⟨hflow, by intro hx; exact hxU hx.2⟩
      · exact False.elim (hxU (by
          rcases hcell with ⟨d, hd⟩
          rw [← hd]
          dsimp [morseChartBallImage, handleEmbedding]
          refine ⟨modelHandleMap hk ε r d, ?_, rfl⟩
          have hle : morseNorm (m + 1) (modelHandleMap hk ε r d) ≤ Real.sqrt (2 * ε + 2 * r ^ 2) :=
            modelHandleMap_norm_le hk ε r (le_of_lt hε) d
          exact lt_of_le_of_lt hle (lt_trans hεr' (by nlinarith only [data.radius_pos] : data.R / 2 < data.R)))))

theorem continuousOn_morseSharpUnionUnround {m k : ℕ} (hk : k ≤ m + 1) (c ε r δ : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hε : 0 < ε) (hδ0 : 0 < δ) (hδr : δ < r ^ 2) (hr : r ≠ 0)
    (hεr' : Real.sqrt (2 * ε + 2 * r ^ 2) < data.R / 2)
    (hbig : r ^ 2 + ε + δ ≤ data.R ^ 2 / 8) :
    ContinuousOn (morseSharpUnionUnround hk c ε r δ data)
      (morseRoundedAttachment hk c ε r δ data) := by
  let R : Set M := morseRoundedAttachment hk c ε r δ data
  let V : Set M := morseChartCoreBallImage hk c data
  let W : Set M := morseChartBallImage hk c data
  let U : Set M := V ∩ W
  let C : Set M := sublevel f (c - ε) ∩ Uᶜ
  have hUopen : IsOpen U := by
    dsimp [U, V, W]
    exact IsOpen.inter (by
      rw [isOpen_iff_mem_nhds]
      intro x hx
      rcases hx with ⟨hxtgt, hxneg⟩
      have hcontSymm : ContinuousAt data.χ.symm x := by
        exact (data.χ.continuousOn_invFun x hxtgt).continuousAt
          (IsOpen.mem_nhds data.χ.open_target hxtgt)
      have hnormCont : Continuous (fun y : MorseModel (m + 1) => ‖negPart hk y‖) :=
        continuous_norm.comp (continuous_negPart hk)
      have hcomp : ContinuousAt (fun y : M => ‖negPart hk (data.χ.symm y)‖) x :=
        hnormCont.continuousAt.comp hcontSymm
      have hpre : (fun y : M => ‖negPart hk (data.χ.symm y)‖) ⁻¹' (Set.Iio (data.R / 2)) ∈
          nhds x :=
        hcomp.preimage_mem_nhds (IsOpen.mem_nhds isOpen_Iio hxneg)
      change (data.χ.target ∩
        (fun y : M => ‖negPart hk (data.χ.symm y)‖) ⁻¹' Set.Iio (data.R / 2)) ∈ nhds x
      exact Filter.inter_mem (IsOpen.mem_nhds data.χ.open_target hxtgt) hpre)
      (isOpen_chiBallImage data.χ data.R (fun y hy => data.closedBall_subset_source y (le_of_lt hy)))
  have hUR : ContinuousOn (morseSharpUnionUnround hk c ε r δ data) (U ∩ R) := by
    have hχsymm : ContinuousOn data.χ.symm data.χ.target := data.χ.continuousOn_invFun
    have hχ : ContinuousOn data.χ data.χ.source := data.χ.continuousOn_toFun
    have hmodel : ContinuousOn (modelSharpUnionUnround hk ε r δ) Set.univ :=
      (continuous_modelSharpUnionUnround hk ε r δ hδ0 hδr).continuousOn
    have h1 : ContinuousOn (fun x : M => modelSharpUnionUnround hk ε r δ (data.χ.symm x)) (U ∩ R) := by
      refine hmodel.comp (hχsymm.mono ?_) ?_
      · intro x hx
        exact chartSymm_mem_target_of_mem_ballImage hk c data hx.1.2
      · intro x hx
        trivial
    have h2 : ContinuousOn (fun x : M => data.χ (modelSharpUnionUnround hk ε r δ (data.χ.symm x))) (U ∩ R) := by
      refine hχ.comp h1 ?_
      intro x hx
      have hyatt : data.χ.symm x ∈ modelAttachedRegion hk ε r δ := by
        rcases hx.2 with hx' | hx'
        · rcases hx' with ⟨z, hz, hzy⟩
          have hsrcz : z ∈ data.χ.source := data.closedBall_subset_source z
            (le_of_lt (morseNorm_lt_of_mem_attached_negPart_lt hk ε r δ data.R (le_of_lt hε) hδ0 hεr'
              data.radius_pos hz.1 hz.2))
          have hz' : z = data.χ.symm x := by
            rw [← hzy]
            exact (data.χ.left_inv hsrcz).symm
          rw [← hz']
          exact hz.1
        · exact False.elim (hx'.2 hx.1)
      have hnegx : ‖negPart hk (data.χ.symm x)‖ < data.R / 2 := hx.1.1.2
      change modelSharpUnionUnround hk ε r δ (data.χ.symm x) ∈ data.χ.source
      have hbounded : morseNorm (m + 1) (modelSharpUnionUnround hk ε r δ (data.χ.symm x)) ≤ data.R := by
        have hsq := modelSharpUnionUnround_norm_sq_le hk ε r δ hδ0 hδr hr hyatt
        have ht : ‖negPart hk (data.χ.symm x)‖ ^ 2 < (data.R / 2) ^ 2 := by
          have habs : |‖negPart hk (data.χ.symm x)‖| < |data.R / 2| := by
            rw [abs_of_nonneg (norm_nonneg (negPart hk (data.χ.symm x))),
              abs_of_nonneg (by nlinarith only [data.radius_pos] : 0 ≤ data.R / 2)]
            exact hnegx
          exact sq_lt_sq.mpr habs
        have hB : modelSharpUnionBound ε r (‖negPart hk (data.χ.symm x)‖ ^ 2) ≤ (data.R / 2) ^ 2 := by
          change max (r ^ 2) (‖negPart hk (data.χ.symm x)‖ ^ 2 - 2 * ε) ≤ (data.R / 2) ^ 2
          have hle1 : r ^ 2 ≤ (data.R / 2) ^ 2 := by
            have h1 : 2 * ε + 2 * r ^ 2 < (data.R / 2) ^ 2 := by
              have hsc : (Real.sqrt (2 * ε + 2 * r ^ 2)) ^ 2 < (data.R / 2) ^ 2 := by
                have habs : |Real.sqrt (2 * ε + 2 * r ^ 2)| < |data.R / 2| := by
                  rw [abs_of_nonneg (Real.sqrt_nonneg _)]
                  rw [abs_of_nonneg (div_nonneg (le_of_lt data.radius_pos) (by norm_num))]
                  exact hεr'
                exact sq_lt_sq.mpr habs
              simpa [Real.sq_sqrt (by positivity : 0 ≤ 2 * ε + 2 * r ^ 2)] using hsc
            nlinarith only [hε, h1]
          have hle2 : ‖negPart hk (data.χ.symm x)‖ ^ 2 - 2 * ε ≤ (data.R / 2) ^ 2 := by
            nlinarith only [ht, hε]
          exact max_le hle1 hle2
        have hsum : ‖negPart hk (data.χ.symm x)‖ ^ 2 + modelSharpUnionBound ε r
            (‖negPart hk (data.χ.symm x)‖ ^ 2) ≤ data.R ^ 2 := by
          nlinarith only [ht, hB, data.radius_pos]
        have hsq' : morseNorm (m + 1) (modelSharpUnionUnround hk ε r δ (data.χ.symm x)) ^ 2 ≤
            data.R ^ 2 := by
          nlinarith only [hsq, hsum]
        have habs := sq_le_sq.mp hsq'
        rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (le_of_lt data.radius_pos)] at habs
      exact data.closedBall_subset_source (modelSharpUnionUnround hk ε r δ (data.χ.symm x)) hbounded
    exact h2.congr (s := U ∩ R) (g := morseSharpUnionUnround hk c ε r δ data) (fun x hx => by
      dsimp [morseSharpUnionUnround]
      rw [ite_eq_left hx.1])
  have hC : ContinuousOn (morseSharpUnionUnround hk c ε r δ data) C := by
    refine continuousOn_id.congr (s := C) (g := morseSharpUnionUnround hk c ε r δ data) ?_
    intro x hx
    dsimp [morseSharpUnionUnround]
    rw [ite_eq_right hx.2]
  have hboundary : ∀ x ∈ C, ContinuousAt (morseSharpUnionUnround hk c ε r δ data) x := by
    intro x hx
    have hg : Filter.Tendsto (fun z : M => data.χ (modelSharpUnionUnround hk ε r δ (data.χ.symm z)))
        (nhdsWithin x U) (nhds x) := by
      by_cases hclose : x ∈ closure W
      · have hxA : x ∈ data.χ '' {y : MorseModel (m + 1) | morseNorm (m + 1) y ≤ data.R} :=
          ((closure_mono (by
              intro y hy
              rcases hy with ⟨w, hw, hwy⟩
              have hw' : morseNorm (m + 1) w < data.R := by simpa using hw
              exact ⟨w, (le_of_lt hw'), hwy⟩)).trans
            (isClosed_morseChartClosedBallImage hk c data).closure_subset) hclose
        rcases hxA with ⟨y, hy, hxy⟩
        have hsrc0 : y ∈ data.χ.source := data.closedBall_subset_source y hy
        have hxtgt : x ∈ data.χ.target := by
          rw [← hxy]
          exact data.χ.map_source hsrc0
        have hdeep : modelSharpUnionUnround hk ε r δ (data.χ.symm x) = data.χ.symm x := by
          have hsymm : data.χ.symm x = y := by
            rw [← hxy]
            exact data.χ.left_inv hsrc0
          rw [hsymm]
          have hneg : r ^ 2 + 2 * ε + δ ≤ ‖negPart hk y‖ ^ 2 := by
            by_cases hbW : x ∈ morseChartBallImage hk c data
            · have hnotCore : x ∉ morseChartCoreBallImage hk c data := by
                intro hc
                exact hx.2 ⟨hc, hbW⟩
              have hnot : ¬ ‖negPart hk (data.χ.symm x)‖ < data.R / 2 := by
                intro hlt
                exact hnotCore ⟨chartSymm_mem_target_of_mem_ballImage hk c data hbW, hlt⟩
              have hge : data.R / 2 ≤ ‖negPart hk (data.χ.symm x)‖ := by nlinarith only [hnot]
              rw [hsymm] at hge
              exact negPart_norm_sq_ge_of_lower_bound hk c ε r δ data hbig hx.1 hxy hy hge
            · have hnormy : data.R ≤ morseNorm (m + 1) y := by
                have hnot : ¬ morseNorm (m + 1) y < data.R := by
                  intro hylt
                  exact hbW (by dsimp [morseChartBallImage]; refine ⟨y, hylt, hxy⟩)
                nlinarith only [hnot]
              have hpos : ‖posPart hk y‖ ^ 2 ≤ ‖negPart hk y‖ ^ 2 - 2 * ε := by
                have hf' : morseNormalForm hk c y ≤ c - ε := by
                  rw [← data.normalForm_on y hy]
                  rw [hxy]
                  exact (by simpa [sublevel] using hx.1 : f x ≤ c - ε)
                rw [morseNormalForm_split] at hf'
                nlinarith
              have hnorm_sq : ‖negPart hk y‖ ^ 2 + ‖posPart hk y‖ ^ 2 ≥ data.R ^ 2 := by
                have hsqy : data.R ^ 2 ≤ morseNorm (m + 1) y ^ 2 := by
                  have hRnonneg : 0 ≤ data.R := le_of_lt data.radius_pos
                  exact sq_le_sq.mpr (by
                    rw [abs_of_nonneg hRnonneg, abs_of_nonneg (norm_nonneg _)]
                    exact hnormy)
                have hnorm_sq' : morseNorm (m + 1) y ^ 2 = ‖negPart hk y‖ ^ 2 + ‖posPart hk y‖ ^ 2 := by
                  calc
                    morseNorm (m + 1) y ^ 2 =
                        morseNorm (m + 1) (recombine hk (negPart hk y) (posPart hk y)) ^ 2 := by
                      rw [recombine_decompose hk y]
                    _ = ‖negPart hk y‖ ^ 2 + ‖posPart hk y‖ ^ 2 :=
                      morseNorm_recombine_sq hk (negPart hk y) (posPart hk y)
                nlinarith only [hsqy, hnorm_sq']
              have hsqneg : (data.R / 2) ^ 2 ≤ ‖negPart hk y‖ ^ 2 := by
                nlinarith only [hpos, hnorm_sq, hε, sq_nonneg (‖posPart hk y‖)]
              have habs := sq_le_sq.mp hsqneg
              rw [abs_of_nonneg (by nlinarith only [data.radius_pos] : 0 ≤ data.R / 2),
                abs_of_nonneg (norm_nonneg (negPart hk y))] at habs
              exact negPart_norm_sq_ge_of_lower_bound hk c ε r δ data hbig hx.1 hxy hy habs
          exact modelSharpUnionUnround_eq_self_of_negPart_large hk ε r δ hδ0 hneg
        have hsrcModel : modelSharpUnionUnround hk ε r δ (data.χ.symm x) ∈ data.χ.source := by
          rw [hdeep]
          rw [← hxy]
          rw [data.χ.left_inv hsrc0]
          exact hsrc0
        have hchart : ContinuousAt (fun z : M => data.χ (modelSharpUnionUnround hk ε r δ (data.χ.symm z))) x := by
          have hcontSymm : ContinuousAt data.χ.symm x := by
            exact (data.χ.continuousOn_invFun x hxtgt).continuousAt
              (IsOpen.mem_nhds data.χ.open_target hxtgt)
          have hcontModel : ContinuousAt (modelSharpUnionUnround hk ε r δ) (data.χ.symm x) :=
            (continuous_modelSharpUnionUnround hk ε r δ hδ0 hδr).continuousAt
          have hcontχ : ContinuousAt data.χ (modelSharpUnionUnround hk ε r δ (data.χ.symm x)) := by
            exact (data.χ.continuousOn_toFun (modelSharpUnionUnround hk ε r δ (data.χ.symm x)) hsrcModel).continuousAt
              (IsOpen.mem_nhds data.χ.open_source hsrcModel)
          exact (hcontχ.comp hcontModel).comp hcontSymm
        have hchartx : data.χ (modelSharpUnionUnround hk ε r δ (data.χ.symm x)) = x := by
          rw [hdeep]
          exact data.χ.right_inv hxtgt
        have hT : Filter.Tendsto (fun z : M => data.χ (modelSharpUnionUnround hk ε r δ (data.χ.symm z)))
            (nhdsWithin x U) (nhds (data.χ (modelSharpUnionUnround hk ε r δ (data.χ.symm x)))) :=
          hchart.tendsto.mono_left nhdsWithin_le_nhds
        simpa [hchartx] using hT
      · rw [(notMem_closure_iff_nhdsWithin_eq_bot).mp (by
          intro hz
          exact hclose ((closure_mono (by intro y hy; exact hy.2)) hz))]
        exact Filter.tendsto_bot
    exact continuousAt_piecewise_open_compl (morseSharpUnionUnround hk c ε r δ data)
      (fun z : M => data.χ (modelSharpUnionUnround hk ε r δ (data.χ.symm z))) U x hx.2
      (fun z hzU => by
        dsimp [morseSharpUnionUnround]
        rw [ite_eq_left hzU])
      (fun z hzUc => by
        dsimp [morseSharpUnionUnround]
        rw [ite_eq_right hzUc])
      hg
  intro x hx
  by_cases hxU : x ∈ U
  · have hcontUR : ContinuousWithinAt (morseSharpUnionUnround hk c ε r δ data) (U ∩ R) x :=
      hUR.continuousWithinAt ⟨hxU, hx⟩
    have hUev : ∀ᶠ y in nhds x, y ∈ U := IsOpen.mem_nhds hUopen hxU
    have hEq : nhdsWithin x R = nhdsWithin x (U ∩ R) := by
      rw [nhdsWithin_eq_iff_eventuallyEqSet]
      refine hUev.mono ?_
      intro y hyU
      exact propext (by
        constructor
        · intro hy
          exact ⟨hyU, hy⟩
        · intro hy
          exact hy.2)
    rw [ContinuousWithinAt, hEq]
    exact hcontUR
  · have hxlow : x ∈ sublevel f (c - ε) := by
      rcases hx with hx' | hx'
      · exact False.elim (hxU (by
          rcases hx' with ⟨y, hy, hxy⟩
          have hyb : morseNorm (m + 1) y < data.R :=
            morseNorm_lt_of_mem_attached_negPart_lt hk ε r δ data.R (le_of_lt hε) hδ0 hεr'
              data.radius_pos hy.1 hy.2
          have hsrc0 : y ∈ data.χ.source := data.closedBall_subset_source y (le_of_lt hyb)
          constructor
          · constructor
            · rw [← hxy]
              exact data.χ.map_source hsrc0
            · rw [← hxy]
              rw [data.χ.left_inv hsrc0]
              exact hy.2
          · refine ⟨y, hyb, hxy⟩))
      · exact hx'.1
    exact (hboundary x ⟨hxlow, hxU⟩).continuousWithinAt

noncomputable def morseSharpUnionRoundingHomeo {m k : ℕ} (hk : k ≤ m + 1) (c ε r δ : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hε : 0 < ε) (hδ0 : 0 < δ) (hδr : δ < r ^ 2) (hr : 0 < r)
    (hεr' : Real.sqrt (2 * ε + 2 * r ^ 2) < data.R / 2)
    (hbig : r ^ 2 + ε + δ ≤ data.R ^ 2 / 8)
    (hcont : Continuous f) :
    {x : M // x ∈ sublevel f (c - ε) ∪ Set.range (handleEmbedding hk c ε r data)} ≃ₜ
      {x : M // x ∈ morseRoundedAttachment hk c ε r δ data} where
  toFun := fun x => ⟨morseSharpUnionRound hk c ε r δ data x.1,
    morseSharpUnionRound_mem_rounded hk c ε r δ data hε hδ0 hδr hεr' hbig x.2⟩
  invFun := fun x => ⟨morseSharpUnionUnround hk c ε r δ data x.1,
    morseSharpUnionUnround_mem_sharpUnion hk c ε r δ data hε hδ0 hδr hr hεr' x.2⟩
  left_inv := by
    intro x
    apply Subtype.ext
    exact morseSharpUnionUnround_round hk c ε r δ data hε hδ0 hδr hεr' hbig x.2
  right_inv := by
    intro x
    apply Subtype.ext
    exact morseSharpUnionRound_unround hk c ε r δ data hε hδ0 hδr hr hεr' hbig x.2
  continuous_toFun := by
    have hrest : Continuous (fun x : {x : M // x ∈ sublevel f (c - ε) ∪
        Set.range (handleEmbedding hk c ε r data)} =>
        morseSharpUnionRound hk c ε r δ data x.1) :=
      continuousOn_iff_continuous_domRestrict.mp
        (continuousOn_morseSharpUnionRound hk c ε r δ data hε hδ0 hδr hεr' hbig hcont)
    exact Continuous.subtype_mk hrest (fun x =>
      morseSharpUnionRound_mem_rounded hk c ε r δ data hε hδ0 hδr hεr' hbig x.2)
  continuous_invFun := by
    have hrest : Continuous (fun x : {x : M // x ∈ morseRoundedAttachment hk c ε r δ data} =>
        morseSharpUnionUnround hk c ε r δ data x.1) :=
      continuousOn_iff_continuous_domRestrict.mp
        (continuousOn_morseSharpUnionUnround hk c ε r δ data hε hδ0 hδr (ne_of_gt hr) hεr' hbig)
    exact Continuous.subtype_mk hrest (fun x =>
      morseSharpUnionUnround_mem_sharpUnion hk c ε r δ data hε hδ0 hδr hr hεr' x.2)

theorem morseSharpUnionRound_eq_self_of_deep {m k : ℕ} (hk : k ≤ m + 1) (c ε r δ η : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hδ0 : 0 < δ)
    (hη : r ^ 2 + δ ≤ 2 * η)
    {x : M} (hx : f x ≤ c - ε - η) :
    morseSharpUnionRound hk c ε r δ data x = x := by
  by_cases hb : x ∈ morseChartBallImage hk c data
  · dsimp [morseChartBallImage] at hb
    rcases hb with ⟨y, hy, hxy⟩
    have hsrc0 : y ∈ data.χ.source := data.closedBall_subset_source y (le_of_lt hy)
    have hsymm : data.χ.symm x = y := by
      rw [← hxy]
      exact data.χ.left_inv hsrc0
    have hdeep : modelSharpUnionRound hk ε r δ (data.χ.symm x) = data.χ.symm x := by
      rw [hsymm]
      exact modelSharpUnionRound_eq_self_of_deep hk c ε r δ η hδ0 hη (by
        rw [← data.normalForm_on y (le_of_lt hy)]
        rw [hxy]
        exact hx)
    calc
      morseSharpUnionRound hk c ε r δ data x = data.χ (modelSharpUnionRound hk ε r δ (data.χ.symm x)) := by
        dsimp [morseSharpUnionRound]
        rw [ite_eq_left (by exact ⟨y, hy, hxy⟩)]
      _ = data.χ (data.χ.symm x) := by rw [hdeep]
      _ = x := by
        rw [← hxy]
        exact data.χ.right_inv (data.χ.map_source hsrc0)
  · dsimp [morseSharpUnionRound]
    rw [ite_eq_right hb]

theorem morseSharpUnionUnround_eq_self_of_deep {m k : ℕ} (hk : k ≤ m + 1) (c ε r δ η : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hδ0 : 0 < δ)
    (hη : r ^ 2 + δ ≤ 2 * η)
    {x : M} (hx : f x ≤ c - ε - η) :
    morseSharpUnionUnround hk c ε r δ data x = x := by
  by_cases hb : x ∈ morseChartCoreBallImage hk c data ∩ morseChartBallImage hk c data
  · rcases hb.2 with ⟨y, hy, hxy⟩
    have hsrc0 : y ∈ data.χ.source := data.closedBall_subset_source y (le_of_lt hy)
    have hsymm : data.χ.symm x = y := by
      rw [← hxy]
      exact data.χ.left_inv hsrc0
    have hdeep : modelSharpUnionUnround hk ε r δ (data.χ.symm x) = data.χ.symm x := by
      rw [hsymm]
      exact modelSharpUnionUnround_eq_self_of_deep hk c ε r δ η hδ0 hη (by
        rw [← data.normalForm_on y (le_of_lt hy)]
        rw [hxy]
        exact hx)
    calc
      morseSharpUnionUnround hk c ε r δ data x =
          data.χ (modelSharpUnionUnround hk ε r δ (data.χ.symm x)) := by
        dsimp [morseSharpUnionUnround]
        rw [ite_eq_left hb]
      _ = data.χ (data.χ.symm x) := by rw [hdeep]
      _ = x := by
        rw [← hxy]
        exact data.χ.right_inv (data.χ.map_source hsrc0)
  · dsimp [morseSharpUnionUnround]
    rw [ite_eq_right hb]

theorem morseSharpUnionRoundingHomeo_rel_deep {m k : ℕ} (hk : k ≤ m + 1) (c ε r δ η : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hε : 0 < ε) (hδ0 : 0 < δ) (hδr : δ < r ^ 2) (hr : 0 < r)
    (hεr' : Real.sqrt (2 * ε + 2 * r ^ 2) < data.R / 2)
    (hbig : r ^ 2 + ε + δ ≤ data.R ^ 2 / 8)
    (hcont : Continuous f) (hη : r ^ 2 + δ ≤ 2 * η)
    (x : {x : M // x ∈ sublevel f (c - ε) ∪ Set.range (handleEmbedding hk c ε r data)})
    (hx : f x.1 ≤ c - ε - η) :
    (morseSharpUnionRoundingHomeo hk c ε r δ data hε hδ0 hδr hr hεr' hbig hcont x).1 = x.1 := by
  change morseSharpUnionRound hk c ε r δ data x.1 = x.1
  exact morseSharpUnionRound_eq_self_of_deep hk c ε r δ η data hδ0 hη hx

theorem morseSharpUnionRoundingHomeo_symm_rel_deep {m k : ℕ} (hk : k ≤ m + 1) (c ε r δ η : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hε : 0 < ε) (hδ0 : 0 < δ) (hδr : δ < r ^ 2) (hr : 0 < r)
    (hεr' : Real.sqrt (2 * ε + 2 * r ^ 2) < data.R / 2)
    (hbig : r ^ 2 + ε + δ ≤ data.R ^ 2 / 8)
    (hcont : Continuous f) (hη : r ^ 2 + δ ≤ 2 * η)
    (x : {x : M // x ∈ morseRoundedAttachment hk c ε r δ data})
    (hx : f x.1 ≤ c - ε - η) :
    (morseSharpUnionRoundingHomeo hk c ε r δ data hε hδ0 hδr hr hεr' hbig hcont).symm x =
      ⟨x.1, Or.inl (by
        change f x.1 ≤ c - ε
        exact le_trans hx (by nlinarith only [hδ0, hη]))⟩ := by
  apply Subtype.ext
  change morseSharpUnionUnround hk c ε r δ data x.1 = x.1
  exact morseSharpUnionUnround_eq_self_of_deep hk c ε r δ η data hδ0 hη hx

noncomputable def morseHandleAdjunctionEquivRounded {m k : ℕ} (hk : k ≤ m + 1) (c ε r δ : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hε : 0 < ε) (hδ0 : 0 < δ) (hδr : δ < r ^ 2) (hr : 0 < r)
    (hεr' : Real.sqrt (2 * ε + 2 * r ^ 2) < data.R / 2)
    (hbig : r ^ 2 + ε + δ ≤ data.R ^ 2 / 8)
    (hcont : Continuous f) :
    Handle.AdjunctionSpace k (m + 1 - k)
      (morseAttachingEmbedding hk c ε r data hε
        (le_trans (le_of_lt hεr') (by nlinarith only [data.radius_pos] : data.R / 2 ≤ data.R))) ≃ₜ
      {x : M // x ∈ morseRoundedAttachment hk c ε r δ data} :=
  (morseHandleAdjunctionHomeoUnion hk c ε r data hε (ne_of_gt hr)
      (le_trans (le_of_lt hεr') (by nlinarith only [data.radius_pos] : data.R / 2 ≤ data.R)) hcont).trans
    (morseSharpUnionRoundingHomeo hk c ε r δ data hε hδ0 hδr hr hεr' hbig hcont)

theorem morseHandleAdjunctionEquivRounded_rel_deep {m k : ℕ} (hk : k ≤ m + 1) (c ε r δ η : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hε : 0 < ε) (hδ0 : 0 < δ) (hδr : δ < r ^ 2) (hr : 0 < r)
    (hεr' : Real.sqrt (2 * ε + 2 * r ^ 2) < data.R / 2)
    (hbig : r ^ 2 + ε + δ ≤ data.R ^ 2 / 8)
    (hcont : Continuous f) (hη : r ^ 2 + δ ≤ 2 * η)
    (x : SublevelSpace f (c - ε - η)) :
    (morseHandleAdjunctionEquivRounded hk c ε r δ data hε hδ0 hδr hr hεr' hbig hcont
      (Handle.lower (morseAttachingEmbedding hk c ε r data hε
        (le_trans (le_of_lt hεr') (by nlinarith only [data.radius_pos] : data.R / 2 ≤ data.R)))
        ⟨x.1, by
          have hx : f x.1 ≤ c - ε - η := by
            exact x.2
          have hsum : 0 ≤ r ^ 2 + δ := by positivity
          have hη0 : 0 ≤ η := by nlinarith only [hη, hsum]
          exact le_trans hx (by nlinarith only [hη0])⟩)).1 = x.1 := by
  have hx : f x.1 ≤ c - ε - η := by
    exact x.2
  change morseSharpUnionRound hk c ε r δ data
    (morseHandleAdjunctionHomeoUnion hk c ε r data hε (ne_of_gt hr)
      (le_trans (le_of_lt hεr') (by nlinarith only [data.radius_pos] : data.R / 2 ≤ data.R)) hcont
      (Handle.lower (morseAttachingEmbedding hk c ε r data hε
        (le_trans (le_of_lt hεr') (by nlinarith only [data.radius_pos] : data.R / 2 ≤ data.R)))
        ⟨x.1, by
          have hsum : 0 ≤ r ^ 2 + δ := by positivity
          have hη0 : 0 ≤ η := by nlinarith only [hη, hsum]
          exact le_trans hx (by nlinarith only [hη0])⟩)).1 = x.1
  rw [morseHandleAdjunctionHomeoUnion_lower hk c ε r data hε (ne_of_gt hr)
    (le_trans (le_of_lt hεr') (by nlinarith only [data.radius_pos] : data.R / 2 ≤ data.R)) hcont
    ⟨x.1, by
      have hsum : 0 ≤ r ^ 2 + δ := by positivity
      have hη0 : 0 ≤ η := by nlinarith only [hη, hsum]
      exact le_trans hx (by nlinarith only [hη0])⟩]
  exact morseSharpUnionRound_eq_self_of_deep hk c ε r δ η data hδ0 hη hx

end ManifoldCellAttachment

end
end DifferentialGeometry.Topology.Morse
