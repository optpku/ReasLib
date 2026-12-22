/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Topology.Morse.Attachment.ManifoldHandle.Embedding
import ReasLib.Geometry.DifferentialGeometry.Topology.Morse.Attachment.ModelHandle
import ReasLib.Geometry.DifferentialGeometry.Bundle.TangentSpace
import ReasLib.Analysis.SpecialFunctions.SmoothTransition.Interval

/-! # Collars and transport along the Morse flow

A variable collar height controls the part of the handle in the chart. Reparametrizing the
flow away from the critical point gives a smooth expansion of sublevels with explicit inverse. -/

namespace DifferentialGeometry.Topology.Morse

open DifferentialGeometry.Topology.Handle
open DifferentialGeometry.Analysis.ODE
open scoped _root_.Topology _root_.Manifold ContDiff

noncomputable section

namespace ManifoldCellAttachment

open CellAttachment

noncomputable def morseTopCapPreimage {n k : ℕ} (hk : k ≤ n) (ε r : ℝ)
    (w : MorseModel n) : StandardHandle k (n - k) :=
  (closedCellClamp k ((Real.sqrt (2 * ε + r ^ 2))⁻¹ •
      (if _hu : ‖negPart hk w‖ = 0 then 0 else
        Real.sqrt (‖negPart hk w‖ ^ 2 + r ^ 2 - ‖posPart hk w‖ ^ 2) •
          (‖negPart hk w‖⁻¹ • negPart hk w))),
    closedCellClamp (n - k) (‖posPart hk w‖⁻¹ • posPart hk w))

noncomputable def morseTopCapPushdown {n k : ℕ} (hk : k ≤ n) (r : ℝ)
    (w : MorseModel n) : MorseModel n :=
  recombine hk
    (if _hu : ‖negPart hk w‖ = 0 then 0 else
      Real.sqrt (‖negPart hk w‖ ^ 2 + r ^ 2 - ‖posPart hk w‖ ^ 2) •
        (‖negPart hk w‖⁻¹ • negPart hk w))
    (r • (‖posPart hk w‖⁻¹ • posPart hk w))

theorem morseTopCapPushdown_mem_modelHandle {n k : ℕ} (hk : k ≤ n) (c ε r : ℝ)
    (hε : 0 < ε) (hr : 0 < r) (w : MorseModel n)
    (hup : morseNormalForm hk c w ≤ c + r ^ 2 / 2)
    (hgt : c - ε < morseNormalForm hk c w)
    (hout : r < ‖posPart hk w‖) :
    morseTopCapPushdown hk r w ∈ modelHandle hk ε r := by
  have hpos : 0 < ‖posPart hk w‖ := lt_trans hr hout
  have hv : ‖posPart hk (morseTopCapPushdown hk r w)‖ = r := by
    dsimp [morseTopCapPushdown]
    rw [posPart_recombine]
    have hvhat : ‖(‖posPart hk w‖⁻¹ • posPart hk w : EuclideanSpace ℝ (Fin (n - k)))‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (le_of_lt hpos))]
      rw [mul_comm, ← div_eq_mul_inv]
      exact div_self (ne_of_gt hpos)
    rw [norm_smul, hvhat]
    rw [Real.norm_eq_abs, abs_of_nonneg (le_of_lt hr), mul_one]
  change ‖posPart hk (morseTopCapPushdown hk r w)‖ ^ 2 ≤ r ^ 2 ∧
    ‖negPart hk (morseTopCapPushdown hk r w)‖ ^ 2 ≤ ‖posPart hk (morseTopCapPushdown hk r w)‖ ^ 2 + 2 * ε
  constructor
  · rw [hv, sq]
  · have hu : ‖negPart hk (morseTopCapPushdown hk r w)‖ ^ 2 ≤ r ^ 2 + 2 * ε := by
      dsimp [morseTopCapPushdown]
      rw [negPart_recombine]
      by_cases hu0 : ‖negPart hk w‖ = 0
      · rw [ite_eq_left hu0, norm_zero, zero_pow (by norm_num : 2 ≠ 0)]
        positivity
      · have hne : negPart hk w ≠ 0 := fun h => hu0 (by simpa using (norm_eq_zero.mpr h))
        have hsqrt_nonneg : 0 ≤ ‖negPart hk w‖ ^ 2 + r ^ 2 - ‖posPart hk w‖ ^ 2 := by
          have hnf : ‖posPart hk w‖ ^ 2 - ‖negPart hk w‖ ^ 2 ≤ r ^ 2 := by
            have hsplit := morseNormalForm_split hk c w
            rw [hsplit] at hup
            nlinarith
          nlinarith
        have hle : ‖negPart hk w‖ ^ 2 + r ^ 2 - ‖posPart hk w‖ ^ 2 ≤ r ^ 2 + 2 * ε := by
          have hnf : ‖negPart hk w‖ ^ 2 - ‖posPart hk w‖ ^ 2 < 2 * ε := by
            have hsplit := morseNormalForm_split hk c w
            rw [hsplit] at hgt
            nlinarith
          nlinarith
        have hunit : ‖‖negPart hk w‖⁻¹ • negPart hk w‖ = 1 := by
          exact norm_smul_inv_norm (𝕜 := ℝ) hne
        rw [ite_eq_right hu0]
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
          hunit, mul_one]
        rw [Real.sq_sqrt hsqrt_nonneg]
        exact hle
    rw [hv, sq]
    nlinarith only [hu, hε]

noncomputable def morseCollarTopLevel {m k : ℕ} (hk : k ≤ m + 1) (c ε r : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    {f₀ : M → ℝ} (data : MorseChart (m + 1) k hk c I f₀)
    (x : LevelSetSpace f (c - ε)) : ℝ :=
  by
  classical
  exact if hx : x.1 ∈ data.χ '' {y : MorseModel (m + 1) | morseNorm (m + 1) y < data.R} then
    max 0 ((r ^ 2 - ‖posPart hk (data.χ.symm x.1)‖ ^ 2) / 2)
  else 0

def morseCollarChartSet {m k : ℕ} (hk : k ≤ m + 1) (c ε : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    {f₀ : M → ℝ} (data : MorseChart (m + 1) k hk c I f₀) :
    Set (LevelSetSpace f (c - ε)) :=
  {x : LevelSetSpace f (c - ε) | x.1 ∈ data.χ '' {y : MorseModel (m + 1) |
    morseNorm (m + 1) y < data.R}}

theorem morseCollarTopLevel_eq_on_chart {m k : ℕ} (hk : k ≤ m + 1) (c ε r : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    {f₀ : M → ℝ} (data : MorseChart (m + 1) k hk c I f₀)
    (x : LevelSetSpace f (c - ε)) (hx : x ∈ morseCollarChartSet hk c ε data) :
    morseCollarTopLevel hk c ε r data x =
      max 0 ((r ^ 2 - ‖posPart hk (data.χ.symm x.1)‖ ^ 2) / 2) := by
  dsimp [morseCollarTopLevel, morseCollarChartSet] at hx ⊢
  rw [ite_eq_left hx]

theorem morseCollarTopLevel_eq_zero {m k : ℕ} (hk : k ≤ m + 1) (c ε r : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    {f₀ : M → ℝ} (data : MorseChart (m + 1) k hk c I f₀)
    (x : LevelSetSpace f (c - ε))
    (hx : x.1 ∉ data.χ '' {y : MorseModel (m + 1) | morseNorm (m + 1) y < data.R}) :
    morseCollarTopLevel hk c ε r data x = 0 := by
  dsimp [morseCollarTopLevel]
  rw [ite_eq_right hx]

theorem morseCollarTopLevel_nonneg {m k : ℕ} (hk : k ≤ m + 1) (c ε r : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    {f₀ : M → ℝ} (data : MorseChart (m + 1) k hk c I f₀)
    (x : LevelSetSpace f (c - ε)) :
    0 ≤ morseCollarTopLevel hk c ε r data x := by
  by_cases hx : x.1 ∈ data.χ '' {y : MorseModel (m + 1) | morseNorm (m + 1) y < data.R}
  · rw [morseCollarTopLevel_eq_on_chart hk c ε r data x hx]
    exact le_max_left 0 ((r ^ 2 - ‖posPart hk (data.χ.symm x.1)‖ ^ 2) / 2)
  · rw [morseCollarTopLevel_eq_zero hk c ε r data x hx]

theorem morseCollarTopLevel_le {m k : ℕ} (hk : k ≤ m + 1) (c ε r : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    {f₀ : M → ℝ} (data : MorseChart (m + 1) k hk c I f₀)
    (x : LevelSetSpace f (c - ε)) :
    morseCollarTopLevel hk c ε r data x ≤ r ^ 2 / 2 := by
  by_cases hx : x.1 ∈ data.χ '' {y : MorseModel (m + 1) | morseNorm (m + 1) y < data.R}
  · rw [morseCollarTopLevel_eq_on_chart hk c ε r data x hx]
    exact max_le (div_nonneg (sq_nonneg r) (by norm_num)) (by
      have hpos : 0 ≤ ‖posPart hk (data.χ.symm x.1)‖ ^ 2 := sq_nonneg _
      nlinarith only [hpos])
  · rw [morseCollarTopLevel_eq_zero hk c ε r data x hx]
    exact div_nonneg (sq_nonneg r) (by norm_num)

theorem isOpen_morseCollarChartSet {m k : ℕ} (hk : k ≤ m + 1) (c ε : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    {f₀ : M → ℝ} (data : MorseChart (m + 1) k hk c I f₀) :
    IsOpen (morseCollarChartSet hk c ε data : Set (LevelSetSpace f (c - ε))) := by
  have hnorm : Continuous (fun y : MorseModel (m + 1) => morseNorm (m + 1) y) := by
    dsimp [morseNorm]
    exact continuous_norm.comp (PiLp.continuous_toLp (p := (2 : ENNReal))
      (β := fun _ : Fin (m + 1) => ℝ))
  have hU : IsOpen {y : MorseModel (m + 1) | morseNorm (m + 1) y < data.R} :=
    isOpen_lt hnorm continuous_const
  have hχopen : IsOpen (data.χ '' {y : MorseModel (m + 1) | morseNorm (m + 1) y < data.R}) :=
    isOpen_chiBallImage data.χ data.R (fun y hy => data.closedBall_subset_source y (le_of_lt hy))
  dsimp [morseCollarChartSet]
  exact hχopen.preimage continuous_subtype_val

theorem morseCollarTopLevel_eq_zero_of_posPart_norm {m k : ℕ} (hk : k ≤ m + 1) (c ε r : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    {f₀ : M → ℝ} (data : MorseChart (m + 1) k hk c I f₀)
    (x : LevelSetSpace f (c - ε))
    (hx : x.1 ∈ data.χ '' {y : MorseModel (m + 1) | morseNorm (m + 1) y < data.R})
    (hpos : r ^ 2 ≤ ‖posPart hk (data.χ.symm x.1)‖ ^ 2) :
    morseCollarTopLevel hk c ε r data x = 0 := by
  rw [morseCollarTopLevel_eq_on_chart hk c ε r data x hx]
  have hle : (r ^ 2 - ‖posPart hk (data.χ.symm x.1)‖ ^ 2) / 2 ≤ 0 := by
    nlinarith only [hpos]
  exact max_eq_left hle

noncomputable def morseCollarChartBallHomeo {m k : ℕ} (hk : k ≤ m + 1) (c : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H}
    {f₀ : M → ℝ} (data : MorseChart (m + 1) k hk c I f₀) :
    {y : MorseModel (m + 1) | morseNorm (m + 1) y ≤ data.R} ≃ₜ
      (data.χ '' {y : MorseModel (m + 1) | morseNorm (m + 1) y ≤ data.R}) := by
  let _ : CompactSpace {y : MorseModel (m + 1) | morseNorm (m + 1) y ≤ data.R} :=
    (isCompact_iff_compactSpace (s := {y : MorseModel (m + 1) | morseNorm (m + 1) y ≤ data.R})).mp
      (isCompact_morseCollarClosedBall (m := m) data.R)
  let e : {y : MorseModel (m + 1) | morseNorm (m + 1) y ≤ data.R} ≃
      (data.χ '' {y : MorseModel (m + 1) | morseNorm (m + 1) y ≤ data.R}) :=
    { toFun := fun y => ⟨data.χ y.1, ⟨y.1, y.2, rfl⟩⟩
      invFun := fun z => ⟨data.χ.symm z.1, by
        rcases z.2 with ⟨w, hw, hwz⟩
        have hsrc : w ∈ data.χ.source := data.closedBall_subset_source w hw
        have hz : data.χ.symm z.1 = w := by
          rw [← hwz]
          exact data.χ.left_inv hsrc
        rw [hz]
        exact hw⟩
      left_inv := by
        intro y
        apply Subtype.ext
        exact data.χ.left_inv (data.closedBall_subset_source y.1 y.2)
      right_inv := by
        intro z
        apply Subtype.ext
        rcases z.2 with ⟨w, hw, hwz⟩
        have hsrc : w ∈ data.χ.source := data.closedBall_subset_source w hw
        change data.χ (data.χ.symm z.1) = z.1
        rw [← hwz]
        exact data.χ.right_inv (data.χ.map_source hsrc) }
  exact Continuous.homeoOfEquivCompactToT2 (f := e) (by
    have hcont : Continuous (fun y : {y : MorseModel (m + 1) | morseNorm (m + 1) y ≤ data.R} =>
        data.χ y.1) := by
      have hcont' : ContinuousOn data.χ {y : MorseModel (m + 1) | morseNorm (m + 1) y ≤ data.R} := by
        exact data.χ.continuousOn_toFun.mono (fun y hy => data.closedBall_subset_source y hy)
      exact continuousOn_univ.mp (hcont'.comp continuous_subtype_val.continuousOn (by
        intro y hy
        exact y.2))
    exact Continuous.subtype_mk hcont (fun y => ⟨y.1, y.2, rfl⟩))

theorem eventually_morseCollarTopLevel_eq_zero_of_chartBoundary {m k : ℕ} (hk : k ≤ m + 1)
    (c ε r : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hε : 0 < ε)
    (hεr : Real.sqrt (2 * ε + 2 * r ^ 2) < data.R)
    (x : LevelSetSpace f (c - ε))
    (hx : x.1 ∉ data.χ '' {y : MorseModel (m + 1) | morseNorm (m + 1) y < data.R})
    (hcl : x.1 ∈ closure (data.χ '' {y : MorseModel (m + 1) | morseNorm (m + 1) y < data.R})) :
    ∀ᶠ y in nhds x, morseCollarTopLevel hk c ε r data y = 0 := by
  let S : Set M := data.χ '' {y : MorseModel (m + 1) | morseNorm (m + 1) y ≤ data.R}
  have hmem : x.1 ∈ S := by
    have hclosed : IsClosed S := by
      have hcomp : IsCompact ({y : MorseModel (m + 1) | morseNorm (m + 1) y ≤ data.R}) :=
        isCompact_morseCollarClosedBall (m := m) data.R
      have hsrc : ∀ y ∈ ({y : MorseModel (m + 1) | morseNorm (m + 1) y ≤ data.R} :
          Set (MorseModel (m + 1))), y ∈ data.χ.source := by
        intro y hy
        exact data.closedBall_subset_source y hy
      exact IsCompact.image_of_continuousOn hcomp (data.χ.continuousOn_toFun.mono
        (fun y hy => hsrc y hy)) |>.isClosed
    have hsub : data.χ '' {y : MorseModel (m + 1) | morseNorm (m + 1) y < data.R} ⊆ S := by
      intro y hy
      rcases hy with ⟨w, hw, hwy⟩
      exact ⟨w, (show morseNorm (m + 1) w ≤ data.R from le_of_lt hw), hwy⟩
    exact ((closure_mono hsub).trans hclosed.closure_subset) hcl
  let φ : {y : MorseModel (m + 1) | morseNorm (m + 1) y ≤ data.R} ≃ₜ
      (data.χ '' {y : MorseModel (m + 1) | morseNorm (m + 1) y ≤ data.R}) :=
    morseCollarChartBallHomeo (hk := hk) (c := c) (data := data)
  let O : Set {y : MorseModel (m + 1) | morseNorm (m + 1) y ≤ data.R} :=
    {y : {y : MorseModel (m + 1) | morseNorm (m + 1) y ≤ data.R} |
      Real.sqrt (2 * ε + 2 * r ^ 2) < morseNorm (m + 1) y.1}
  have hO : O ∈ nhds (φ.invFun ⟨x.1, hmem⟩) := by
    have hlt : Real.sqrt (2 * ε + 2 * r ^ 2) < morseNorm (m + 1) (φ.invFun ⟨x.1, hmem⟩).1 := by
      have hwR : data.R ≤ morseNorm (m + 1) (φ.invFun ⟨x.1, hmem⟩).1 := by
        by_contra hnot
        have hwlt : morseNorm (m + 1) (φ.invFun ⟨x.1, hmem⟩).1 < data.R := lt_of_not_ge hnot
        have hwχ : data.χ ((φ.invFun ⟨x.1, hmem⟩).1) = x.1 := by
          exact congrArg Subtype.val (φ.right_inv ⟨x.1, hmem⟩)
        exact hx ⟨(φ.invFun ⟨x.1, hmem⟩).1, hwlt, hwχ⟩
      have hle : morseNorm (m + 1) (φ.invFun ⟨x.1, hmem⟩).1 ≤ data.R :=
        (φ.invFun ⟨x.1, hmem⟩).2
      have hnorm : morseNorm (m + 1) (φ.invFun ⟨x.1, hmem⟩).1 = data.R :=
        le_antisymm hle hwR
      rw [hnorm]
      exact hεr
    exact IsOpen.mem_nhds (isOpen_lt continuous_const (by
      dsimp [morseNorm]
      exact (continuous_norm.comp (PiLp.continuous_toLp (p := (2 : ENNReal))
        (β := fun _ : Fin (m + 1) => ℝ))).comp continuous_subtype_val)) hlt
  have hpre : φ.invFun ⁻¹' O ∈ nhds (⟨x.1, hmem⟩ : S) :=
    φ.continuous_invFun.continuousAt.preimage_mem_nhds hO
  rcases (mem_nhds_subtype S ⟨x.1, hmem⟩ (φ.invFun ⁻¹' O)).mp hpre with ⟨u, hu, husub⟩
  refine Filter.mem_of_superset
    (continuous_subtype_val.continuousAt.preimage_mem_nhds hu) (by
      intro y hy
      by_cases hychart : y.1 ∈ data.χ '' {z : MorseModel (m + 1) | morseNorm (m + 1) z < data.R}
      · have hyimage : y.1 ∈ S := by
          rcases hychart with ⟨w, hw, hwy⟩
          exact ⟨w, (show morseNorm (m + 1) w ≤ data.R from le_of_lt hw), hwy⟩
        have hO' : φ.invFun ⟨y.1, hyimage⟩ ∈ O := by
          exact husub (by
            change y.1 ∈ u
            simpa using hy)
        change morseCollarTopLevel hk c ε r data y = 0
        rw [morseCollarTopLevel_eq_on_chart hk c ε r data y hychart]
        have hwbig : Real.sqrt (2 * ε + 2 * r ^ 2) < morseNorm (m + 1) (data.χ.symm y.1) := by
          have hφ : (φ.invFun ⟨y.1, hyimage⟩).1 = data.χ.symm y.1 := by
            dsimp [φ]
            rfl
          change Real.sqrt (2 * ε + 2 * r ^ 2) < morseNorm (m + 1) (φ.invFun ⟨y.1, hyimage⟩).1 at hO'
          rw [hφ] at hO'
          exact hO'
        have hpos : r ^ 2 ≤ ‖posPart hk (data.χ.symm y.1)‖ ^ 2 := by
          rcases hychart with ⟨w, hw, hwy⟩
          have hsrc : w ∈ data.χ.source := data.closedBall_subset_source w (le_of_lt hw)
          have hsymm : data.χ.symm y.1 = w := by
            rw [← hwy]
            exact data.χ.left_inv hsrc
          rw [hsymm]
          have hlevel : morseNormalForm hk c w = c - ε := by
            rw [← data.normalForm_on w (le_of_lt hw), hwy]
            exact y.2
          have hsplit := morseNormalForm_split hk c w
          have hnorm2 : morseNorm (m + 1) w ^ 2 = ‖posPart hk w‖ ^ 2 + ‖negPart hk w‖ ^ 2 := by
            simpa [add_comm] using (morseNorm_sq_eq_negPart_add_posPart hk w)
          have hle : ‖posPart hk w‖ ^ 2 - ‖negPart hk w‖ ^ 2 = -2 * ε := by
            rw [hsplit] at hlevel
            nlinarith only [hlevel]
          have hR2 : 2 * ε + 2 * r ^ 2 < morseNorm (m + 1) w ^ 2 := by
            have habs : |Real.sqrt (2 * ε + 2 * r ^ 2)| < |morseNorm (m + 1) w| := by
              rw [abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (norm_nonneg _)]
              simpa [hsymm] using hwbig
            have hsq : (Real.sqrt (2 * ε + 2 * r ^ 2)) ^ 2 < morseNorm (m + 1) w ^ 2 :=
              (sq_lt_sq).mpr habs
            rwa [Real.sq_sqrt (by nlinarith only [hε, sq_nonneg r])] at hsq
          nlinarith only [hle, hnorm2, hR2]
        have hle0 : (r ^ 2 - ‖posPart hk (data.χ.symm y.1)‖ ^ 2) / 2 ≤ 0 := by
          nlinarith only [hpos]
        exact max_eq_left hle0
      · change morseCollarTopLevel hk c ε r data y = 0
        exact morseCollarTopLevel_eq_zero hk c ε r data y hychart)

theorem continuous_morseCollarTopLevel {m k : ℕ} (hk : k ≤ m + 1) (c ε r : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hε : 0 < ε)
    (hεr : Real.sqrt (2 * ε + 2 * r ^ 2) < data.R) :
    Continuous (morseCollarTopLevel hk c ε r data : LevelSetSpace f (c - ε) → ℝ) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x.1 ∈ data.χ '' {y : MorseModel (m + 1) | morseNorm (m + 1) y < data.R}
  · have hsrc : x.1 ∈ data.χ.target := by
      rcases hx with ⟨w, hw, hwx⟩
      rw [← hwx]
      exact data.χ.map_source (data.closedBall_subset_source w (le_of_lt hw))
    have hsymm : ContinuousAt data.χ.symm x.1 := by
      exact (data.χ.continuousOn_invFun x.1 hsrc).continuousAt
        (IsOpen.mem_nhds data.χ.open_target hsrc)
    have h1 : ContinuousAt (fun y : LevelSetSpace f (c - ε) => data.χ.symm y.1) x :=
      hsymm.comp continuous_subtype_val.continuousAt
    have h2 : ContinuousAt (fun y : LevelSetSpace f (c - ε) =>
        ‖posPart hk (data.χ.symm y.1)‖ ^ 2) x := by
      exact ((continuous_norm.continuousAt.comp (continuous_posPart hk).continuousAt).comp h1).pow 2
    have hf : ContinuousAt (fun y : LevelSetSpace f (c - ε) =>
        (r ^ 2 - ‖posPart hk (data.χ.symm y.1)‖ ^ 2) / 2) x := by
      exact (continuousAt_const.sub h2).div continuousAt_const (by norm_num : (2 : ℝ) ≠ 0)
    have hg : ContinuousAt (fun y : LevelSetSpace f (c - ε) =>
        max 0 ((r ^ 2 - ‖posPart hk (data.χ.symm y.1)‖ ^ 2) / 2)) x :=
      continuousAt_const.max hf
    refine hg.congr_of_eventuallyEq ?_
    have hxopen : x ∈ morseCollarChartSet hk c ε data := hx
    exact Filter.mem_of_superset ((isOpen_morseCollarChartSet hk c ε data).mem_nhds hxopen) (by
      intro y hy
      change morseCollarTopLevel hk c ε r data y =
        max 0 ((r ^ 2 - ‖posPart hk (data.χ.symm y.1)‖ ^ 2) / 2)
      exact morseCollarTopLevel_eq_on_chart hk c ε r data y hy)
  · have hzero : morseCollarTopLevel hk c ε r data x = 0 :=
      morseCollarTopLevel_eq_zero hk c ε r data x hx
    change Filter.Tendsto (morseCollarTopLevel hk c ε r data) (nhds x)
      (nhds (morseCollarTopLevel hk c ε r data x))
    rw [hzero]
    exact Metric.tendsto_nhds.mpr (by
      intro δ hδ
      by_cases hcl : x.1 ∈ closure (data.χ '' {y : MorseModel (m + 1) |
          morseNorm (m + 1) y < data.R})
      · exact Filter.mem_of_superset
          (eventually_morseCollarTopLevel_eq_zero_of_chartBoundary (hk := hk) (c := c) (ε := ε)
            (r := r) (data := data) (hε := hε) (hεr := hεr) x hx hcl) (by
            intro y hy
            change morseCollarTopLevel hk c ε r data y = 0 at hy
            change dist (morseCollarTopLevel hk c ε r data y) 0 < δ
            rw [hy]
            simpa [Real.dist_eq] using hδ)
      · have hopen : IsOpen (closure (data.χ '' {y : MorseModel (m + 1) |
            morseNorm (m + 1) y < data.R}))ᶜ :=
          (isClosed_closure).isOpen_compl
        refine Filter.mem_of_superset
          (continuous_subtype_val.continuousAt.preimage_mem_nhds (hopen.mem_nhds hcl)) (by
            intro y hy
            have hychart : y.1 ∉ data.χ '' {z : MorseModel (m + 1) |
                morseNorm (m + 1) z < data.R} := by
              intro hyc
              exact hy (subset_closure hyc)
            change dist (morseCollarTopLevel hk c ε r data y) 0 < δ
            rw [morseCollarTopLevel_eq_zero (hk := hk) (c := c) (ε := ε) (r := r)
              (data := data) y hychart]
            simpa [Real.dist_eq] using hδ))

noncomputable def morseCollarLevelMap {m k : ℕ} (hk : k ≤ m + 1) (c ε r η : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    {f₀ : M → ℝ} (data : MorseChart (m + 1) k hk c I f₀)
    (x : LevelSetSpace f (c - ε)) (σ : ℝ) : ℝ :=
  -η + (morseCollarTopLevel hk c ε r data x + η) * (σ + η) / (r ^ 2 / 2 + ε + η)

theorem morseCollarLevelMap_boundary {m k : ℕ} (hk : k ≤ m + 1) (c ε r η : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    {f₀ : M → ℝ} (data : MorseChart (m + 1) k hk c I f₀)
    (x : LevelSetSpace f (c - ε)) :
    morseCollarLevelMap hk c ε r η data x (-η) = -η := by
  dsimp [morseCollarLevelMap]
  ring

theorem morseCollarLevelMap_top {m k : ℕ} (hk : k ≤ m + 1) (c ε r η : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    {f₀ : M → ℝ} (data : MorseChart (m + 1) k hk c I f₀)
    (hε : 0 < ε) (hη : 0 < η) (x : LevelSetSpace f (c - ε)) :
    morseCollarLevelMap hk c ε r η data x (r ^ 2 / 2 + ε) =
      morseCollarTopLevel hk c ε r data x := by
  dsimp [morseCollarLevelMap]
  have hden : r ^ 2 / 2 + ε + η ≠ 0 := by positivity
  calc
    -η + (morseCollarTopLevel hk c ε r data x + η) * (r ^ 2 / 2 + ε + η) / (r ^ 2 / 2 + ε + η)
        = -η + (morseCollarTopLevel hk c ε r data x + η) := by
          rw [div_eq_mul_inv, mul_assoc, mul_inv_cancel₀ hden, mul_one]
    _ = morseCollarTopLevel hk c ε r data x := by ring

theorem continuous_morseCollarLevelMap {m k : ℕ} (hk : k ≤ m + 1) (c ε r η : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    {f₀ : M → ℝ} (data : MorseChart (m + 1) k hk c I f₀)
    (hε : 0 < ε) (hη : 0 < η)
    (hTopCont : Continuous (morseCollarTopLevel hk c ε r data : LevelSetSpace f (c - ε) → ℝ)) :
    Continuous (fun p : LevelSetSpace f (c - ε) × ℝ =>
      morseCollarLevelMap hk c ε r η data p.1 p.2) := by
  dsimp [morseCollarLevelMap]
  have htop : Continuous (fun p : LevelSetSpace f (c - ε) × ℝ =>
      morseCollarTopLevel hk c ε r data p.1) :=
    hTopCont.comp continuous_fst
  have hσ : Continuous (fun p : LevelSetSpace f (c - ε) × ℝ => p.2) := continuous_snd
  have hden : Continuous (fun _ : LevelSetSpace f (c - ε) × ℝ => r ^ 2 / 2 + ε + η) := continuous_const
  have hconstη : Continuous (fun _ : LevelSetSpace f (c - ε) × ℝ => η) := continuous_const
  have hconstnegη : Continuous (fun _ : LevelSetSpace f (c - ε) × ℝ => -η) := continuous_const
  have hden0 : ∀ p : LevelSetSpace f (c - ε) × ℝ, r ^ 2 / 2 + ε + η ≠ 0 := by
    intro p
    positivity
  have hmain : Continuous (fun p : LevelSetSpace f (c - ε) × ℝ =>
      (morseCollarTopLevel hk c ε r data p.1 + η) * (p.2 + η) / (r ^ 2 / 2 + ε + η)) := by
    exact (((htop.add hconstη).mul (hσ.add hconstη)).div hden hden0)
  exact hconstnegη.add hmain

theorem morseCollarFlow_levelValue {n : ℕ} {H : Type} [TopologicalSpace H] {M : Type}
    [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
    (I : ModelWithCorners ℝ (MorseModel n) H) [I.Boundaryless]
    [IsManifold I (↑(⊤ : ℕ∞) : WithTop ℕ∞) M] (f : M → ℝ) (c ε r η : ℝ)
    (hε : 0 < ε)
    (hη : 0 ≤ η)
    (hf : ContMDiff I 𝓘(ℝ, ℝ) (↑(⊤ : ℕ∞) : WithTop ℕ∞) f)
    (v : (x : M) → TangentSpace I x)
    (hv : ContMDiff I (I.prod 𝓘(ℝ, MorseModel n)) ∞
      (fun x : M => (⟨x, v x⟩ : TangentBundle I M)))
    (hsupp : IsCompact (tsupport v))
    (hdfOn : ∀ x ∈ f ⁻¹' Set.Icc (c - ε - η) (c + r ^ 2 / 2),
      (NormedSpace.fromTangentSpace (f x)) ((mfderiv I 𝓘(ℝ, ℝ) f x) (v x)) = -1)
    (hrate : ∀ x,
      -1 ≤ (NormedSpace.fromTangentSpace (f x)) ((mfderiv I 𝓘(ℝ, ℝ) f x) (v x)) ∧
      (NormedSpace.fromTangentSpace (f x)) ((mfderiv I 𝓘(ℝ, ℝ) f x) (v x)) ≤ 0)
    {y : M} (hy : f y ∈ Set.Icc (c - ε - η) (c + r ^ 2 / 2)) :
    f (curveAt v (exists_globalIntegralCurve_of_compactSupport v hv hsupp) y (f y - c + ε)) = c - ε := by
  let hcomplete : ∀ x : M, ∃ γ : ℝ → M, γ 0 = x ∧ IsMIntegralCurve γ v :=
    exists_globalIntegralCurve_of_compactSupport v hv hsupp
  let σ : ℝ := f y - c + ε
  have hσ : σ ∈ Set.Icc (-η) (r ^ 2 / 2 + ε) := by
    dsimp [σ]
    constructor <;> linarith [hy.1, hy.2]
  by_cases hσ0 : 0 ≤ σ
  · have hstay : ∀ s ∈ Set.Icc (0 : ℝ) σ, curveAt v hcomplete y s ∈ f ⁻¹' Set.Icc (c - ε - η) (c + r ^ 2 / 2) := by
      intro s hs
      have hrb := f_rate_bounds_of_integralCurve f hf v hrate
        (hγ := curveAt_integralCurve v hcomplete y) (t := s) hs.1
      have hlo : c - ε - η ≤ f (curveAt v hcomplete y s) := by
        have hle : c - ε - η ≤ f y - s := by
          have hsle : s ≤ σ := hs.2
          have hσeq : σ = f y - c + ε := rfl
          nlinarith only [hy.1, hsle, hσeq, hη]
        exact le_trans hle (by simpa [curveAt_zero v hcomplete y] using hrb.1)
      have hhi : f (curveAt v hcomplete y s) ≤ c + r ^ 2 / 2 := by
        exact le_trans (by simpa [curveAt_zero v hcomplete y] using hrb.2) hy.2
      change c - ε - η ≤ f (curveAt v hcomplete y s) ∧ f (curveAt v hcomplete y s) ≤ c + r ^ 2 / 2
      exact ⟨hlo, hhi⟩
    have heq := f_eq_sub_of_integralCurve_on_strip (I := I) f hf v hdfOn
      (hγ := curveAt_integralCurve v hcomplete y) (t := σ) hσ0 hstay
    have hmain : f (curveAt v hcomplete y σ) = f y - σ := by
      simpa [curveAt_zero v hcomplete y] using heq
    dsimp [σ] at hmain ⊢
    linarith
  · have hback : f (curveAt v hcomplete y σ) = f y - σ := by
      let s : ℝ := -σ
      have hs0 : 0 ≤ s := by dsimp [s]; linarith
      have hstay : ∀ t ∈ Set.Icc (0 : ℝ) s,
          curveAt v hcomplete y (-t) ∈ f ⁻¹' Set.Icc (c - ε - η) (c + r ^ 2 / 2) := by
        intro t ht
        have hrb := f_rate_bounds_of_integralCurve_back f hf v hrate
          (hγ := curveAt_integralCurve v hcomplete y) (t := t) ht.1
        have hlo : c - ε - η ≤ f (curveAt v hcomplete y (-t)) := by
          exact le_trans hy.1 (by simpa [curveAt_zero v hcomplete y] using hrb.1)
        have hhi : f (curveAt v hcomplete y (-t)) ≤ c + r ^ 2 / 2 := by
          have htle : t ≤ -σ := ht.2
          have hσeq : σ = f y - c + ε := rfl
          have hσeq' : -σ = c - ε - f y := by rw [hσeq]; ring
          have hle : f y + t ≤ c - ε := by
            have htle' : t ≤ c - ε - f y := by
              rw [← hσeq']
              exact htle
            linarith [htle']
          exact le_trans (le_trans (by simpa [curveAt_zero v hcomplete y] using hrb.2) hle)
            (by nlinarith only [hε, sq_nonneg r])
        change c - ε - η ≤ f (curveAt v hcomplete y (-t)) ∧ f (curveAt v hcomplete y (-t)) ≤ c + r ^ 2 / 2
        exact ⟨hlo, hhi⟩
      have heq := f_add_of_integralCurve_back (I := I) f hf v hdfOn
        (hγ := curveAt_integralCurve v hcomplete y) (t := s) hs0 hstay
      have hmain : f (curveAt v hcomplete y (-s)) = f y + s := by
        simpa [curveAt_zero v hcomplete y] using heq
      have hneg : -s = σ := by dsimp [s]; ring
      have hmain' : f (curveAt v hcomplete y σ) = f y - σ := by
        calc
          f (curveAt v hcomplete y σ) = f y + s := by simpa only [hneg] using hmain
          _ = f y - σ := by rw [show s = -σ by linarith [hneg]]; ring
      have hσeq : σ = f y - c + ε := rfl
      nlinarith only [hmain', hσeq]
    have hσeq : σ = f y - c + ε := rfl
    nlinarith only [hback, hσeq]

theorem morseCollarFlow_valueOnStrip {n : ℕ} {H : Type} [TopologicalSpace H] {M : Type}
    [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
    (I : ModelWithCorners ℝ (MorseModel n) H) [I.Boundaryless]
    [IsManifold I (↑(⊤ : ℕ∞) : WithTop ℕ∞) M] (f : M → ℝ) (c ε r η : ℝ)
    (hf : ContMDiff I 𝓘(ℝ, ℝ) (↑(⊤ : ℕ∞) : WithTop ℕ∞) f)
    (v : (x : M) → TangentSpace I x)
    (hv : ContMDiff I (I.prod 𝓘(ℝ, MorseModel n)) ∞
      (fun x : M => (⟨x, v x⟩ : TangentBundle I M)))
    (hsupp : IsCompact (tsupport v))
    (hdfOn : ∀ x ∈ f ⁻¹' Set.Icc (c - ε - η) (c + r ^ 2 / 2),
      (NormedSpace.fromTangentSpace (f x)) ((mfderiv I 𝓘(ℝ, ℝ) f x) (v x)) = -1)
    (hrate : ∀ x,
      -1 ≤ (NormedSpace.fromTangentSpace (f x)) ((mfderiv I 𝓘(ℝ, ℝ) f x) (v x)) ∧
      (NormedSpace.fromTangentSpace (f x)) ((mfderiv I 𝓘(ℝ, ℝ) f x) (v x)) ≤ 0)
    {y : M} (hy : f y ∈ Set.Icc (c - ε - η) (c + r ^ 2 / 2))
    {t : ℝ} (ht : f y - (c + r ^ 2 / 2) ≤ t) (ht' : t ≤ f y - (c - ε - η)) :
    f (curveAt v (exists_globalIntegralCurve_of_compactSupport v hv hsupp) y t) = f y - t := by
  let hcomplete : ∀ x : M, ∃ γ : ℝ → M, γ 0 = x ∧ IsMIntegralCurve γ v :=
    exists_globalIntegralCurve_of_compactSupport v hv hsupp
  by_cases ht0 : 0 ≤ t
  · have hstay : ∀ s ∈ Set.Icc (0 : ℝ) t, curveAt v hcomplete y s ∈ f ⁻¹' Set.Icc (c - ε - η) (c + r ^ 2 / 2) := by
      intro s hs
      have hrb := f_rate_bounds_of_integralCurve f hf v hrate
        (hγ := curveAt_integralCurve v hcomplete y) (t := s) hs.1
      have hlo : c - ε - η ≤ f (curveAt v hcomplete y s) := by
        have hle : c - ε - η ≤ f y - s := by
          have hsle : s ≤ t := hs.2
          have htge : f y - t ≤ f y - s := by linarith
          linarith [hy.1, ht, htge]
        exact le_trans hle (by simpa [curveAt_zero v hcomplete y] using hrb.1)
      have hhi : f (curveAt v hcomplete y s) ≤ c + r ^ 2 / 2 := by
        exact le_trans (by simpa [curveAt_zero v hcomplete y] using hrb.2) hy.2
      change c - ε - η ≤ f (curveAt v hcomplete y s) ∧ f (curveAt v hcomplete y s) ≤ c + r ^ 2 / 2
      exact ⟨hlo, hhi⟩
    have heq := f_eq_sub_of_integralCurve_on_strip (I := I) f hf v hdfOn
      (hγ := curveAt_integralCurve v hcomplete y) (t := t) ht0 hstay
    simpa [curveAt_zero v hcomplete y] using heq
  · let s : ℝ := -t
    have hs0 : 0 ≤ s := by dsimp [s]; linarith
    have hstay : ∀ u ∈ Set.Icc (0 : ℝ) s, curveAt v hcomplete y (-u) ∈ f ⁻¹' Set.Icc (c - ε - η) (c + r ^ 2 / 2) := by
      intro u hu
      have hrb := f_rate_bounds_of_integralCurve_back f hf v hrate
        (hγ := curveAt_integralCurve v hcomplete y) (t := u) hu.1
      have hlo : c - ε - η ≤ f (curveAt v hcomplete y (-u)) := by
        exact le_trans hy.1 (by simpa [curveAt_zero v hcomplete y] using hrb.1)
      have hhi : f (curveAt v hcomplete y (-u)) ≤ c + r ^ 2 / 2 := by
        have hule : u ≤ -t := by simpa [s] using hu.2
        have htle : f y + u ≤ f y - t := by
          linarith
        have hmain : f (curveAt v hcomplete y (-u)) ≤ f y + u := by
          simpa [curveAt_zero v hcomplete y] using hrb.2
        have hb : f y - t ≤ c + r ^ 2 / 2 := by linarith [ht']
        linarith
      change c - ε - η ≤ f (curveAt v hcomplete y (-u)) ∧ f (curveAt v hcomplete y (-u)) ≤ c + r ^ 2 / 2
      exact ⟨hlo, hhi⟩
    have heq := f_add_of_integralCurve_back (I := I) f hf v hdfOn
      (hγ := curveAt_integralCurve v hcomplete y) (t := s) hs0 hstay
    have hmain : f (curveAt v hcomplete y (-s)) = f y + s := by
      simpa [curveAt_zero v hcomplete y] using heq
    have hneg : -s = t := by dsimp [s]; ring
    have hmain' : f (curveAt v hcomplete y t) = f y - t := by
      calc
        f (curveAt v hcomplete y t) = f y + s := by simpa only [hneg] using hmain
        _ = f y - t := by rw [show s = -t by linarith [hneg]]; ring
    exact hmain'

theorem morseCollarLevelMap_mem {m k : ℕ} (hk : k ≤ m + 1) (c ε r η : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    {f₀ : M → ℝ} (data : MorseChart (m + 1) k hk c I f₀)
    (hε : 0 < ε) (hη : 0 ≤ η)
    (x : LevelSetSpace f (c - ε)) (σ : ℝ)
    (hσ : σ ∈ Set.Icc (-η) (r ^ 2 / 2 + ε)) :
    morseCollarLevelMap hk c ε r η data x σ ∈ Set.Icc (-η) (r ^ 2 / 2) := by
  dsimp [morseCollarLevelMap]
  have hT : 0 ≤ morseCollarTopLevel hk c ε r data x :=
    morseCollarTopLevel_nonneg hk c ε r data x
  have hTle : morseCollarTopLevel hk c ε r data x ≤ r ^ 2 / 2 :=
    morseCollarTopLevel_le hk c ε r data x
  have hden : 0 < r ^ 2 / 2 + ε + η := by
    have h1 : 0 ≤ r ^ 2 / 2 := div_nonneg (sq_nonneg r) (by norm_num)
    have h2 : 0 < ε + η := by nlinarith only [hε, hη]
    nlinarith only [h1, h2]
  have hσlo : -η ≤ σ := hσ.1
  have hσhi : σ ≤ r ^ 2 / 2 + ε := hσ.2
  constructor
  · have hnum : 0 ≤ (morseCollarTopLevel hk c ε r data x + η) * (σ + η) := by
      have h1 : 0 ≤ morseCollarTopLevel hk c ε r data x + η := by nlinarith only [hT, hη]
      have h2 : 0 ≤ σ + η := by nlinarith only [hσlo, hη]
      exact mul_nonneg h1 h2
    have hdiv : 0 ≤ (morseCollarTopLevel hk c ε r data x + η) * (σ + η) / (r ^ 2 / 2 + ε + η) :=
      div_nonneg hnum (le_of_lt hden)
    nlinarith
  · have hnumle : (morseCollarTopLevel hk c ε r data x + η) * (σ + η) ≤
      (r ^ 2 / 2 + η) * (r ^ 2 / 2 + ε + η) := by
      have h1 : morseCollarTopLevel hk c ε r data x + η ≤ r ^ 2 / 2 + η := by
        nlinarith only [hTle, hη]
      have h2 : 0 ≤ σ + η := by nlinarith only [hσlo, hη]
      have h3 : σ + η ≤ r ^ 2 / 2 + ε + η := by nlinarith only [hσhi]
      have h4 : 0 ≤ r ^ 2 / 2 + ε + η := le_of_lt hden
      nlinarith only [h1, h2, h3, h4, hTle, hT, hη]
    have hmain : -η + (morseCollarTopLevel hk c ε r data x + η) * (σ + η) / (r ^ 2 / 2 + ε + η) ≤
        r ^ 2 / 2 := by
      have hsub : (morseCollarTopLevel hk c ε r data x + η) * (σ + η) / (r ^ 2 / 2 + ε + η) ≤
          r ^ 2 / 2 + η := by
        exact (div_le_iff₀ hden).mpr hnumle
      linarith
    exact hmain

theorem morseCollarLevelMap_le_top {m k : ℕ} (hk : k ≤ m + 1) (c ε r η : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    {f₀ : M → ℝ} (data : MorseChart (m + 1) k hk c I f₀)
    (hε : 0 < ε) (hη : 0 ≤ η)
    (x : LevelSetSpace f (c - ε)) (σ : ℝ)
    (hσ : σ ∈ Set.Icc (-η) (r ^ 2 / 2 + ε)) :
    morseCollarLevelMap hk c ε r η data x σ ≤ morseCollarTopLevel hk c ε r data x := by
  dsimp [morseCollarLevelMap]
  have hden : 0 < r ^ 2 / 2 + ε + η := by
    have h1 : 0 ≤ r ^ 2 / 2 := div_nonneg (sq_nonneg r) (by norm_num)
    nlinarith only [h1, hε, hη]
  have hσ' : σ + η ≤ r ^ 2 / 2 + ε + η := by nlinarith only [hσ.2]
  have hT : 0 ≤ morseCollarTopLevel hk c ε r data x := morseCollarTopLevel_nonneg hk c ε r data x
  have hnumle : (morseCollarTopLevel hk c ε r data x + η) * (σ + η) ≤
      (morseCollarTopLevel hk c ε r data x + η) * (r ^ 2 / 2 + ε + η) := by
    exact mul_le_mul_of_nonneg_left hσ' (by nlinarith only [hT, hη])
  have hdivle : (morseCollarTopLevel hk c ε r data x + η) * (σ + η) / (r ^ 2 / 2 + ε + η) ≤
      morseCollarTopLevel hk c ε r data x + η := by
    exact (div_le_iff₀ hden).mpr (by nlinarith only [hnumle])
  nlinarith only [hdivle]

theorem morseCollarLevelMap_nonpos_of_top_zero {m k : ℕ} (hk : k ≤ m + 1) (c ε r η : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    {f₀ : M → ℝ} (data : MorseChart (m + 1) k hk c I f₀)
    (hε : 0 < ε) (hη : 0 ≤ η)
    (x : LevelSetSpace f (c - ε)) (σ : ℝ)
    (hσ : σ ∈ Set.Icc (-η) (r ^ 2 / 2 + ε))
    (hTop : morseCollarTopLevel hk c ε r data x = 0) :
    morseCollarLevelMap hk c ε r η data x σ ≤ 0 := by
  dsimp [morseCollarLevelMap]
  rw [hTop]
  have hden : 0 < r ^ 2 / 2 + ε + η := by
    have h1 : 0 ≤ r ^ 2 / 2 := div_nonneg (sq_nonneg r) (by norm_num)
    nlinarith only [h1, hε, hη]
  have hσ' : σ + η ≤ r ^ 2 / 2 + ε + η := by nlinarith only [hσ.2]
  have hnumle : (0 + η) * (σ + η) ≤ (0 + η) * (r ^ 2 / 2 + ε + η) := by
    exact mul_le_mul_of_nonneg_left hσ' (by simpa using hη)
  have hdivle : (0 + η) * (σ + η) / (r ^ 2 / 2 + ε + η) ≤ 0 + η := by
    exact (div_le_iff₀ hden).mpr (by nlinarith only [hnumle])
  linarith

noncomputable def morseCollarMap {m k : ℕ} (hk : k ≤ m + 1) (c ε r η : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} [I.Boundaryless]
    [IsManifold I (↑(⊤ : ℕ∞) : WithTop ℕ∞) M] {f : M → ℝ}
    {f₀ : M → ℝ} (data : MorseChart (m + 1) k hk c I f₀)
    (hf : ContMDiff I 𝓘(ℝ, ℝ) (↑(⊤ : ℕ∞) : WithTop ℕ∞) f)
    (hε : 0 < ε) (hη : 0 ≤ η)
    (v : (x : M) → TangentSpace I x)
    (hv : ContMDiff I (I.prod 𝓘(ℝ, MorseModel (m + 1))) ∞
      (fun x : M => (⟨x, v x⟩ : TangentBundle I M)))
    (hsupp : IsCompact (tsupport v))
    (hdfOn : ∀ x ∈ f ⁻¹' Set.Icc (c - ε - η) (c + r ^ 2 / 2),
      (NormedSpace.fromTangentSpace (f x)) ((mfderiv I 𝓘(ℝ, ℝ) f x) (v x)) = -1)
    (hrate : ∀ x,
      -1 ≤ (NormedSpace.fromTangentSpace (f x)) ((mfderiv I 𝓘(ℝ, ℝ) f x) (v x)) ∧
      (NormedSpace.fromTangentSpace (f x)) ((mfderiv I 𝓘(ℝ, ℝ) f x) (v x)) ≤ 0)
    (y : SublevelSpace f (c + r ^ 2 / 2)) : M :=
  by
  classical
  exact if hlow : f y.1 ≤ c - ε - η then y.1 else
    let σ : ℝ := f y.1 - c + ε
    let x : LevelSetSpace f (c - ε) := ⟨curveAt v
      (exists_globalIntegralCurve_of_compactSupport v hv hsupp) y.1 σ, by
      simpa [σ] using (morseCollarFlow_levelValue (I := I) f c ε r η hε hη hf v hv hsupp
        hdfOn hrate (by
          constructor
          · exact le_of_not_ge hlow
          · exact y.2) )⟩
    curveAt v (exists_globalIntegralCurve_of_compactSupport v hv hsupp) x.1
      (-morseCollarLevelMap hk c ε r η data x σ)

theorem morseCollarMap_of_low {m k : ℕ} (hk : k ≤ m + 1) (c ε r η : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} [I.Boundaryless]
    [IsManifold I (↑(⊤ : ℕ∞) : WithTop ℕ∞) M] {f : M → ℝ}
    {f₀ : M → ℝ} (data : MorseChart (m + 1) k hk c I f₀)
    (hf : ContMDiff I 𝓘(ℝ, ℝ) (↑(⊤ : ℕ∞) : WithTop ℕ∞) f)
    (hε : 0 < ε) (hη : 0 ≤ η)
    (v : (x : M) → TangentSpace I x)
    (hv : ContMDiff I (I.prod 𝓘(ℝ, MorseModel (m + 1))) ∞
      (fun x : M => (⟨x, v x⟩ : TangentBundle I M)))
    (hsupp : IsCompact (tsupport v))
    (hdfOn : ∀ x ∈ f ⁻¹' Set.Icc (c - ε - η) (c + r ^ 2 / 2),
      (NormedSpace.fromTangentSpace (f x)) ((mfderiv I 𝓘(ℝ, ℝ) f x) (v x)) = -1)
    (hrate : ∀ x,
      -1 ≤ (NormedSpace.fromTangentSpace (f x)) ((mfderiv I 𝓘(ℝ, ℝ) f x) (v x)) ∧
      (NormedSpace.fromTangentSpace (f x)) ((mfderiv I 𝓘(ℝ, ℝ) f x) (v x)) ≤ 0)
    (y : SublevelSpace f (c + r ^ 2 / 2))
    (hy : f y.1 ≤ c - ε - η) :
    morseCollarMap hk c ε r η data hf hε hη v hv hsupp hdfOn hrate y = y.1 := by
  dsimp [morseCollarMap]
  rw [dite_eq_left hy]

theorem morseCollarMap_of_strip {m k : ℕ} (hk : k ≤ m + 1) (c ε r η : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} [I.Boundaryless]
    [IsManifold I (↑(⊤ : ℕ∞) : WithTop ℕ∞) M] {f : M → ℝ}
    {f₀ : M → ℝ} (data : MorseChart (m + 1) k hk c I f₀)
    (hf : ContMDiff I 𝓘(ℝ, ℝ) (↑(⊤ : ℕ∞) : WithTop ℕ∞) f)
    (hε : 0 < ε) (hη : 0 ≤ η)
    (v : (x : M) → TangentSpace I x)
    (hv : ContMDiff I (I.prod 𝓘(ℝ, MorseModel (m + 1))) ∞
      (fun x : M => (⟨x, v x⟩ : TangentBundle I M)))
    (hsupp : IsCompact (tsupport v))
    (hdfOn : ∀ x ∈ f ⁻¹' Set.Icc (c - ε - η) (c + r ^ 2 / 2),
      (NormedSpace.fromTangentSpace (f x)) ((mfderiv I 𝓘(ℝ, ℝ) f x) (v x)) = -1)
    (hrate : ∀ x,
      -1 ≤ (NormedSpace.fromTangentSpace (f x)) ((mfderiv I 𝓘(ℝ, ℝ) f x) (v x)) ∧
      (NormedSpace.fromTangentSpace (f x)) ((mfderiv I 𝓘(ℝ, ℝ) f x) (v x)) ≤ 0)
    (y : SublevelSpace f (c + r ^ 2 / 2))
    (hy : c - ε - η ≤ f y.1) :
    morseCollarMap hk c ε r η data hf hε hη v hv hsupp hdfOn hrate y =
      curveAt v (exists_globalIntegralCurve_of_compactSupport v hv hsupp) y.1
        (f y.1 - c + ε - morseCollarLevelMap hk c ε r η data
          (⟨curveAt v (exists_globalIntegralCurve_of_compactSupport v hv hsupp) y.1 (f y.1 - c + ε), by
            exact (morseCollarFlow_levelValue (I := I) f c ε r η hε hη hf v hv hsupp hdfOn hrate (by
              constructor
              · exact hy
              · exact y.2))⟩) (f y.1 - c + ε)) := by
  dsimp [morseCollarMap]
  by_cases hstrict : c - ε - η < f y.1
  · rw [dite_eq_right (not_le_of_gt hstrict)]
    have hv1 : ContMDiff I (I.prod 𝓘(ℝ, MorseModel (m + 1))) (1 : WithTop ℕ∞)
        (fun x : M => (⟨x, v x⟩ : TangentBundle I M)) :=
      hv.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ ∞)
    let hcomplete : ∀ x : M, ∃ γ : ℝ → M, γ 0 = x ∧ IsMIntegralCurve γ v :=
      exists_globalIntegralCurve_of_compactSupport v hv hsupp
    let σ : ℝ := f y.1 - c + ε
    let L : ℝ := morseCollarLevelMap hk c ε r η data
      (⟨curveAt v hcomplete y.1 σ, by
        exact (morseCollarFlow_levelValue (I := I) f c ε r η hε hη hf v hv hsupp hdfOn hrate (by
          constructor
          · exact hy
          · exact y.2))⟩) σ
    have hh := curveAt_add v hv1 hcomplete y.1 σ (-L)
    have hz : σ + (-L) = σ - L := by ring
    rw [hz] at hh
    simpa [σ, L] using hh.symm
  · have hle : f y.1 ≤ c - ε - η := le_of_not_gt hstrict
    rw [dite_eq_left hle]
    have htime : f y.1 - c + ε - morseCollarLevelMap hk c ε r η data
        (⟨curveAt v (exists_globalIntegralCurve_of_compactSupport v hv hsupp) y.1 (f y.1 - c + ε), by
          exact (morseCollarFlow_levelValue (I := I) f c ε r η hε hη hf v hv hsupp hdfOn hrate (by
            constructor
            · exact hy
            · exact y.2))⟩) (f y.1 - c + ε) = 0 := by
      dsimp [morseCollarLevelMap]
      have hσ : f y.1 - c + ε = -η := by linarith
      have hσ0 : f y.1 - c + ε + η = 0 := by linarith
      simp [hσ]
    rw [htime]
    exact (curveAt_zero v (exists_globalIntegralCurve_of_compactSupport v hv hsupp) y.1).symm

theorem morseCollarMap_value {m k : ℕ} (hk : k ≤ m + 1) (c ε r η : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} [I.Boundaryless]
    [IsManifold I (↑(⊤ : ℕ∞) : WithTop ℕ∞) M] {f : M → ℝ}
    {f₀ : M → ℝ} (data : MorseChart (m + 1) k hk c I f₀)
    (hf : ContMDiff I 𝓘(ℝ, ℝ) (↑(⊤ : ℕ∞) : WithTop ℕ∞) f)
    (hε : 0 < ε) (hη : 0 < η)
    (v : (x : M) → TangentSpace I x)
    (hv : ContMDiff I (I.prod 𝓘(ℝ, MorseModel (m + 1))) ∞
      (fun x : M => (⟨x, v x⟩ : TangentBundle I M)))
    (hsupp : IsCompact (tsupport v))
    (hdfOn : ∀ x ∈ f ⁻¹' Set.Icc (c - ε - η) (c + r ^ 2 / 2),
      (NormedSpace.fromTangentSpace (f x)) ((mfderiv I 𝓘(ℝ, ℝ) f x) (v x)) = -1)
    (hrate : ∀ x,
      -1 ≤ (NormedSpace.fromTangentSpace (f x)) ((mfderiv I 𝓘(ℝ, ℝ) f x) (v x)) ∧
      (NormedSpace.fromTangentSpace (f x)) ((mfderiv I 𝓘(ℝ, ℝ) f x) (v x)) ≤ 0)
    (y : SublevelSpace f (c + r ^ 2 / 2))
    (hy : c - ε - η ≤ f y.1) :
    f (morseCollarMap hk c ε r η data hf hε (le_of_lt hη) v hv hsupp hdfOn hrate y) =
      c - ε + morseCollarLevelMap hk c ε r η data
        (⟨curveAt v (exists_globalIntegralCurve_of_compactSupport v hv hsupp) y.1 (f y.1 - c + ε), by
          exact (morseCollarFlow_levelValue (I := I) f c ε r η hε (le_of_lt hη) hf v hv hsupp hdfOn hrate (by
            constructor
            · exact hy
            · exact y.2))⟩) (f y.1 - c + ε) := by
  let hcomplete : ∀ x : M, ∃ γ : ℝ → M, γ 0 = x ∧ IsMIntegralCurve γ v :=
    exists_globalIntegralCurve_of_compactSupport v hv hsupp
  let σ : ℝ := f y.1 - c + ε
  let L : ℝ := morseCollarLevelMap hk c ε r η data
    (⟨curveAt v hcomplete y.1 σ, by
      exact (morseCollarFlow_levelValue (I := I) f c ε r η hε (le_of_lt hη) hf v hv hsupp hdfOn hrate (by
        constructor
        · exact hy
        · exact y.2))⟩) σ
  have hmap : morseCollarMap hk c ε r η data hf hε (le_of_lt hη) v hv hsupp hdfOn hrate y =
      curveAt v hcomplete y.1 (σ - L) := by
    simpa [σ, L] using (morseCollarMap_of_strip hk c ε r η data hf hε (le_of_lt hη) v hv hsupp
      hdfOn hrate y hy)
  have hσ : σ ∈ Set.Icc (-η) (r ^ 2 / 2 + ε) := by
    dsimp [σ]
    constructor
    · linarith [hy]
    · change f y.1 - c + ε ≤ r ^ 2 / 2 + ε
      have hy2 : f y.1 ≤ c + r ^ 2 / 2 := y.2
      linarith
  have hLmem : L ∈ Set.Icc (-η) (r ^ 2 / 2) := by
    dsimp [L]
    exact morseCollarLevelMap_mem hk c ε r η data hε (le_of_lt hη) _ σ hσ
  have ht : f y.1 - (c + r ^ 2 / 2) ≤ σ - L := by
    have hLle : L ≤ r ^ 2 / 2 := hLmem.2
    dsimp [σ]
    nlinarith only [hε, hLle]
  have ht' : σ - L ≤ f y.1 - (c - ε - η) := by
    have hLge : -η ≤ L := hLmem.1
    dsimp [σ]
    nlinarith only [hLge]
  have hval : f (curveAt v hcomplete y.1 (σ - L)) = f y.1 - (σ - L) :=
    morseCollarFlow_valueOnStrip (I := I) f c ε r η hf v hv hsupp hdfOn hrate
      (by
        constructor
        · exact hy
        · exact y.2) ht ht'
  rw [hmap]
  rw [hval]
  dsimp [σ, L]
  linarith

theorem morseCollarMap_mem_lower_of_top_zero {m k : ℕ} (hk : k ≤ m + 1) (c ε r η : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} [I.Boundaryless]
    [IsManifold I (↑(⊤ : ℕ∞) : WithTop ℕ∞) M] {f : M → ℝ}
    {f₀ : M → ℝ} (data : MorseChart (m + 1) k hk c I f₀)
    (hf : ContMDiff I 𝓘(ℝ, ℝ) (↑(⊤ : ℕ∞) : WithTop ℕ∞) f)
    (hε : 0 < ε) (hη : 0 < η)
    (v : (x : M) → TangentSpace I x)
    (hv : ContMDiff I (I.prod 𝓘(ℝ, MorseModel (m + 1))) ∞
      (fun x : M => (⟨x, v x⟩ : TangentBundle I M)))
    (hsupp : IsCompact (tsupport v))
    (hdfOn : ∀ x ∈ f ⁻¹' Set.Icc (c - ε - η) (c + r ^ 2 / 2),
      (NormedSpace.fromTangentSpace (f x)) ((mfderiv I 𝓘(ℝ, ℝ) f x) (v x)) = -1)
    (hrate : ∀ x,
      -1 ≤ (NormedSpace.fromTangentSpace (f x)) ((mfderiv I 𝓘(ℝ, ℝ) f x) (v x)) ∧
      (NormedSpace.fromTangentSpace (f x)) ((mfderiv I 𝓘(ℝ, ℝ) f x) (v x)) ≤ 0)
    (y : SublevelSpace f (c + r ^ 2 / 2))
    (hy : c - ε - η ≤ f y.1)
    (hTop : morseCollarTopLevel hk c ε r data
      (⟨curveAt v (exists_globalIntegralCurve_of_compactSupport v hv hsupp) y.1 (f y.1 - c + ε), by
        exact (morseCollarFlow_levelValue (I := I) f c ε r η hε (le_of_lt hη) hf v hv hsupp hdfOn hrate (by
          constructor
          · exact hy
          · exact y.2))⟩) = 0) :
    f (morseCollarMap hk c ε r η data hf hε (le_of_lt hη) v hv hsupp hdfOn hrate y) ≤ c - ε := by
  have hval := morseCollarMap_value hk c ε r η data hf hε hη v hv hsupp hdfOn hrate y hy
  have hσ : f y.1 - c + ε ∈ Set.Icc (-η) (r ^ 2 / 2 + ε) := by
    constructor
    · linarith [hy]
    · change f y.1 - c + ε ≤ r ^ 2 / 2 + ε
      have hy2 : f y.1 ≤ c + r ^ 2 / 2 := by
        exact y.2
      nlinarith only [hy2]
  have hL := morseCollarLevelMap_nonpos_of_top_zero hk c ε r η data hε (le_of_lt hη)
    (⟨curveAt v (exists_globalIntegralCurve_of_compactSupport v hv hsupp) y.1 (f y.1 - c + ε), by
      exact (morseCollarFlow_levelValue (I := I) f c ε r η hε (le_of_lt hη) hf v hv hsupp hdfOn hrate (by
        constructor
        · exact hy
        · exact y.2))⟩) (f y.1 - c + ε) hσ hTop
  rw [hval]
  nlinarith

theorem morseCollarMap_mem_handle_of_chart {m k : ℕ} (hk : k ≤ m + 1) (c ε r η : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} [I.Boundaryless]
    [IsManifold I (↑(⊤ : ℕ∞) : WithTop ℕ∞) M] {f : M → ℝ}
    {f₀ : M → ℝ} (data : MorseChart (m + 1) k hk c I f₀)
    (hf : ContMDiff I 𝓘(ℝ, ℝ) (↑(⊤ : ℕ∞) : WithTop ℕ∞) f)
    (hε : 0 < ε) (hη : 0 < η)
    (v : (x : M) → TangentSpace I x)
    (hv : ContMDiff I (I.prod 𝓘(ℝ, MorseModel (m + 1))) ∞
      (fun x : M => (⟨x, v x⟩ : TangentBundle I M)))
    (hsupp : IsCompact (tsupport v))
    (hdfOn : ∀ x ∈ f ⁻¹' Set.Icc (c - ε - η) (c + r ^ 2 / 2),
      (NormedSpace.fromTangentSpace (f x)) ((mfderiv I 𝓘(ℝ, ℝ) f x) (v x)) = -1)
    (hrate : ∀ x,
      -1 ≤ (NormedSpace.fromTangentSpace (f x)) ((mfderiv I 𝓘(ℝ, ℝ) f x) (v x)) ∧
      (NormedSpace.fromTangentSpace (f x)) ((mfderiv I 𝓘(ℝ, ℝ) f x) (v x)) ≤ 0)
    (hf₀ : ∀ y : MorseModel (m + 1), morseNorm (m + 1) y ≤ data.R → f (data.χ y) = f₀ (data.χ y))
    (hflowChart : ∀ y : MorseModel (m + 1), y ∈ data.χ.source →
      ∀ t : ℝ, curveAt v (exists_globalIntegralCurve_of_compactSupport v hv hsupp) (data.χ y) t =
        data.χ (modelFlow hk t y))
    (y : SublevelSpace f (c + r ^ 2 / 2))
    (hy : c - ε - η ≤ f y.1)
    (hxball : curveAt v (exists_globalIntegralCurve_of_compactSupport v hv hsupp) y.1
        (f y.1 - c + ε) ∈ data.χ '' {y : MorseModel (m + 1) | morseNorm (m + 1) y < data.R})
    (hpos : 0 < ‖posPart hk (data.χ.symm (curveAt v
        (exists_globalIntegralCurve_of_compactSupport v hv hsupp) y.1 (f y.1 - c + ε)))‖)
    (hr2 : ‖posPart hk (data.χ.symm (curveAt v
        (exists_globalIntegralCurve_of_compactSupport v hv hsupp) y.1 (f y.1 - c + ε)))‖ ^ 2 ≤ r ^ 2)
    (hL0 : 0 ≤ morseCollarLevelMap hk c ε r η data
      (⟨curveAt v (exists_globalIntegralCurve_of_compactSupport v hv hsupp) y.1 (f y.1 - c + ε), by
        exact (morseCollarFlow_levelValue (I := I) f c ε r η hε (le_of_lt hη) hf v hv hsupp hdfOn hrate (by
          constructor
          · exact hy
          · exact y.2))⟩) (f y.1 - c + ε)) :
    morseCollarMap hk c ε r η data hf hε (le_of_lt hη) v hv hsupp hdfOn hrate y ∈
      data.χ '' (modelHandle hk ε r : Set (MorseModel (m + 1))) := by
  let hcomplete : ∀ x : M, ∃ γ : ℝ → M, γ 0 = x ∧ IsMIntegralCurve γ v :=
    exists_globalIntegralCurve_of_compactSupport v hv hsupp
  let σ : ℝ := f y.1 - c + ε
  let x : LevelSetSpace f (c - ε) := ⟨curveAt v hcomplete y.1 σ, by
    simpa [σ] using (morseCollarFlow_levelValue (I := I) f c ε r η hε (le_of_lt hη) hf v hv hsupp
      hdfOn hrate (by
        constructor
        · exact hy
        · exact y.2))⟩
  let L : ℝ := morseCollarLevelMap hk c ε r η data x σ
  have hv1 : ContMDiff I (I.prod 𝓘(ℝ, MorseModel (m + 1))) (1 : WithTop ℕ∞)
      (fun x : M => (⟨x, v x⟩ : TangentBundle I M)) :=
    hv.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ ∞)
  have hmap : morseCollarMap hk c ε r η data hf hε (le_of_lt hη) v hv hsupp hdfOn hrate y =
      curveAt v hcomplete x.1 (-L) := by
    have hmap' : morseCollarMap hk c ε r η data hf hε (le_of_lt hη) v hv hsupp hdfOn hrate y =
        curveAt v hcomplete y.1 (σ - L) := by
      simpa [σ, L] using (morseCollarMap_of_strip hk c ε r η data hf hε (le_of_lt hη) v hv hsupp
        hdfOn hrate y hy)
    rw [hmap']
    have hh := curveAt_add v hv1 hcomplete y.1 σ (-L)
    have hz : σ + (-L) = σ - L := by ring
    rw [hz] at hh
    simpa [x] using hh
  have hxball' : x.1 ∈ data.χ '' {y : MorseModel (m + 1) | morseNorm (m + 1) y < data.R} := by
    simpa [x, σ] using hxball
  let z : MorseModel (m + 1) := data.χ.symm x.1
  have hnormz : morseNorm (m + 1) z ≤ data.R := by
    rcases hxball' with ⟨w, hw, hwx⟩
    have hsrc0 : w ∈ data.χ.source := data.closedBall_subset_source w (le_of_lt hw)
    dsimp [z]
    have hsymm : data.χ.symm x.1 = w := by
      rw [← hwx]
      exact data.χ.left_inv hsrc0
    rw [hsymm]
    exact le_of_lt hw
  have hχz : data.χ z = x.1 := by
    dsimp [z]
    exact data.χ.right_inv (by
      rcases hxball' with ⟨w, hw, hwx⟩
      have hsrc0 : w ∈ data.χ.source := data.closedBall_subset_source w (le_of_lt hw)
      rw [← hwx]
      exact data.χ.map_source hsrc0)
  have hzlevel : morseNormalForm hk c z = c - ε := by
    have hfx : f x.1 = c - ε := x.2
    have hfz : f x.1 = morseNormalForm hk c z := by
      rw [← hχz]
      rw [hf₀ z hnormz]
      rw [data.normalForm_on z hnormz]
    rw [← hfz]
    exact hfx
  have hsrcx : z ∈ data.χ.source := data.closedBall_subset_source z hnormz
  have hflow := hflowChart z hsrcx (-L)
  have himg : curveAt v hcomplete x.1 (-L) = data.χ (modelFlow hk (-L) z) := by
    rw [← hχz]
    exact hflow
  rw [hmap]
  rw [himg]
  refine ⟨modelFlow hk (-L) z, ?_, rfl⟩
  have hL0' : 0 ≤ L := by
    simpa [L, x, σ] using hL0
  have hpos' : 0 < ‖posPart hk z‖ := by
    simpa [z, x, σ] using hpos
  have hLle : L ≤ (r ^ 2 - ‖posPart hk z‖ ^ 2) / 2 := by
    have hσ : σ ∈ Set.Icc (-η) (r ^ 2 / 2 + ε) := by
      dsimp [σ]
      constructor
      · linarith [hy]
      · have hy2 : f y.1 ≤ c + r ^ 2 / 2 := by
          exact y.2
        nlinarith only [hy2]
    have hLtop := morseCollarLevelMap_le_top hk c ε r η data hε (le_of_lt hη) x σ hσ
    have hTop : morseCollarTopLevel hk c ε r data x = (r ^ 2 - ‖posPart hk z‖ ^ 2) / 2 := by
      have hchart : x ∈ morseCollarChartSet hk c ε data := by
        dsimp [morseCollarChartSet]
        simpa [x, σ] using hxball
      have htop := morseCollarTopLevel_eq_on_chart hk c ε r data x hchart
      have hnonneg : 0 ≤ (r ^ 2 - ‖posPart hk z‖ ^ 2) / 2 := by
        have hr2' : ‖posPart hk z‖ ^ 2 ≤ r ^ 2 := by
          simpa [z, x, σ] using hr2
        exact div_nonneg (sub_nonneg.mpr hr2') (by norm_num)
      rw [htop]
      have hmax : max 0 ((r ^ 2 - ‖posPart hk z‖ ^ 2) / 2) = (r ^ 2 - ‖posPart hk z‖ ^ 2) / 2 :=
        max_eq_right hnonneg
      rw [hmax]
    rw [hTop] at hLtop
    exact hLtop
  exact modelFlow_mem_handle_of_up_le hk c ε r hzlevel hL0' hLle hpos'

theorem morseCollarMap_mem_sharpUnion {m k : ℕ} (hk : k ≤ m + 1) (c ε r η : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} [I.Boundaryless]
    [IsManifold I (↑(⊤ : ℕ∞) : WithTop ℕ∞) M] {f : M → ℝ}
    {f₀ : M → ℝ} (data : MorseChart (m + 1) k hk c I f₀)
    (hf : ContMDiff I 𝓘(ℝ, ℝ) (↑(⊤ : ℕ∞) : WithTop ℕ∞) f)
    (hε : 0 < ε) (hη : 0 < η) (hr : 0 < r)
    (v : (x : M) → TangentSpace I x)
    (hv : ContMDiff I (I.prod 𝓘(ℝ, MorseModel (m + 1))) ∞
      (fun x : M => (⟨x, v x⟩ : TangentBundle I M)))
    (hsupp : IsCompact (tsupport v))
    (hdfOn : ∀ x ∈ f ⁻¹' Set.Icc (c - ε - η) (c + r ^ 2 / 2),
      (NormedSpace.fromTangentSpace (f x)) ((mfderiv I 𝓘(ℝ, ℝ) f x) (v x)) = -1)
    (hrate : ∀ x,
      -1 ≤ (NormedSpace.fromTangentSpace (f x)) ((mfderiv I 𝓘(ℝ, ℝ) f x) (v x)) ∧
      (NormedSpace.fromTangentSpace (f x)) ((mfderiv I 𝓘(ℝ, ℝ) f x) (v x)) ≤ 0)
    (hf₀ : ∀ y : MorseModel (m + 1), morseNorm (m + 1) y ≤ data.R → f (data.χ y) = f₀ (data.χ y))
    (hflowChart : ∀ y : MorseModel (m + 1), y ∈ data.χ.source →
      ∀ t : ℝ, curveAt v (exists_globalIntegralCurve_of_compactSupport v hv hsupp) (data.χ y) t =
        data.χ (modelFlow hk t y))
    (y : SublevelSpace f (c + r ^ 2 / 2)) :
    morseCollarMap hk c ε r η data hf hε (le_of_lt hη) v hv hsupp hdfOn hrate y ∈
      sublevel f (c - ε) ∪ Set.range (handleEmbedding hk c ε r data) := by
  by_cases hlow : f y.1 ≤ c - ε - η
  · have hm := morseCollarMap_of_low hk c ε r η data hf hε (le_of_lt hη) v hv hsupp hdfOn hrate y hlow
    rw [hm]
    exact Or.inl (by change f y.1 ≤ c - ε; nlinarith only [hlow, hε, hη])
  · have hnotlow : c - ε - η < f y.1 := lt_of_not_ge hlow
    have hy : c - ε - η ≤ f y.1 := le_of_lt hnotlow
    let hcomplete : ∀ x : M, ∃ γ : ℝ → M, γ 0 = x ∧ IsMIntegralCurve γ v :=
      exists_globalIntegralCurve_of_compactSupport v hv hsupp
    let σ : ℝ := f y.1 - c + ε
    let x : LevelSetSpace f (c - ε) := ⟨curveAt v hcomplete y.1 σ, by
      simpa [σ] using (morseCollarFlow_levelValue (I := I) f c ε r η hε (le_of_lt hη) hf v hv hsupp
        hdfOn hrate (by
          constructor
          · exact hy
          · exact y.2))⟩
    let L : ℝ := morseCollarLevelMap hk c ε r η data x σ
    by_cases hTop0 : morseCollarTopLevel hk c ε r data x = 0
    · have hmem := morseCollarMap_mem_lower_of_top_zero hk c ε r η data hf hε hη v hv hsupp hdfOn hrate
        y hy hTop0
      exact Or.inl hmem
    · have hToppos : 0 < morseCollarTopLevel hk c ε r data x := by
        have hT0 := morseCollarTopLevel_nonneg hk c ε r data x
        exact lt_of_le_of_ne hT0 (Ne.symm hTop0)
      have hxball : x.1 ∈ data.χ '' {y : MorseModel (m + 1) | morseNorm (m + 1) y < data.R} := by
        by_contra hx
        have hz := morseCollarTopLevel_eq_zero hk c ε r data x hx
        exact (ne_of_gt hToppos) hz
      have hchart : x ∈ morseCollarChartSet hk c ε data := by
        dsimp [morseCollarChartSet]
        exact hxball
      have htop := morseCollarTopLevel_eq_on_chart hk c ε r data x hchart
      let z : MorseModel (m + 1) := data.χ.symm x.1
      have hr2 : ‖posPart hk z‖ ^ 2 ≤ r ^ 2 := by
        have htop' : 0 < max 0 ((r ^ 2 - ‖posPart hk z‖ ^ 2) / 2) := by
          rw [← htop]
          exact hToppos
        have hA : 0 < (r ^ 2 - ‖posPart hk z‖ ^ 2) / 2 := by
          by_contra hA
          have hmax : max 0 ((r ^ 2 - ‖posPart hk z‖ ^ 2) / 2) = 0 := by
            exact max_eq_left (le_of_not_gt hA)
          nlinarith only [htop', hmax]
        nlinarith
      by_cases hpos : 0 < ‖posPart hk z‖
      · by_cases hL0 : 0 ≤ L
        · have hmem := morseCollarMap_mem_handle_of_chart hk c ε r η data hf hε hη v hv hsupp hdfOn hrate
            hf₀ hflowChart y hy hxball hpos hr2 (by simpa [L, x, σ] using hL0)
          have hrange : Set.range (handleEmbedding hk c ε r data) =
              data.χ '' (modelHandle hk ε r : Set (MorseModel (m + 1))) := by
            change Set.range (data.χ ∘ modelHandleMap hk ε r) =
              data.χ '' (modelHandle hk ε r : Set (MorseModel (m + 1)))
            rw [Set.range_comp]
            rw [modelHandleMap_range hk ε r hε hr]
          rw [hrange]
          exact Or.inr hmem
        · have hval := morseCollarMap_value hk c ε r η data hf hε hη v hv hsupp hdfOn hrate y hy
          have hLneg : L < 0 := lt_of_not_ge hL0
          have hlt : f (morseCollarMap hk c ε r η data hf hε (le_of_lt hη) v hv hsupp hdfOn hrate y) < c - ε := by
            rw [hval]
            nlinarith
          exact Or.inl (le_of_lt hlt)
      · have hzpos0 : ‖posPart hk z‖ = 0 := le_antisymm (le_of_not_gt hpos) (norm_nonneg _)
        have hnormz : morseNorm (m + 1) z ≤ data.R := by
          rcases hxball with ⟨w, hw, hwx⟩
          have hsrc0 : w ∈ data.χ.source := data.closedBall_subset_source w (le_of_lt hw)
          dsimp [z]
          have hsymm : data.χ.symm x.1 = w := by
            rw [← hwx]
            exact data.χ.left_inv hsrc0
          rw [hsymm]
          exact le_of_lt hw
        have hχz : data.χ z = x.1 := by
          dsimp [z]
          exact data.χ.right_inv (by
            rcases hxball with ⟨w, hw, hwx⟩
            have hsrc0 : w ∈ data.χ.source := data.closedBall_subset_source w (le_of_lt hw)
            rw [← hwx]
            exact data.χ.map_source hsrc0)
        have hzlevel : morseNormalForm hk c z = c - ε := by
          have hfx : f x.1 = c - ε := x.2
          have hfz : f x.1 = morseNormalForm hk c z := by
            rw [← hχz]
            rw [hf₀ z hnormz]
            rw [data.normalForm_on z hnormz]
          rw [← hfz]
          exact hfx
        have hzhandle : z ∈ modelHandle hk ε r := by
          dsimp [modelHandle]
          constructor
          · have hzpos0' : ‖posPart hk z‖ ^ 2 = 0 := by nlinarith only [hzpos0]
            nlinarith only [hzpos0', sq_nonneg r]
          · have hzsplit := morseNormalForm_split hk c z
            have hnegeq : ‖negPart hk z‖ ^ 2 = ‖posPart hk z‖ ^ 2 + 2 * ε := by
              nlinarith only [hzsplit, hzlevel]
            nlinarith only [hzpos0, hnegeq]
        have hxhandle : x.1 ∈ data.χ '' (modelHandle hk ε r : Set (MorseModel (m + 1))) := by
          refine ⟨z, hzhandle, ?_⟩
          exact hχz
        have hflowstuck : modelFlow hk (-L) z = z := by
          dsimp [modelFlow]
          have hzpos0' : posPart hk z = 0 := norm_eq_zero.mp hzpos0
          rw [hzpos0']
          simp only [norm_zero, smul_zero]
          rw [← hzpos0']
          exact recombine_decompose hk z
        have hsrcx : z ∈ data.χ.source := data.closedBall_subset_source z hnormz
        have hflow := hflowChart z hsrcx (-L)
        have himg : curveAt v hcomplete x.1 (-L) = data.χ (modelFlow hk (-L) z) := by
          rw [← hχz]
          exact hflow
        have hmap : morseCollarMap hk c ε r η data hf hε (le_of_lt hη) v hv hsupp hdfOn hrate y =
            curveAt v hcomplete x.1 (-L) := by
          have hv1 : ContMDiff I (I.prod 𝓘(ℝ, MorseModel (m + 1))) (1 : WithTop ℕ∞)
              (fun x : M => (⟨x, v x⟩ : TangentBundle I M)) :=
            hv.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ ∞)
          have hmap' : morseCollarMap hk c ε r η data hf hε (le_of_lt hη) v hv hsupp hdfOn hrate y =
              curveAt v hcomplete y.1 (σ - L) := by
            simpa [σ, L] using (morseCollarMap_of_strip hk c ε r η data hf hε (le_of_lt hη) v hv hsupp
              hdfOn hrate y hy)
          rw [hmap']
          have hh := curveAt_add v hv1 hcomplete y.1 σ (-L)
          have hz : σ + (-L) = σ - L := by ring
          rw [hz] at hh
          simpa [x] using hh
        rw [hmap]
        rw [himg]
        rw [hflowstuck]
        rw [hχz]
        have hrange : Set.range (handleEmbedding hk c ε r data) =
            data.χ '' (modelHandle hk ε r : Set (MorseModel (m + 1))) := by
          change Set.range (data.χ ∘ modelHandleMap hk ε r) =
            data.χ '' (modelHandle hk ε r : Set (MorseModel (m + 1)))
          rw [Set.range_comp]
          rw [modelHandleMap_range hk ε r hε hr]
        rw [hrange]
        exact Or.inr (by exact hxhandle)

theorem modelFlow_isMIntegralCurveOn {n k : ℕ} (hk : k ≤ n) (y : MorseModel n) :
    IsMIntegralCurveOn (I := 𝓘(ℝ, MorseModel n)) (fun t : ℝ => modelFlow hk t y)
      (modelFlowField hk) {t : ℝ | posPart hk (modelFlow hk t y) ≠ 0} := by
  intro t ht
  have hder := hasDerivAt_modelFlow hk t y ht
  have hm := hder.hasFDerivAt.hasMFDerivAt
  exact hm.hasMFDerivWithinAt

theorem morseFlowInChart {m k : ℕ} (hk : k ≤ m + 1) (c : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} [I.Boundaryless]
    [IsManifold I (↑(⊤ : ℕ∞) : WithTop ℕ∞) M] {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (v : (x : M) → TangentSpace I x)
    (hv : ContMDiff I (I.prod 𝓘(ℝ, MorseModel (m + 1))) ∞
      (fun x : M => (⟨x, v x⟩ : TangentBundle I M)))
    (hsupp : IsCompact (tsupport v))
    (y : MorseModel (m + 1))
    {a b : ℝ} (ha : a < 0) (hb : 0 < b)
    (hchartField : ∀ t ∈ Set.Ioo a b,
      v (data.χ (modelFlow hk t y)) =
        mfderiv 𝓘(ℝ, MorseModel (m + 1)) I data.χ (modelFlow hk t y)
          (modelFlowField hk (modelFlow hk t y)))
    (hstay : ∀ t ∈ Set.Ioo a b, ‖modelFlow hk t y‖ < data.smoothRadius)
    (hpos : ∀ t ∈ Set.Ioo a b, posPart hk (modelFlow hk t y) ≠ 0) :
    ∀ t ∈ Set.Ioo a b,
      curveAt v (exists_globalIntegralCurve_of_compactSupport v hv hsupp) (data.χ y) t =
        data.χ (modelFlow hk t y) := by
  let hcomplete : ∀ x : M, ∃ γ : ℝ → M, γ 0 = x ∧ IsMIntegralCurve γ v :=
    exists_globalIntegralCurve_of_compactSupport v hv hsupp
  let γ : ℝ → M := curveAt v hcomplete (data.χ y)
  let β : ℝ → M := fun t => data.χ (modelFlow hk t y)
  have hγcur : IsMIntegralCurve γ v := curveAt_integralCurve v hcomplete (data.χ y)
  have hγOn : IsMIntegralCurveOn γ v (Set.Ioo a b) := hγcur.isMIntegralCurveOn _
  have hβOn : IsMIntegralCurveOn β v (Set.Ioo a b) := by
    intro t ht
    let w : TangentSpace 𝓘(ℝ, MorseModel (m + 1)) (modelFlow hk t y) :=
      (tangentSpaceModelContinuousLinearEquiv
        (I := 𝓘(ℝ, MorseModel (m + 1))) (modelFlow hk t y)).symm
          (modelFlowField hk (modelFlow hk t y))
    have hα : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, MorseModel (m + 1))
        (fun s : ℝ => modelFlow hk s y) t
        ((1 : ℝ →L[ℝ] ℝ).smulRight w) := by
      have hder := hasDerivAt_modelFlow hk t y (hpos t ht)
      refine (DifferentialGeometry.HasFDerivAt.hasMFDerivAt_model
        hder.hasFDerivAt).congr_mfderiv ?_
      apply tangentLinearMapToModel_injective
      rw [tangentLinearMapToModel_modelLinearMapToTangent]
      apply ContinuousLinearMap.ext
      intro s
      change s • modelFlowField hk (modelFlow hk t y) =
        s • modelFlowField hk (modelFlow hk t y)
      rfl
    have hball : modelFlow hk t y ∈ Metric.ball (0 : MorseModel (m + 1)) data.smoothRadius := by
      exact Metric.mem_ball.mpr (by
        simpa [dist_zero_right] using (hstay t ht))
    have hχat : ContMDiffAt 𝓘(ℝ, MorseModel (m + 1)) I (↑(⊤ : ℕ∞) : WithTop ℕ∞) data.χ
        (modelFlow hk t y) :=
      data.contMDiffOn.contMDiffAt (Metric.isOpen_ball.mem_nhds hball)
    have hχder : HasMFDerivAt 𝓘(ℝ, MorseModel (m + 1)) I data.χ (modelFlow hk t y)
        (mfderiv 𝓘(ℝ, MorseModel (m + 1)) I data.χ (modelFlow hk t y)) := by
      have hmd := hχat.mdifferentiableAt (by simp)
      exact hmd.hasMFDerivAt
    have hcomp := hχder.comp t hα
    have hchartField' : v (data.χ (modelFlow hk t y)) =
        mfderiv 𝓘(ℝ, MorseModel (m + 1)) I data.χ (modelFlow hk t y) w := by
      simpa only [w, tangentSpaceModelContinuousLinearEquiv_symm_apply] using
        hchartField t ht
    have hlineq : (mfderiv 𝓘(ℝ, MorseModel (m + 1)) I data.χ (modelFlow hk t y)).comp
        ((1 : ℝ →L[ℝ] ℝ).smulRight w) =
        (1 : ℝ →L[ℝ] ℝ).smulRight (v (data.χ (modelFlow hk t y))) := by
      apply ContinuousLinearMap.ext
      intro s
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
        one_apply_eq_self, map_smul, ← hchartField', ContinuousLinearMap.smulRight_apply,
        one_apply_eq_self]
    have hβder : HasMFDerivAt 𝓘(ℝ, ℝ) I β t
        ((1 : ℝ →L[ℝ] ℝ).smulRight (v (β t))) := by
      dsimp [β]
      exact hcomp.congr_mfderiv hlineq
    exact hβder.hasMFDerivWithinAt
  have hzero : γ 0 = β 0 := by
    dsimp [γ, β]
    rw [curveAt_zero v hcomplete (data.χ y)]
    rw [modelFlow_zero]
  have hv1 : ContMDiff I (I.prod 𝓘(ℝ, MorseModel (m + 1))) (1 : WithTop ℕ∞)
      (fun x : M => (⟨x, v x⟩ : TangentBundle I M)) :=
    hv.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ ∞)
  have ht₀ : (0 : ℝ) ∈ Set.Ioo a b := by constructor <;> linarith
  have hEq := isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless (t₀ := 0)
    (a := a) (b := b) ht₀ hv1 hγOn hβOn hzero
  intro t ht
  exact hEq ht

/-! ## Compression and smooth expansion along the flow -/

noncomputable def morseCompressLevel (c ε δ : ℝ) (t : ℝ) : ℝ :=
  if t ≤ c - ε - δ then t else c - ε - δ + (t - c + ε + δ) * δ / (2 * ε + δ)

noncomputable def morseCompressTime (c ε δ : ℝ) (t : ℝ) : ℝ :=
  t - morseCompressLevel c ε δ t

noncomputable def morseUncompressLevel (c ε δ : ℝ) (s : ℝ) : ℝ :=
  if s ≤ c - ε - δ then s else c - ε - δ + (s - c + ε + δ) * (2 * ε + δ) / δ

theorem morseCompressLevel_fixed {c ε δ t : ℝ} (ht : t ≤ c - ε - δ) :
    morseCompressLevel c ε δ t = t := by
  dsimp [morseCompressLevel]
  rw [ite_eq_left ht]

theorem morseCompressTime_zero {c ε δ t : ℝ} (ht : t ≤ c - ε - δ) :
    morseCompressTime c ε δ t = 0 := by
  dsimp [morseCompressTime]
  rw [morseCompressLevel_fixed ht]
  ring

theorem morseCompressLevel_top {c ε δ : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    morseCompressLevel c ε δ (c + ε) = c - ε := by
  dsimp [morseCompressLevel]
  rw [ite_eq_right]
  · field_simp [hδ.ne', hε.ne']
    ring
  · nlinarith

theorem morseCompressLevel_strictMono {c ε δ : ℝ} (hδ : 0 < δ) (hε : 0 < ε)
    {t₁ t₂ : ℝ} (ht₁ : c - ε - δ < t₁) (hlt : t₁ < t₂) :
    morseCompressLevel c ε δ t₁ < morseCompressLevel c ε δ t₂ := by
  dsimp [morseCompressLevel]
  rw [ite_eq_right (not_le_of_gt ht₁)]
  have ht₂' : c - ε - δ < t₂ := lt_of_le_of_lt (le_of_lt ht₁) hlt
  rw [ite_eq_right (not_le_of_gt ht₂')]
  have hden : 0 < 2 * ε + δ := by nlinarith only [hε, hδ]
  have hmain : (t₁ - c + ε + δ) * δ / (2 * ε + δ) < (t₂ - c + ε + δ) * δ / (2 * ε + δ) := by
    have hmul : (t₁ - c + ε + δ) * δ * (2 * ε + δ) < (t₂ - c + ε + δ) * δ * (2 * ε + δ) := by
      exact mul_lt_mul_of_pos_right
        (mul_lt_mul_of_pos_right (by nlinarith) hδ) hden
    exact (div_lt_div_iff₀ hden hden).mpr hmul
  nlinarith

theorem morseUncompressLevel_compressLevel {c ε δ t : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    morseUncompressLevel c ε δ (morseCompressLevel c ε δ t) = t := by
  by_cases htle : t ≤ c - ε - δ
  · rw [morseCompressLevel_fixed htle]
    dsimp [morseUncompressLevel]
    rw [ite_eq_left htle]
  · have htgt : c - ε - δ < t := lt_of_not_ge htle
    dsimp [morseCompressLevel, morseUncompressLevel]
    rw [ite_eq_right (not_le_of_gt htgt)]
    have htop : c - ε - δ < c - ε - δ + (t - c + ε + δ) * δ / (2 * ε + δ) := by
      have hden : 0 < 2 * ε + δ := by nlinarith only [hε, hδ]
      have hpos : 0 < (t - c + ε + δ) * δ / (2 * ε + δ) := by
        have hnum : 0 < (t - c + ε + δ) * δ := by nlinarith only [hδ, htgt]
        exact div_pos hnum hden
      nlinarith
    rw [ite_eq_right (not_le_of_gt htop)]
    field_simp [hδ.ne', hε.ne']
    ring

theorem morseCompressLevel_uncompressLevel {c ε δ s : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    morseCompressLevel c ε δ (morseUncompressLevel c ε δ s) = s := by
  by_cases hsle : s ≤ c - ε - δ
  · dsimp [morseUncompressLevel]
    rw [ite_eq_left hsle]
    rw [morseCompressLevel_fixed hsle]
  · have hsgt : c - ε - δ < s := lt_of_not_ge hsle
    dsimp [morseCompressLevel, morseUncompressLevel]
    rw [ite_eq_right (not_le_of_gt hsgt)]
    have htop : c - ε - δ < c - ε - δ + (s - c + ε + δ) * (2 * ε + δ) / δ := by
      have hnum : 0 < (s - c + ε + δ) * (2 * ε + δ) := by nlinarith only [hsgt, hε, hδ]
      have hpos : 0 < (s - c + ε + δ) * (2 * ε + δ) / δ := div_pos hnum hδ
      nlinarith
    rw [ite_eq_right (not_le_of_gt htop)]
    field_simp [hδ.ne', hε.ne']
    ring

theorem morseUncompressLevel_fixed {c ε δ s : ℝ} (hs : s ≤ c - ε - δ) :
    morseUncompressLevel c ε δ s = s := by
  dsimp [morseUncompressLevel]
  rw [ite_eq_left hs]

theorem morseUncompressLevel_top {c ε δ : ℝ} (hδ : 0 < δ) :
    morseUncompressLevel c ε δ (c - ε) = c + ε := by
  dsimp [morseUncompressLevel]
  rw [ite_eq_right]
  · field_simp [hδ.ne']
    ring
  · nlinarith

theorem morseUncompressLevel_strictMono {c ε δ : ℝ} (hδ : 0 < δ) (hε : 0 < ε)
    {s₁ s₂ : ℝ} (hs₁ : c - ε - δ < s₁) (hlt : s₁ < s₂) :
    morseUncompressLevel c ε δ s₁ < morseUncompressLevel c ε δ s₂ := by
  dsimp [morseUncompressLevel]
  rw [ite_eq_right (not_le_of_gt hs₁)]
  have hs₂ : c - ε - δ < s₂ := lt_of_le_of_lt (le_of_lt hs₁) hlt
  rw [ite_eq_right (not_le_of_gt hs₂)]
  have hden : 0 < δ := hδ
  have hmain : (s₁ - c + ε + δ) * (2 * ε + δ) / δ < (s₂ - c + ε + δ) * (2 * ε + δ) / δ := by
    have hmul : (s₁ - c + ε + δ) * (2 * ε + δ) * δ < (s₂ - c + ε + δ) * (2 * ε + δ) * δ := by
      exact mul_lt_mul_of_pos_right
        (mul_lt_mul_of_pos_right (by nlinarith) (by nlinarith only [hε, hδ])) hden
    exact (div_lt_div_iff₀ hden hden).mpr hmul
  nlinarith

theorem morseExpandTime {c ε δ : ℝ} (hδ : 0 < δ) {t : ℝ}
    (ht : c - ε - δ < t) :
    t - morseUncompressLevel c ε δ t = -(t - c + ε + δ) * (2 * ε) / δ := by
  dsimp [morseUncompressLevel]
  rw [ite_eq_right (not_le_of_gt ht)]
  field_simp [hδ.ne']
  ring

noncomputable def morseFarCutoff {m k : ℕ} (hk : k ≤ m + 1) (c : ℝ) (r ε' R₀ R₁ : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f) (x : M) : ℝ := by
  classical
  exact if x ∈ data.χ.target then
    max (Real.smoothStep r (r + ε') (‖posPart hk (data.χ.symm x)‖))
      (Real.smoothStep R₀ R₁ (morseNorm (m + 1) (data.χ.symm x)))
  else 1

theorem morseFarCutoff_mem {m k : ℕ} (hk : k ≤ m + 1) (c : ℝ) (r ε' R₀ R₁ : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f) (x : M) :
    morseFarCutoff hk c r ε' R₀ R₁ data x ∈ Set.Icc (0 : ℝ) 1 := by
  by_cases hx : x ∈ data.χ.target
  · dsimp [morseFarCutoff]
    rw [ite_eq_left hx]
    have hp := Real.smoothStep.mem_Icc r (r + ε') (‖posPart hk (data.χ.symm x)‖)
    have hn := Real.smoothStep.mem_Icc R₀ R₁ (morseNorm (m + 1) (data.χ.symm x))
    constructor
    · exact le_max_of_le_left hp.1
    · exact max_le hp.2 hn.2
  · dsimp [morseFarCutoff]
    rw [ite_eq_right hx]
    simp

theorem morseFarCutoff_eq_zero {m k : ℕ} (hk : k ≤ m + 1) (c : ℝ) (r ε' R₀ R₁ : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f) {x : M} (hx : x ∈ data.χ.target)
    (hr : ‖posPart hk (data.χ.symm x)‖ ≤ r) (hR : morseNorm (m + 1) (data.χ.symm x) ≤ R₀)
    (hε' : 0 < ε') (hR0 : R₀ < R₁) :
    morseFarCutoff hk c r ε' R₀ R₁ data x = 0 := by
  dsimp [morseFarCutoff]
  rw [ite_eq_left hx]
  have hp := Real.smoothStep.eq_zero (lt_add_of_pos_right r hε') hr
  have hn := Real.smoothStep.eq_zero hR0 hR
  rw [hp, hn]
  simp

theorem morseFarCutoff_eq_one {m k : ℕ} (hk : k ≤ m + 1) (c : ℝ) (r ε' R₀ R₁ : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f) {x : M}
    (hr : x ∈ data.χ.target → r + ε' ≤ ‖posPart hk (data.χ.symm x)‖)
    (hR : x ∈ data.χ.target → R₁ ≤ morseNorm (m + 1) (data.χ.symm x))
    (hε' : 0 < ε') (hR0 : R₀ < R₁) :
    morseFarCutoff hk c r ε' R₀ R₁ data x = 1 := by
  by_cases hx : x ∈ data.χ.target
  · dsimp [morseFarCutoff]
    rw [ite_eq_left hx]
    have hp := Real.smoothStep.eq_one (lt_add_of_pos_right r hε') (hr hx)
    have hn := Real.smoothStep.eq_one hR0 (hR hx)
    rw [hp, hn]
    simp
  · dsimp [morseFarCutoff]
    rw [ite_eq_right hx]

noncomputable def morseFarExpandTime (c ε δ : ℝ) (t : ℝ) : ℝ :=
  t - morseUncompressLevel c ε δ t

theorem morseFarExpandTime_zero {c ε δ t : ℝ} (ht : t ≤ c - ε - δ) :
    morseFarExpandTime c ε δ t = 0 := by
  dsimp [morseFarExpandTime]
  rw [morseUncompressLevel_fixed ht]
  ring

theorem morseFarExpandTime_eq {c ε δ t : ℝ} (hδ : 0 < δ)
    (ht : c - ε - δ < t) :
    morseFarExpandTime c ε δ t = -(t - c + ε + δ) * (2 * ε) / δ := by
  dsimp [morseFarExpandTime]
  rw [morseExpandTime hδ ht]

theorem morseFarExpandTime_le_zero {c ε δ t : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    morseFarExpandTime c ε δ t ≤ 0 := by
  by_cases htle : t ≤ c - ε - δ
  · rw [morseFarExpandTime_zero htle]
  · have htgt : c - ε - δ < t := lt_of_not_ge htle
    rw [morseFarExpandTime_eq hδ htgt]
    have hnum : -(t - c + ε + δ) * (2 * ε) ≤ 0 := by
      have hneg : -(t - c + ε + δ) ≤ 0 := by linarith
      have htwo : 0 ≤ 2 * ε := by nlinarith only [hε]
      exact mul_nonpos_of_nonpos_of_nonneg hneg htwo
    exact div_nonpos_of_nonpos_of_nonneg hnum (le_of_lt hδ)

theorem morseFarExpandTime_ge {c ε δ t : ℝ} (hδ : 0 < δ) (hε : 0 < ε)
    (ht' : t ≤ c - ε) :
    -(2 * ε) ≤ morseFarExpandTime c ε δ t := by
  by_cases htle : t ≤ c - ε - δ
  · rw [morseFarExpandTime_zero htle]
    nlinarith
  · have htgt : c - ε - δ < t := lt_of_not_ge htle
    rw [morseFarExpandTime_eq hδ htgt]
    have hmain : (t - c + ε + δ) * (2 * ε) / δ ≤ 2 * ε := by
      have hmul : (t - c + ε + δ) * (2 * ε) ≤ δ * (2 * ε) :=
        mul_le_mul_of_nonneg_right (by nlinarith only [ht']) (by nlinarith only [hε])
      exact (div_le_iff₀ hδ).mpr (by
        simpa [mul_comm, mul_left_comm, mul_assoc] using hmul)
    have hgoal : -(2 * ε) ≤ -(t - c + ε + δ) * (2 * ε) / δ := by
      field_simp [hδ.ne']
      nlinarith only [ht']
    exact hgoal

theorem morseFarExpandTime_top {c ε δ : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    morseFarExpandTime c ε δ (c - ε) = -(2 * ε) := by
  rw [morseFarExpandTime_eq hδ (by linarith : c - ε - δ < c - ε)]
  field_simp [hδ.ne']
  ring

noncomputable def morseFarExpandTimeSmooth (c ε δ ρ ρ' : ℝ) (t : ℝ) : ℝ :=
  Real.smoothTransition ((t - (c - ε - δ + ρ')) / ρ) * morseFarExpandTime c ε δ t

theorem morseFarExpandTimeSmooth_zero {c ε δ ρ ρ' t : ℝ} (hρ : 0 < ρ)
    (ht : t ≤ c - ε - δ + ρ') :
    morseFarExpandTimeSmooth c ε δ ρ ρ' t = 0 := by
  dsimp [morseFarExpandTimeSmooth]
  have harg : (t - (c - ε - δ + ρ')) / ρ ≤ 0 := by
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hρ)
  rw [Real.smoothTransition.zero_of_nonpos harg]
  ring

theorem morseFarExpandTimeSmooth_top {c ε δ ρ ρ' : ℝ} (hρ : 0 < ρ)
    (hε : 0 < ε) (hδ : 0 < δ) (hρρ' : ρ + ρ' ≤ δ) :
    morseFarExpandTimeSmooth c ε δ ρ ρ' (c - ε) = -(2 * ε) := by
  dsimp [morseFarExpandTimeSmooth]
  have harg : 1 ≤ (c - ε - (c - ε - δ + ρ')) / ρ := by
    rw [one_le_div hρ]
    nlinarith only [hρρ']
  rw [Real.smoothTransition.one_of_one_le harg]
  rw [morseFarExpandTime_top (c := c) (ε := ε) (δ := δ) hδ hε]
  ring

theorem contDiff_morseFarExpandTimeSmooth {c ε δ ρ ρ' : ℝ} (hρ : 0 < ρ) (hρ' : 0 < ρ')
    (hδ : 0 < δ) :
    ContDiff ℝ (⊤ : ℕ∞) (morseFarExpandTimeSmooth c ε δ ρ ρ') := by
  let U₁ : Set ℝ := {t : ℝ | t < c - ε - δ + ρ'}
  let U₂ : Set ℝ := {t : ℝ | c - ε - δ < t}
  have h₁ : ContDiffOn ℝ (⊤ : ℕ∞) (morseFarExpandTimeSmooth c ε δ ρ ρ') U₁ := by
    exact (contDiffOn_const : ContDiffOn ℝ (⊤ : ℕ∞) (fun _ : ℝ => (0 : ℝ)) U₁).congr
      (fun t ht => morseFarExpandTimeSmooth_zero hρ (le_of_lt ht))
  have h₂ : ContDiffOn ℝ (⊤ : ℕ∞) (morseFarExpandTimeSmooth c ε δ ρ ρ') U₂ := by
    have hlin : ∀ t ∈ U₂,
        morseFarExpandTimeSmooth c ε δ ρ ρ' t =
          Real.smoothTransition ((t - (c - ε - δ + ρ')) / ρ) * (-(t - c + ε + δ) * (2 * ε) / δ) := by
      intro t ht
      dsimp [morseFarExpandTimeSmooth]
      rw [morseFarExpandTime_eq (c := c) (ε := ε) (δ := δ) hδ ht]
    have hsm : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun t : ℝ => Real.smoothTransition ((t - (c - ε - δ + ρ')) / ρ) * (-(t - c + ε + δ) * (2 * ε) / δ)) U₂ := by
      fun_prop
    exact hsm.congr (fun t ht => hlin t ht)
  have hU₁open : IsOpen U₁ := by
    dsimp [U₁]
    exact isOpen_lt continuous_id continuous_const
  have hU₂open : IsOpen U₂ := by
    dsimp [U₂]
    exact isOpen_lt continuous_const continuous_id
  have hcover : U₁ ∪ U₂ = Set.univ := by
    ext t
    constructor
    · intro ht
      trivial
    · intro ht
      by_cases ht' : t < c - ε - δ + ρ'
      · exact Or.inl ht'
      · exact Or.inr (by
          have hge : c - ε - δ + ρ' ≤ t := le_of_not_gt ht'
          have hgt : c - ε - δ < c - ε - δ + ρ' := by linarith
          exact lt_of_lt_of_le hgt hge)
  have hUn : ContDiffOn ℝ (⊤ : ℕ∞) (morseFarExpandTimeSmooth c ε δ ρ ρ') (U₁ ∪ U₂) :=
    h₁.union_of_isOpen h₂ hU₁open hU₂open
  rw [hcover] at hUn
  exact contDiffOn_univ.mp hUn

theorem morseFarExpandTimeSmooth_levelMap_strictMono {c ε δ ρ ρ' : ℝ} (hρ : 0 < ρ)
    (hρ' : 0 < ρ') (hε : 0 < ε) (hδ : 0 < δ) {t₁ t₂ : ℝ} (hlt : t₁ < t₂) :
    t₁ - morseFarExpandTimeSmooth c ε δ ρ ρ' t₁ <
      t₂ - morseFarExpandTimeSmooth c ε δ ρ ρ' t₂ := by
  let β : ℝ → ℝ := fun t => Real.smoothTransition ((t - (c - ε - δ + ρ')) / ρ)
  let u : ℝ → ℝ := fun t => t - c + ε + δ
  have hβmem : ∀ t, β t ∈ Set.Icc (0 : ℝ) 1 := by
    intro t
    dsimp [β]
    exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hβmono : ∀ {s₁ s₂ : ℝ}, s₁ ≤ s₂ → β s₁ ≤ β s₂ := by
    intro s₁ s₂ hs
    dsimp [β]
    exact Real.smoothTransition.monotone
      (div_le_div_of_nonneg_right (by linarith : s₁ - (c - ε - δ + ρ') ≤ s₂ - (c - ε - δ + ρ'))
        (le_of_lt hρ))
  have hlin : ∀ {t : ℝ} (ht : c - ε - δ < t),
      morseFarExpandTimeSmooth c ε δ ρ ρ' t = -β t * u t * (2 * ε) / δ := by
    intro t ht
    dsimp [morseFarExpandTimeSmooth, β, u]
    rw [morseFarExpandTime_eq (c := c) (ε := ε) (δ := δ) hδ ht]
    ring
  have hLdeep : ∀ {t : ℝ} (ht : t ≤ c - ε - δ + ρ'),
      t - morseFarExpandTimeSmooth c ε δ ρ ρ' t = t := by
    intro t ht
    rw [morseFarExpandTimeSmooth_zero hρ ht]
    ring
  have hLcollar : ∀ {t : ℝ} (ht : c - ε - δ < t),
      t - morseFarExpandTimeSmooth c ε δ ρ ρ' t = t + β t * u t * (2 * ε) / δ := by
    intro t ht
    rw [hlin ht]
    ring
  by_cases ht₂ : t₂ ≤ c - ε - δ + ρ'
  · have ht₁ : t₁ ≤ c - ε - δ + ρ' := le_trans (le_of_lt hlt) ht₂
    rw [hLdeep ht₁, hLdeep ht₂]
    exact hlt
  · have ht₂gt : c - ε - δ + ρ' < t₂ := lt_of_not_ge ht₂
    have ht₂gt' : c - ε - δ < t₂ := by linarith
    have hu₂ : 0 ≤ u t₂ := by
      dsimp [u]
      nlinarith only [ht₂gt, hρ']
    have hβ₂ : 0 ≤ β t₂ := (hβmem t₂).1
    have hL₂ : t₂ - morseFarExpandTimeSmooth c ε δ ρ ρ' t₂ = t₂ + β t₂ * u t₂ * (2 * ε) / δ :=
      hLcollar ht₂gt'
    by_cases ht₁ : t₁ ≤ c - ε - δ + ρ'
    · rw [hLdeep ht₁, hL₂]
      have hnonneg : 0 ≤ β t₂ * u t₂ * (2 * ε) / δ := by
        exact div_nonneg (mul_nonneg (mul_nonneg hβ₂ hu₂) (by nlinarith only [hε])) (le_of_lt hδ)
      nlinarith
    · have ht₁gt : c - ε - δ + ρ' < t₁ := lt_of_not_ge ht₁
      have ht₁gt' : c - ε - δ < t₁ := by linarith
      have hL₁ : t₁ - morseFarExpandTimeSmooth c ε δ ρ ρ' t₁ = t₁ + β t₁ * u t₁ * (2 * ε) / δ :=
        hLcollar ht₁gt'
      rw [hL₁, hL₂]
      have hu₁ : 0 ≤ u t₁ := by
        dsimp [u]
        nlinarith only [ht₁gt, hρ']
      have hβ₁ : 0 ≤ β t₁ := (hβmem t₁).1
      have hβle : β t₁ ≤ β t₂ := hβmono (le_of_lt hlt)
      have hule : u t₁ ≤ u t₂ := by
        dsimp [u]
        nlinarith only [hlt]
      have hmain : β t₁ * u t₁ ≤ β t₂ * u t₂ := by
        have h1 : β t₁ * u t₁ ≤ β t₂ * u t₁ :=
          mul_le_mul_of_nonneg_right hβle hu₁
        have h2 : β t₂ * u t₁ ≤ β t₂ * u t₂ :=
          mul_le_mul_of_nonneg_left hule hβ₂
        exact le_trans h1 h2
      have hdiff : β t₁ * u t₁ * (2 * ε) / δ ≤ β t₂ * u t₂ * (2 * ε) / δ := by
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hmain (by nlinarith only [hε]))
          (le_of_lt hδ)
      nlinarith only [hlt, hdiff]

theorem morseFarExpandTimeSmooth_levelMap_le_top {c ε δ ρ ρ' t : ℝ} (hρ : 0 < ρ)
    (hρ' : 0 < ρ') (hε : 0 < ε) (hδ : 0 < δ) (ht : t ≤ c - ε) :
    t - morseFarExpandTimeSmooth c ε δ ρ ρ' t ≤ c + ε := by
  by_cases ht' : t ≤ c - ε - δ + ρ'
  · have hL : t - morseFarExpandTimeSmooth c ε δ ρ ρ' t = t := by
      rw [morseFarExpandTimeSmooth_zero hρ ht']
      ring
    rw [hL]
    nlinarith only [ht, hε]
  · have htgt : c - ε - δ + ρ' < t := lt_of_not_ge ht'
    have htgt' : c - ε - δ < t := by linarith
    have hL : t - morseFarExpandTimeSmooth c ε δ ρ ρ' t =
        t + Real.smoothTransition ((t - (c - ε - δ + ρ')) / ρ) * (t - c + ε + δ) * (2 * ε) / δ := by
      dsimp [morseFarExpandTimeSmooth]
      rw [morseFarExpandTime_eq (c := c) (ε := ε) (δ := δ) hδ htgt']
      ring
    rw [hL]
    have hβ : Real.smoothTransition ((t - (c - ε - δ + ρ')) / ρ) ≤ 1 :=
      Real.smoothTransition.le_one _
    have hu : t - c + ε + δ ≤ δ := by linarith
    have hmain : Real.smoothTransition ((t - (c - ε - δ + ρ')) / ρ) * (t - c + ε + δ) * (2 * ε) / δ ≤ 2 * ε := by
      have h1 : Real.smoothTransition ((t - (c - ε - δ + ρ')) / ρ) * (t - c + ε + δ) ≤ δ := by
        have hnonneg : 0 ≤ t - c + ε + δ := by linarith
        have hβ0 : 0 ≤ Real.smoothTransition ((t - (c - ε - δ + ρ')) / ρ) :=
          Real.smoothTransition.nonneg _
        exact le_trans (mul_le_mul_of_nonneg_left hu hβ0) (by nlinarith only [hβ, hδ])
      exact (div_le_iff₀ hδ).mpr (by
        have hnonneg : 0 ≤ (2 * ε) := by nlinarith only [hε]
        have hmul := mul_le_mul_of_nonneg_right h1 hnonneg
        nlinarith only [hmul])
    nlinarith

theorem morseFarExpandTimeSmooth_levelMap_ge_deep {c ε δ ρ ρ' t : ℝ} (hρ : 0 < ρ)
    (hρ' : 0 < ρ') (hε : 0 < ε) (hδ : 0 < δ) (ht : c - ε - δ + ρ' ≤ t) :
    c - ε - δ + ρ' ≤ t - morseFarExpandTimeSmooth c ε δ ρ ρ' t := by
  by_cases ht' : t ≤ c - ε - δ + ρ'
  · have htEq : t = c - ε - δ + ρ' := le_antisymm ht' ht
    have hL : t - morseFarExpandTimeSmooth c ε δ ρ ρ' t = t := by
      rw [morseFarExpandTimeSmooth_zero hρ ht']
      ring
    rw [hL, htEq]
  · have htgt : c - ε - δ + ρ' < t := lt_of_not_ge ht'
    have htgt' : c - ε - δ < t := by linarith
    have hL : t - morseFarExpandTimeSmooth c ε δ ρ ρ' t =
        t + Real.smoothTransition ((t - (c - ε - δ + ρ')) / ρ) * (t - c + ε + δ) * (2 * ε) / δ := by
      dsimp [morseFarExpandTimeSmooth]
      rw [morseFarExpandTime_eq (c := c) (ε := ε) (δ := δ) hδ htgt']
      ring
    rw [hL]
    have hnonneg : 0 ≤ Real.smoothTransition ((t - (c - ε - δ + ρ')) / ρ) * (t - c + ε + δ) * (2 * ε) / δ := by
      have hβ : 0 ≤ Real.smoothTransition ((t - (c - ε - δ + ρ')) / ρ) := Real.smoothTransition.nonneg _
      have hu : 0 ≤ t - c + ε + δ := by linarith
      exact div_nonneg (mul_nonneg (mul_nonneg hβ hu) (by nlinarith only [hε])) (le_of_lt hδ)
    nlinarith

theorem morseFarExpandTimeSmooth_deriv_nonpos {c ε δ ρ ρ' : ℝ} (hρ : 0 < ρ)
    (hρ' : 0 < ρ') (hε : 0 < ε) (hδ : 0 < δ) (t : ℝ) :
    deriv (morseFarExpandTimeSmooth c ε δ ρ ρ') t ≤ 0 := by
  by_cases ht₁ : t < c - ε - δ + ρ'
  · have hloc : morseFarExpandTimeSmooth c ε δ ρ ρ' =ᶠ[nhds t]
        (fun _ : ℝ => (0 : ℝ)) := by
      exact Filter.eventually_of_mem (Iio_mem_nhds ht₁) (by
        intro u hu
        exact morseFarExpandTimeSmooth_zero hρ (le_of_lt hu))
    have hder : deriv (morseFarExpandTimeSmooth c ε δ ρ ρ') t = 0 := by
      rw [hloc.deriv_eq]
      simp
    linarith
  · have htgt : c - ε - δ < t := by
      have hge : c - ε - δ + ρ' ≤ t := le_of_not_gt ht₁
      linarith
    let β : ℝ → ℝ := fun u => Real.smoothTransition ((u - (c - ε - δ + ρ')) / ρ)
    let h : ℝ → ℝ := fun u => -(u - c + ε + δ) * (2 * ε) / δ
    have hloc : morseFarExpandTimeSmooth c ε δ ρ ρ' =ᶠ[nhds t] (fun u : ℝ => β u * h u) := by
      exact Filter.eventually_of_mem (Ioi_mem_nhds htgt) (by
        intro u hu
        dsimp [β, h, morseFarExpandTimeSmooth]
        rw [morseFarExpandTime_eq hδ hu])
    have hargDiff : HasDerivAt (fun u : ℝ => (u - (c - ε - δ + ρ')) / ρ) (1 / ρ) t := by
      have hsub : HasDerivAt (fun u : ℝ => u - (c - ε - δ + ρ')) 1 t :=
        (hasDerivAt_id t).sub_const (c - ε - δ + ρ')
      simpa using hsub.div_const ρ
    have hσdiff : DifferentiableAt ℝ Real.smoothTransition ((t - (c - ε - δ + ρ')) / ρ) :=
      by
        fun_prop
    have hβdiff : DifferentiableAt ℝ β t := by
      dsimp [β]
      exact hσdiff.comp t hargDiff.differentiableAt
    have hderβ : deriv β t = deriv Real.smoothTransition ((t - (c - ε - δ + ρ')) / ρ) * (1 / ρ) := by
      have hc := deriv_comp (h₂ := Real.smoothTransition)
        (h := fun u : ℝ => (u - (c - ε - δ + ρ')) / ρ) (x := t)
        (hh₂ := hσdiff) (hh := hargDiff.differentiableAt)
      have harg' : deriv (fun u : ℝ => (u - (c - ε - δ + ρ')) / ρ) t = 1 / ρ := hargDiff.deriv
      dsimp [β]
      change deriv (Real.smoothTransition ∘ (fun u : ℝ => (u - (c - ε - δ + ρ')) / ρ)) t =
        deriv Real.smoothTransition ((t - (c - ε - δ + ρ')) / ρ) * (1 / ρ)
      rw [hc, harg']
    have hβ0 : 0 ≤ β t := by
      dsimp [β]
      exact Real.smoothTransition.nonneg _
    have hβ'0 : 0 ≤ deriv β t := by
      rw [hderβ]
      exact mul_nonneg (smoothTransition_deriv_nonneg _) (by positivity)
    have hh0 : h t ≤ 0 := by
      dsimp [h]
      have hw0 : 0 ≤ t - c + ε + δ := by linarith
      exact div_nonpos_of_nonpos_of_nonneg (by nlinarith) (le_of_lt hδ)
    have hhdiff : DifferentiableAt ℝ h t := by
      dsimp [h]
      fun_prop
    have hderh : deriv h t = -(2 * ε) / δ := by
      have hw : HasDerivAt (fun u : ℝ => u - c + ε + δ) 1 t :=
        by
          have hw' : HasDerivAt (fun u : ℝ => u - (c - ε - δ)) 1 t :=
            (hasDerivAt_id t).sub_const (c - ε - δ)
          convert hw' using 1
          ext u
          ring
      have hmain : HasDerivAt (fun u : ℝ => -(u - c + ε + δ) * (2 * ε) / δ) (-(2 * ε) / δ) t := by
        have hbase : HasDerivAt (fun u : ℝ => (-(2 * ε) / δ) * (u - c + ε + δ)) (-(2 * ε) / δ) t := by
          have hraw := ((hasDerivAt_const_mul (-(2 * ε) / δ)).comp t hw).congr_deriv
            (mul_one (-(2 * ε) / δ))
          refine hraw.congr_of_eventuallyEq ?_
          exact Filter.Eventually.of_forall (fun _ => rfl)
        convert hbase using 1
        ext u
        ring
      have hd := hmain.deriv
      dsimp [h]
      exact hd
    have hderh0 : deriv h t ≤ 0 := by
      rw [hderh]
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hδ)
    have hprodDiff : DifferentiableAt ℝ (fun u : ℝ => β u * h u) t := hβdiff.mul hhdiff
    have hder' : deriv (fun u : ℝ => β u * h u) t = deriv β t * h t + β t * deriv h t :=
      deriv_mul hβdiff hhdiff
    have hmain : deriv β t * h t + β t * deriv h t ≤ 0 := by
      have h1 : deriv β t * h t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hβ'0 hh0
      have h2 : β t * deriv h t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hβ0 hderh0
      linarith
    have hlocder : deriv (morseFarExpandTimeSmooth c ε δ ρ ρ') t =
        deriv (fun u : ℝ => β u * h u) t := hloc.deriv_eq
    rw [hlocder, hder']
    exact hmain

theorem morseFarExpandTimeSmooth_nonpos {c ε δ ρ ρ' t : ℝ} (hδ : 0 < δ)
    (hε : 0 < ε) :
    morseFarExpandTimeSmooth c ε δ ρ ρ' t ≤ 0 := by
  dsimp [morseFarExpandTimeSmooth]
  have hσ : 0 ≤ Real.smoothTransition ((t - (c - ε - δ + ρ')) / ρ) :=
    Real.smoothTransition.nonneg _
  have hτ : morseFarExpandTime c ε δ t ≤ 0 := morseFarExpandTime_le_zero hδ hε
  exact mul_nonpos_of_nonneg_of_nonpos hσ hτ

theorem morseFarExpandTimeSmooth_levelMap_deriv_pos {c ε δ ρ ρ' : ℝ} (hρ : 0 < ρ)
    (hρ' : 0 < ρ') (hε : 0 < ε) (hδ : 0 < δ) (t : ℝ) :
    0 < deriv (fun u : ℝ => u - morseFarExpandTimeSmooth c ε δ ρ ρ' u) t := by
  have hτdiff : DifferentiableAt ℝ (morseFarExpandTimeSmooth c ε δ ρ ρ') t :=
    ContDiffAt.differentiableAt
      ((contDiff_morseFarExpandTimeSmooth (c := c) (ε := ε) hρ hρ' hδ).contDiffAt)
      (by decide)
  have hsub := deriv_sub (f := fun u : ℝ => u) (g := morseFarExpandTimeSmooth c ε δ ρ ρ')
    (x := t) (hf := differentiableAt_id) (hg := hτdiff)
  have hder : deriv (fun u : ℝ => u - morseFarExpandTimeSmooth c ε δ ρ ρ' u) t =
      1 - deriv (morseFarExpandTimeSmooth c ε δ ρ ρ') t := by
    rw [show (fun u : ℝ => u - morseFarExpandTimeSmooth c ε δ ρ ρ' u) =
      (fun u : ℝ => u) - morseFarExpandTimeSmooth c ε δ ρ ρ' by rfl]
    simpa only [deriv_id''] using hsub
  rw [hder]
  have hτ' : deriv (morseFarExpandTimeSmooth c ε δ ρ ρ') t ≤ 0 :=
    morseFarExpandTimeSmooth_deriv_nonpos hρ hρ' hε hδ t
  linarith

theorem morseFarExpandTimeSmooth_levelMap_surj {c ε δ ρ ρ' : ℝ} (hρ : 0 < ρ) (hρ' : 0 < ρ')
    (hε : 0 < ε) (hδ : 0 < δ) (hρρ' : ρ + ρ' ≤ δ) (u : ℝ) :
    ∃ t : ℝ, t - morseFarExpandTimeSmooth c ε δ ρ ρ' t = u := by
  let L : ℝ → ℝ := fun t => t - morseFarExpandTimeSmooth c ε δ ρ ρ' t
  have hLcont : Continuous L := by
    dsimp [L]
    exact continuous_id.sub (contDiff_morseFarExpandTimeSmooth (c := c) (ε := ε) hρ hρ' hδ).continuous
  by_cases hu : u ≤ c + ε
  · let t₁ : ℝ := min u (c - ε - δ + ρ')
    have ht₁deep : t₁ ≤ c - ε - δ + ρ' := min_le_right _ _
    have hL₁ : L t₁ = t₁ := by
      dsimp [L]
      rw [morseFarExpandTimeSmooth_zero hρ ht₁deep]
      ring
    have hleft : L (c - ε) = c + ε := by
      dsimp [L]
      rw [morseFarExpandTimeSmooth_top hρ hε hδ hρρ']
      ring
    have hmem : u ∈ Set.Icc (L t₁) (L (c - ε)) := by
      constructor
      · rw [hL₁]
        exact min_le_left u (c - ε - δ + ρ')
      · rw [hleft]
        exact hu
    have hlt : t₁ ≤ c - ε := by
      have h₂ : c - ε - δ + ρ' ≤ c - ε := by nlinarith only [hρρ', hρ]
      exact le_trans ht₁deep h₂
    have hivt := intermediate_value_Icc (a := t₁) (b := c - ε) hlt
      (f := L) (hLcont.continuousOn)
    rcases hivt hmem with ⟨t, ht, htL⟩
    exact ⟨t, htL⟩
  · have hugt : c + ε < u := lt_of_not_ge hu
    have hleft : L (c - ε) = c + ε := by
      dsimp [L]
      rw [morseFarExpandTimeSmooth_top hρ hε hδ hρρ']
      ring
    have hright : u ≤ L u := by
      dsimp [L]
      have hτ0 : morseFarExpandTimeSmooth c ε δ ρ ρ' u ≤ 0 :=
        morseFarExpandTimeSmooth_nonpos hδ hε
      linarith
    have hmem : u ∈ Set.Icc (L (c - ε)) (L u) := by
      constructor
      · rw [hleft]
        exact le_of_lt hugt
      · exact hright
    have hivt := intermediate_value_Icc (a := c - ε) (b := u) (by linarith)
      (f := L) (hLcont.continuousOn)
    rcases hivt hmem with ⟨t, ht, htL⟩
    exact ⟨t, htL⟩

theorem morseFarExpandTimeSmooth_levelMap_unique {c ε δ ρ ρ' : ℝ} (hρ : 0 < ρ)
    (hρ' : 0 < ρ') (hε : 0 < ε) (hδ : 0 < δ) {t₁ t₂ : ℝ}
    (h₁ : t₁ - morseFarExpandTimeSmooth c ε δ ρ ρ' t₁ =
      t₂ - morseFarExpandTimeSmooth c ε δ ρ ρ' t₂) :
    t₁ = t₂ := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hmono := morseFarExpandTimeSmooth_levelMap_strictMono (c := c) (ε := ε) (δ := δ)
      (ρ := ρ) (ρ' := ρ') hρ hρ' hε hδ hlt
    linarith
  · have hmono := morseFarExpandTimeSmooth_levelMap_strictMono (c := c) (ε := ε) (δ := δ)
      (ρ := ρ) (ρ' := ρ') hρ hρ' hε hδ hgt
    linarith

noncomputable def morseFarExpandLevelInverse (c ε δ ρ ρ' : ℝ) (hρ : 0 < ρ) (hρ' : 0 < ρ')
    (hε : 0 < ε) (hδ : 0 < δ) (hρρ' : ρ + ρ' ≤ δ) (u : ℝ) : ℝ :=
  Classical.choose (morseFarExpandTimeSmooth_levelMap_surj (c := c) hρ hρ' hε hδ hρρ' u)

theorem morseFarExpandLevelInverse_spec {c ε δ ρ ρ' : ℝ} (hρ : 0 < ρ) (hρ' : 0 < ρ')
    (hε : 0 < ε) (hδ : 0 < δ) (hρρ' : ρ + ρ' ≤ δ) (u : ℝ) :
    morseFarExpandLevelInverse c ε δ ρ ρ' hρ hρ' hε hδ hρρ' u -
        morseFarExpandTimeSmooth c ε δ ρ ρ' (morseFarExpandLevelInverse c ε δ ρ ρ' hρ hρ' hε hδ hρρ' u) = u :=
  Classical.choose_spec (morseFarExpandTimeSmooth_levelMap_surj (c := c) hρ hρ' hε hδ hρρ' u)

theorem morseFarExpandLevelInverse_mem_lower {c ε δ ρ ρ' : ℝ} (hρ : 0 < ρ) (hρ' : 0 < ρ')
    (hε : 0 < ε) (hδ : 0 < δ) (hρρ' : ρ + ρ' ≤ δ) (u : ℝ) (hu : u ≤ c + ε) :
    morseFarExpandLevelInverse c ε δ ρ ρ' hρ hρ' hε hδ hρρ' u ≤ c - ε := by
  let L : ℝ → ℝ := fun t => t - morseFarExpandTimeSmooth c ε δ ρ ρ' t
  have hstrict : StrictMono L := by
    intro t₁ t₂ hlt
    dsimp [L]
    exact morseFarExpandTimeSmooth_levelMap_strictMono hρ hρ' hε hδ hlt
  have hspec : L (morseFarExpandLevelInverse c ε δ ρ ρ' hρ hρ' hε hδ hρρ' u) = u := by
    dsimp [L]
    exact morseFarExpandLevelInverse_spec hρ hρ' hε hδ hρρ' u
  have htop : L (c - ε) = c + ε := by
    dsimp [L]
    rw [morseFarExpandTimeSmooth_top hρ hε hδ hρρ']
    ring
  have hle : L (morseFarExpandLevelInverse c ε δ ρ ρ' hρ hρ' hε hδ hρρ' u) ≤ L (c - ε) := by
    rw [hspec, htop]
    exact hu
  exact (hstrict.le_iff_le).mp hle

theorem contDiff_morseFarExpandLevelInverse {c ε δ ρ ρ' : ℝ} (hρ : 0 < ρ) (hρ' : 0 < ρ')
    (hε : 0 < ε) (hδ : 0 < δ) (hρρ' : ρ + ρ' ≤ δ) :
    ContDiff ℝ (⊤ : ℕ∞) (morseFarExpandLevelInverse c ε δ ρ ρ' hρ hρ' hε hδ hρρ') := by
  rw [contDiff_iff_contDiffAt]
  intro u₀
  let L : ℝ → ℝ := fun t => t - morseFarExpandTimeSmooth c ε δ ρ ρ' t
  let s : ℝ → ℝ := morseFarExpandLevelInverse c ε δ ρ ρ' hρ hρ' hε hδ hρρ'
  have hspec : ∀ u : ℝ, L (s u) = u := by
    intro u
    dsimp [s, L]
    exact morseFarExpandLevelInverse_spec hρ hρ' hε hδ hρρ' u
  have hstrict : StrictMono L := by
    intro t₁ t₂ hlt
    dsimp [L]
    exact morseFarExpandTimeSmooth_levelMap_strictMono hρ hρ' hε hδ hlt
  let a : ℝ := s u₀
  have hLa : L a = u₀ := by
    simpa [a] using hspec u₀
  have hτdiff : DifferentiableAt ℝ (morseFarExpandTimeSmooth c ε δ ρ ρ') a :=
    ContDiffAt.differentiableAt
      ((contDiff_morseFarExpandTimeSmooth (c := c) (ε := ε) hρ hρ' hδ).contDiffAt)
      (by decide)
  have hLdiff : DifferentiableAt ℝ L a := by
    dsimp [L]
    exact differentiableAt_id.sub hτdiff
  have hLderiv_ne : deriv L a ≠ 0 := by
    have hpos : 0 < deriv (fun u : ℝ => u - morseFarExpandTimeSmooth c ε δ ρ ρ' u) a :=
      morseFarExpandTimeSmooth_levelMap_deriv_pos hρ hρ' hε hδ a
    dsimp [L]
    exact ne_of_gt hpos
  have hLhas : HasDerivAt L (deriv L a) a := hLdiff.hasDerivAt
  have hLfderiv : HasFDerivAt L
      (ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (deriv L a) hLderiv_ne) : ℝ →L[ℝ] ℝ) a := by
    exact hLhas.hasFDerivAt_equiv hLderiv_ne
  have hLcontAt : ContDiffAt ℝ (⊤ : ℕ∞) L a := by
    dsimp [L]
    exact (contDiff_id.sub (contDiff_morseFarExpandTimeSmooth (c := c) (ε := ε) hρ hρ' hδ)).contDiffAt
  have hliCont : ContDiffAt ℝ (⊤ : ℕ∞) (hLcontAt.localInverse hLfderiv (by decide)) u₀ := by
    have hmain : ContDiffAt ℝ (⊤ : ℕ∞) (hLcontAt.localInverse hLfderiv (by decide)) (L a) :=
      hLcontAt.to_localInverse hLfderiv (by decide)
    simpa [hLa] using hmain
  have hstrictfd := hLcontAt.hasStrictFDerivAt' hLfderiv (by decide)
  have hleft : ∀ᶠ x in nhds a, s (L x) = x := by
    filter_upwards [Filter.univ_mem] with x hx
    exact hstrict.injective (by rw [hspec (L x)])
  have hagree : ∀ᶠ y in nhds u₀, s y = hLcontAt.localInverse hLfderiv (by decide) y := by
    have hmain := hstrictfd.localInverse_unique hleft
    rw [hLa] at hmain
    filter_upwards [hmain] with y hy
    rw [hy]
    rfl
  have hsCont : ContDiffAt ℝ (⊤ : ℕ∞) s u₀ := hliCont.congr_of_eventuallyEq hagree
  simpa [s] using hsCont

noncomputable def morseFarExpandMapInverse {m : ℕ} (c ε δ ρ ρ' : ℝ) {H : Type}
    [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} [I.Boundaryless]
    [IsManifold I (↑(⊤ : ℕ∞) : WithTop ℕ∞) M] (f : M → ℝ)
    (v : (x : M) → TangentSpace I x)
    (hv : ContMDiff I (I.prod 𝓘(ℝ, MorseModel (m + 1))) (↑(⊤ : ℕ∞) : WithTop ℕ∞)
      (fun x : M => (⟨x, v x⟩ : TangentBundle I M)))
    (hsupp : IsCompact (tsupport v))
    (hρ : 0 < ρ) (hρ' : 0 < ρ') (hε : 0 < ε) (hδ : 0 < δ) (hρρ' : ρ + ρ' ≤ δ)
    (x : M) : M :=
  curveAt v (exists_globalIntegralCurve_of_compactSupport v hv hsupp) x
    (f x - morseFarExpandLevelInverse c ε δ ρ ρ' hρ hρ' hε hδ hρρ' (f x))

theorem contMDiff_morseFarExpandMapInverse {m : ℕ} (c ε δ ρ ρ' : ℝ) {H : Type}
    [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} [I.Boundaryless]
    [IsManifold I (↑(⊤ : ℕ∞) : WithTop ℕ∞) M] (f : M → ℝ)
    (hf : ContMDiff I 𝓘(ℝ, ℝ) (↑(⊤ : ℕ∞) : WithTop ℕ∞) f)
    (v : (x : M) → TangentSpace I x)
    (hv : ContMDiff I (I.prod 𝓘(ℝ, MorseModel (m + 1))) (↑(⊤ : ℕ∞) : WithTop ℕ∞)
      (fun x : M => (⟨x, v x⟩ : TangentBundle I M)))
    (hsupp : IsCompact (tsupport v))
    (hρ : 0 < ρ) (hρ' : 0 < ρ') (hε : 0 < ε) (hδ : 0 < δ) (hρρ' : ρ + ρ' ≤ δ) :
    ContMDiff I I (↑(⊤ : ℕ∞) : WithTop ℕ∞)
      (morseFarExpandMapInverse c ε δ ρ ρ' f v hv hsupp hρ hρ' hε hδ hρρ') := by
  have hT : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (↑(⊤ : ℕ∞) : WithTop ℕ∞)
      (morseFarExpandLevelInverse c ε δ ρ ρ' hρ hρ' hε hδ hρρ') :=
    contMDiffOn_univ.mp ((contMDiffOn_iff_contDiffOn (𝕜 := ℝ) (E := ℝ) (E' := ℝ)
      (f := morseFarExpandLevelInverse c ε δ ρ ρ' hρ hρ' hε hδ hρρ')
      (s := Set.univ) (n := (↑(⊤ : ℕ∞) : WithTop ℕ∞))).mpr
      (contDiff_morseFarExpandLevelInverse hρ hρ' hε hδ hρρ').contDiffOn)
  have hT' : ContMDiff I 𝓘(ℝ, ℝ) (↑(⊤ : ℕ∞) : WithTop ℕ∞)
      (fun x : M => morseFarExpandLevelInverse c ε δ ρ ρ' hρ hρ' hε hδ hρρ' (f x)) :=
    hT.comp hf
  have hτ : ContMDiff I 𝓘(ℝ, ℝ) (↑(⊤ : ℕ∞) : WithTop ℕ∞)
      (fun x : M => f x - morseFarExpandLevelInverse c ε δ ρ ρ' hρ hρ' hε hδ hρρ' (f x)) :=
    hf.sub hT'
  have hjoint : ContMDiff (𝓘(ℝ, ℝ).prod I) I (⊤ : ℕ∞)
      (fun p : ℝ × M => curveAt v (exists_globalIntegralCurve_of_compactSupport v hv hsupp)
        p.2 p.1) :=
    contMDiff_globalFlow_joint_of_compactSupport v hv hsupp
  have hpair : ContMDiff I (𝓘(ℝ, ℝ).prod I) (↑(⊤ : ℕ∞) : WithTop ℕ∞)
      (fun x : M => (f x - morseFarExpandLevelInverse c ε δ ρ ρ' hρ hρ' hε hδ hρρ' (f x), x)) :=
    hτ.prodMk (contMDiff_id : ContMDiff I I (↑(⊤ : ℕ∞) : WithTop ℕ∞) (fun x : M => x))
  have hc : ContMDiff I I (↑(⊤ : ℕ∞) : WithTop ℕ∞)
      (fun x : M => curveAt v (exists_globalIntegralCurve_of_compactSupport v hv hsupp) x
        (f x - morseFarExpandLevelInverse c ε δ ρ ρ' hρ hρ' hε hδ hρρ' (f x))) := by
    have hcomp : ContMDiff I I (min (⊤ : ℕ∞) (⊤ : ℕ∞))
        (fun x : M => curveAt v (exists_globalIntegralCurve_of_compactSupport v hv hsupp)
          (f x - morseFarExpandLevelInverse c ε δ ρ ρ' hρ hρ' hε hδ hρρ' (f x), x).2
          (f x - morseFarExpandLevelInverse c ε δ ρ ρ' hρ hρ' hε hδ hρρ' (f x), x).1) :=
      hjoint.comp hpair
    simpa [Function.comp_def] using hcomp
  change ContMDiff I I (↑(⊤ : ℕ∞) : WithTop ℕ∞)
    (fun x : M => curveAt v (exists_globalIntegralCurve_of_compactSupport v hv hsupp) x
      (f x - morseFarExpandLevelInverse c ε δ ρ ρ' hρ hρ' hε hδ hρρ' (f x)))
  exact hc

theorem morseFarExpandMapInverse_value {m : ℕ} (c ε r δ ρ ρ' : ℝ) {H : Type}
    [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} [I.Boundaryless]
    [IsManifold I (↑(⊤ : ℕ∞) : WithTop ℕ∞) M] {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) (↑(⊤ : ℕ∞) : WithTop ℕ∞) f)
    (hε : 0 < ε) (hδ : 0 < δ) (hρ : 0 < ρ) (hρ' : 0 < ρ') (hρρ' : ρ + ρ' ≤ δ)
    (v : (x : M) → TangentSpace I x)
    (hv : ContMDiff I (I.prod 𝓘(ℝ, MorseModel (m + 1))) (↑(⊤ : ℕ∞) : WithTop ℕ∞)
      (fun x : M => (⟨x, v x⟩ : TangentBundle I M)))
    (hsupp : IsCompact (tsupport v))
    (hdfOn : ∀ x ∈ f ⁻¹' Set.Icc (c - ε - δ) (c + r ^ 2 / 2),
      (NormedSpace.fromTangentSpace (f x)) ((mfderiv I 𝓘(ℝ, ℝ) f x) (v x)) = -1)
    (hrate : ∀ x,
      -1 ≤ (NormedSpace.fromTangentSpace (f x)) ((mfderiv I 𝓘(ℝ, ℝ) f x) (v x)) ∧
      (NormedSpace.fromTangentSpace (f x)) ((mfderiv I 𝓘(ℝ, ℝ) f x) (v x)) ≤ 0)
    {y : M} (hy : f y ≤ c + r ^ 2 / 2) :
    f (morseFarExpandMapInverse c ε δ ρ ρ' f v hv hsupp hρ hρ' hε hδ hρρ' y) =
      morseFarExpandLevelInverse c ε δ ρ ρ' hρ hρ' hε hδ hρρ' (f y) := by
  let u : ℝ := f y
  let s : ℝ := morseFarExpandLevelInverse c ε δ ρ ρ' hρ hρ' hε hδ hρρ' u
  let t : ℝ := u - s
  have hspec : s - morseFarExpandTimeSmooth c ε δ ρ ρ' s = u :=
    morseFarExpandLevelInverse_spec hρ hρ' hε hδ hρρ' u
  have hτs : morseFarExpandTimeSmooth c ε δ ρ ρ' s = s - u := by linarith
  have ht0 : 0 ≤ t := by
    have hτle0 : morseFarExpandTimeSmooth c ε δ ρ ρ' s ≤ 0 := morseFarExpandTimeSmooth_nonpos hδ hε
    have hs_le_u : s ≤ u := by linarith
    dsimp [t]
    linarith
  by_cases ht_eq : t = 0
  · have hG : morseFarExpandMapInverse c ε δ ρ ρ' f v hv hsupp hρ hρ' hε hδ hρρ' y = y := by
      dsimp [morseFarExpandMapInverse]
      have hArg : f y - morseFarExpandLevelInverse c ε δ ρ ρ' hρ hρ' hε hδ hρρ' (f y) = 0 := by
        simpa [t, u, s] using ht_eq
      rw [hArg]
      exact curveAt_zero v (exists_globalIntegralCurve_of_compactSupport v hv hsupp) y
    have hu_eq : u = s := by
      dsimp [t] at ht_eq
      linarith
    rw [hG]
    dsimp [u, s] at hu_eq ⊢
    exact hu_eq
  · have htpos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht_eq)
    have hband : c - ε - δ ≤ s := by
      by_contra hnot
      have hsle : s < c - ε - δ := lt_of_not_ge hnot
      have hsle' : s ≤ c - ε - δ + ρ' := by linarith
      have hτ0 : morseFarExpandTimeSmooth c ε δ ρ ρ' s = 0 :=
        morseFarExpandTimeSmooth_zero hρ hsle'
      have hs_eq_u : s = u := by linarith
      have ht_eq : t = 0 := by
        dsimp [t]
        linarith
      exact htpos.ne' ht_eq
    have hstay : ∀ w ∈ Set.Icc (0 : ℝ) t,
        curveAt v (exists_globalIntegralCurve_of_compactSupport v hv hsupp) y w ∈
          f ⁻¹' Set.Icc (c - ε - δ) (c + r ^ 2 / 2) := by
      intro w hw
      have hrb := f_rate_bounds_of_integralCurve f hf v hrate
        (hγ := curveAt_integralCurve v (exists_globalIntegralCurve_of_compactSupport v hv hsupp) y)
        (t := w) hw.1
      have hlo : c - ε - δ ≤ f (curveAt v (exists_globalIntegralCurve_of_compactSupport v hv hsupp) y w) := by
        have h1 : f y - w ≤ f (curveAt v (exists_globalIntegralCurve_of_compactSupport v hv hsupp) y w) := by
          simpa [curveAt_zero v (exists_globalIntegralCurve_of_compactSupport v hv hsupp) y] using hrb.1
        have h2 : f y - t ≤ s := by
          dsimp [t]
          linarith
        have h3 : s ≤ f y - w := by
          have hu : u = f y := rfl
          dsimp [t] at hw
          linarith [hw.2, hu]
        linarith [h1, h3, hband]
      have hhi : f (curveAt v (exists_globalIntegralCurve_of_compactSupport v hv hsupp) y w) ≤
          c + r ^ 2 / 2 := by
        have h2 : f (curveAt v (exists_globalIntegralCurve_of_compactSupport v hv hsupp) y w) ≤ f y := by
          simpa [curveAt_zero v (exists_globalIntegralCurve_of_compactSupport v hv hsupp) y] using hrb.2
        linarith
      exact ⟨hlo, hhi⟩
    have hEq := f_eq_sub_of_integralCurve_on_strip f hf v hdfOn
      (hγ := curveAt_integralCurve v (exists_globalIntegralCurve_of_compactSupport v hv hsupp) y)
      (t := t) ht0 hstay
    have hGval : f (curveAt v (exists_globalIntegralCurve_of_compactSupport v hv hsupp) y t) = u - t := by
      have hzero : curveAt v (exists_globalIntegralCurve_of_compactSupport v hv hsupp) y 0 = y :=
        curveAt_zero v (exists_globalIntegralCurve_of_compactSupport v hv hsupp) y
      simpa [u, hzero] using hEq
    have hfinal : u - t = s := by
      dsimp [t]
      ring
    have hArg : f y - morseFarExpandLevelInverse c ε δ ρ ρ' hρ hρ' hε hδ hρρ' (f y) = t := by
      dsimp [t, u, s]
    dsimp [morseFarExpandMapInverse]
    rw [hArg, hGval]
    simpa [u, s] using hfinal

theorem morseRoundedExpandTime_interface {m k : ℕ} (hk : k ≤ m + 1) (c ε r δ : ℝ)
    (hε : 0 < ε) (hδ : 0 < δ) (hr2 : r ^ 2 = 2 * ε)
    {y : MorseModel (m + 1)}
    (ht : r ^ 2 + 2 * ε + δ ≤ ‖negPart hk y‖ ^ 2)
    (hp : ‖posPart hk y‖ ^ 2 = ‖negPart hk y‖ ^ 2 - 2 * ε) :
    CellAttachment.modelAttachedUnstretchTime hk ε r δ y =
      morseFarExpandTime c ε δ (c - ε) := by
  rw [CellAttachment.modelAttachedUnstretchTime_eq_boundary hk ε r δ hδ ht hp,
    morseFarExpandTime_top hδ hε]
  rw [hr2]
  ring

theorem morseRoundedCollarMap_value {n : ℕ} (c ε r δ : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
    {I : ModelWithCorners ℝ (MorseModel n) H} [I.Boundaryless]
    [IsManifold I (↑(⊤ : ℕ∞) : WithTop ℕ∞) M] {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) (↑(⊤ : ℕ∞) : WithTop ℕ∞) f)
    (hε : 0 < ε) (hδ : 0 < δ) (hr2 : r ^ 2 = 2 * ε)
    (v : (x : M) → TangentSpace I x)
    (hv : ContMDiff I (I.prod 𝓘(ℝ, MorseModel n)) ∞
      (fun x : M => (⟨x, v x⟩ : TangentBundle I M)))
    (hsupp : IsCompact (tsupport v))
    (hdfOn : ∀ x ∈ f ⁻¹' Set.Icc (c - ε - δ) (c + r ^ 2 / 2),
      (NormedSpace.fromTangentSpace (f x)) ((mfderiv I 𝓘(ℝ, ℝ) f x) (v x)) = -1)
    (hrate : ∀ x,
      -1 ≤ (NormedSpace.fromTangentSpace (f x)) ((mfderiv I 𝓘(ℝ, ℝ) f x) (v x)) ∧
      (NormedSpace.fromTangentSpace (f x)) ((mfderiv I 𝓘(ℝ, ℝ) f x) (v x)) ≤ 0)
    (z : SublevelSpace f (c - ε)) :
    f (curveAt v (exists_globalIntegralCurve_of_compactSupport v hv hsupp) z.1
      (morseFarExpandTime c ε δ (f z.1))) =
      f z.1 - morseFarExpandTime c ε δ (f z.1) := by
  have hz : f z.1 ≤ c - ε := z.2
  by_cases hdeep : f z.1 ≤ c - ε - δ
  · have htime : morseFarExpandTime c ε δ (f z.1) = 0 := morseFarExpandTime_zero hdeep
    rw [htime, curveAt_zero v (exists_globalIntegralCurve_of_compactSupport v hv hsupp) z.1]
    ring
  · have hnotdeep : c - ε - δ < f z.1 := lt_of_not_ge hdeep
    have hy : f z.1 ∈ Set.Icc (c - ε - δ) (c + r ^ 2 / 2) := by
      constructor
      · exact le_of_lt hnotdeep
      · nlinarith only [hz, hr2]
    have htime : morseFarExpandTime c ε δ (f z.1) =
        -(f z.1 - c + ε + δ) * (2 * ε) / δ :=
      morseFarExpandTime_eq hδ hnotdeep
    rw [htime]
    have ht : f z.1 - (c + r ^ 2 / 2) ≤ -(f z.1 - c + ε + δ) * (2 * ε) / δ := by
      rw [hr2]
      rw [le_div_iff₀ hδ]
      nlinarith only [hz, hδ, hε]
    have ht' : -(f z.1 - c + ε + δ) * (2 * ε) / δ ≤ f z.1 - (c - ε - δ) := by
      rw [div_le_iff₀ hδ]
      have hpos : 0 ≤ f z.1 - c + ε + δ := by linarith
      nlinarith only [hpos, hε, hδ]
    exact morseCollarFlow_valueOnStrip (I := I) f c ε r δ hf v hv hsupp hdfOn hrate
      (hy := hy) (t := -(f z.1 - c + ε + δ) * (2 * ε) / δ) ht ht'

theorem morseFarExpandLevel_le {c ε δ t ρ : ℝ} (hδ : 0 < δ) (hε : 0 < ε)
    (ht : c - ε - δ ≤ t) (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) :
    c - ε - δ ≤ t - ρ * morseFarExpandTime c ε δ t := by
  have he : morseFarExpandTime c ε δ t ≤ 0 := morseFarExpandTime_le_zero hδ hε
  have hpe : ρ * morseFarExpandTime c ε δ t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hρ.1 he
  nlinarith only [hpe, ht]

theorem morseFarExpandLevel_le_top {c ε δ t ρ : ℝ} (hδ : 0 < δ) (hε : 0 < ε)
    (ht' : t ≤ c - ε) (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) :
    t - ρ * morseFarExpandTime c ε δ t ≤ c + ε := by
  have hg : -(2 * ε) ≤ morseFarExpandTime c ε δ t := morseFarExpandTime_ge hδ hε ht'
  have hne : -morseFarExpandTime c ε δ t ≤ 2 * ε := by nlinarith only [hg]
  have hρne : ρ * (-morseFarExpandTime c ε δ t) ≤ 2 * ε := by
    exact le_trans (mul_le_mul_of_nonneg_left hne hρ.1)
      (by
        have hρ2 : (2 * ε) * ρ ≤ 2 * ε := mul_le_of_le_one_right (by nlinarith only [hε]) hρ.2
        nlinarith only [hρ2])
  nlinarith only [hρne, ht']

theorem morseRoundedCollarMap_mem_upper {n : ℕ} (c ε r δ : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
    {I : ModelWithCorners ℝ (MorseModel n) H} [I.Boundaryless]
    [IsManifold I (↑(⊤ : ℕ∞) : WithTop ℕ∞) M] {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) (↑(⊤ : ℕ∞) : WithTop ℕ∞) f)
    (hε : 0 < ε) (hδ : 0 < δ) (hr2 : r ^ 2 = 2 * ε)
    (v : (x : M) → TangentSpace I x)
    (hv : ContMDiff I (I.prod 𝓘(ℝ, MorseModel n)) ∞
      (fun x : M => (⟨x, v x⟩ : TangentBundle I M)))
    (hsupp : IsCompact (tsupport v))
    (hdfOn : ∀ x ∈ f ⁻¹' Set.Icc (c - ε - δ) (c + r ^ 2 / 2),
      (NormedSpace.fromTangentSpace (f x)) ((mfderiv I 𝓘(ℝ, ℝ) f x) (v x)) = -1)
    (hrate : ∀ x,
      -1 ≤ (NormedSpace.fromTangentSpace (f x)) ((mfderiv I 𝓘(ℝ, ℝ) f x) (v x)) ∧
      (NormedSpace.fromTangentSpace (f x)) ((mfderiv I 𝓘(ℝ, ℝ) f x) (v x)) ≤ 0)
    (z : SublevelSpace f (c - ε)) :
    f (curveAt v (exists_globalIntegralCurve_of_compactSupport v hv hsupp) z.1
      (morseFarExpandTime c ε δ (f z.1))) ≤ c + r ^ 2 / 2 := by
  have hval := morseRoundedCollarMap_value (n := n) c ε r δ hf hε hδ hr2 v hv hsupp hdfOn hrate z
  have hle := morseFarExpandLevel_le_top (c := c) (ε := ε) (δ := δ) (t := f z.1) (ρ := 1)
    hδ hε z.2 (by norm_num)
  rw [hval]
  rw [hr2]
  simpa using hle

theorem morseRoundedCollarMapSmooth_value {n : ℕ} (c ε r δ ρ ρ' : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
    {I : ModelWithCorners ℝ (MorseModel n) H} [I.Boundaryless]
    [IsManifold I (↑(⊤ : ℕ∞) : WithTop ℕ∞) M] {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) (↑(⊤ : ℕ∞) : WithTop ℕ∞) f)
    (hε : 0 < ε) (hδ : 0 < δ) (hρ : 0 < ρ) (hρ' : 0 < ρ')
    (hr2 : r ^ 2 = 2 * ε)
    (v : (x : M) → TangentSpace I x)
    (hv : ContMDiff I (I.prod 𝓘(ℝ, MorseModel n)) ∞
      (fun x : M => (⟨x, v x⟩ : TangentBundle I M)))
    (hsupp : IsCompact (tsupport v))
    (hdfOn : ∀ x ∈ f ⁻¹' Set.Icc (c - ε - δ) (c + r ^ 2 / 2),
      (NormedSpace.fromTangentSpace (f x)) ((mfderiv I 𝓘(ℝ, ℝ) f x) (v x)) = -1)
    (hrate : ∀ x,
      -1 ≤ (NormedSpace.fromTangentSpace (f x)) ((mfderiv I 𝓘(ℝ, ℝ) f x) (v x)) ∧
      (NormedSpace.fromTangentSpace (f x)) ((mfderiv I 𝓘(ℝ, ℝ) f x) (v x)) ≤ 0)
    (z : SublevelSpace f (c - ε)) :
    f (curveAt v (exists_globalIntegralCurve_of_compactSupport v hv hsupp) z.1
      (morseFarExpandTimeSmooth c ε δ ρ ρ' (f z.1))) =
      f z.1 - morseFarExpandTimeSmooth c ε δ ρ ρ' (f z.1) := by
  have hz : f z.1 ≤ c - ε := z.2
  by_cases hdeep : f z.1 ≤ c - ε - δ + ρ'
  · have hτ : morseFarExpandTimeSmooth c ε δ ρ ρ' (f z.1) = 0 :=
      morseFarExpandTimeSmooth_zero hρ hdeep
    rw [hτ, curveAt_zero v (exists_globalIntegralCurve_of_compactSupport v hv hsupp) z.1]
    ring
  · have hnotdeep : c - ε - δ + ρ' < f z.1 := lt_of_not_ge hdeep
    have hy : f z.1 ∈ Set.Icc (c - ε - δ) (c + r ^ 2 / 2) := by
      constructor
      · exact le_of_lt (by linarith)
      · nlinarith only [hz, hr2]
    let τ : ℝ := morseFarExpandTimeSmooth c ε δ ρ ρ' (f z.1)
    have hτmem₁ : f z.1 - (c + r ^ 2 / 2) ≤ τ := by
      have hle := morseFarExpandTimeSmooth_levelMap_le_top (t := f z.1) hρ hρ' hε hδ hz
      have hr2' : c + ε = c + r ^ 2 / 2 := by rw [hr2]; ring
      nlinarith only [hle, hr2']
    have hτmem₂ : τ ≤ f z.1 - (c - ε - δ) := by
      have hge := morseFarExpandTimeSmooth_levelMap_ge_deep (t := f z.1) hρ hρ' hε hδ
        (le_of_lt hnotdeep)
      nlinarith only [hge, hρ']
    exact morseCollarFlow_valueOnStrip (I := I) f c ε r δ hf v hv hsupp hdfOn hrate
      (hy := hy) (t := τ) hτmem₁ hτmem₂

theorem morseRoundedCollarMapSmooth_mem_upper {n : ℕ} (c ε r δ ρ ρ' : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
    {I : ModelWithCorners ℝ (MorseModel n) H} [I.Boundaryless]
    [IsManifold I (↑(⊤ : ℕ∞) : WithTop ℕ∞) M] {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) (↑(⊤ : ℕ∞) : WithTop ℕ∞) f)
    (hε : 0 < ε) (hδ : 0 < δ) (hρ : 0 < ρ) (hρ' : 0 < ρ')
    (hr2 : r ^ 2 = 2 * ε)
    (v : (x : M) → TangentSpace I x)
    (hv : ContMDiff I (I.prod 𝓘(ℝ, MorseModel n)) ∞
      (fun x : M => (⟨x, v x⟩ : TangentBundle I M)))
    (hsupp : IsCompact (tsupport v))
    (hdfOn : ∀ x ∈ f ⁻¹' Set.Icc (c - ε - δ) (c + r ^ 2 / 2),
      (NormedSpace.fromTangentSpace (f x)) ((mfderiv I 𝓘(ℝ, ℝ) f x) (v x)) = -1)
    (hrate : ∀ x,
      -1 ≤ (NormedSpace.fromTangentSpace (f x)) ((mfderiv I 𝓘(ℝ, ℝ) f x) (v x)) ∧
      (NormedSpace.fromTangentSpace (f x)) ((mfderiv I 𝓘(ℝ, ℝ) f x) (v x)) ≤ 0)
    (z : SublevelSpace f (c - ε)) :
    f (curveAt v (exists_globalIntegralCurve_of_compactSupport v hv hsupp) z.1
      (morseFarExpandTimeSmooth c ε δ ρ ρ' (f z.1))) ≤ c + r ^ 2 / 2 := by
  have hval := morseRoundedCollarMapSmooth_value c ε r δ ρ ρ' hf hε hδ hρ hρ' hr2
    v hv hsupp hdfOn hrate z
  have hle := morseFarExpandTimeSmooth_levelMap_le_top (t := f z.1) hρ hρ' hε hδ z.2
  rw [hval]
  have hr2' : c + ε = c + r ^ 2 / 2 := by rw [hr2]; ring
  nlinarith only [hle, hr2']

noncomputable def morseFarExpandMap {m k : ℕ} (hk : k ≤ m + 1) (c ε r δ ε' R₀ R₁ : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} [I.Boundaryless]
    [IsManifold I (↑(⊤ : ℕ∞) : WithTop ℕ∞) M] {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (v : (x : M) → TangentSpace I x)
    (hv : ContMDiff I (I.prod 𝓘(ℝ, MorseModel (m + 1))) ∞
      (fun x : M => (⟨x, v x⟩ : TangentBundle I M)))
    (hsupp : IsCompact (tsupport v))
    (z : SublevelSpace f (c - ε)) : M :=
  curveAt v (exists_globalIntegralCurve_of_compactSupport v hv hsupp) z.1
    (morseFarCutoff hk c r ε' R₀ R₁ data z.1 * morseFarExpandTime c ε δ (f z.1))

theorem morseFarExpandMap_value {m k : ℕ} (hk : k ≤ m + 1) (c ε r δ ε' R₀ R₁ : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} [I.Boundaryless]
    [IsManifold I (↑(⊤ : ℕ∞) : WithTop ℕ∞) M] {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hf : ContMDiff I 𝓘(ℝ, ℝ) (↑(⊤ : ℕ∞) : WithTop ℕ∞) f)
    (hε : 0 < ε) (hδ : 0 < δ) (hr2 : r ^ 2 = 2 * ε)
    (v : (x : M) → TangentSpace I x)
    (hv : ContMDiff I (I.prod 𝓘(ℝ, MorseModel (m + 1))) ∞
      (fun x : M => (⟨x, v x⟩ : TangentBundle I M)))
    (hsupp : IsCompact (tsupport v))
    (hdfOn : ∀ x ∈ f ⁻¹' Set.Icc (c - ε - δ) (c + r ^ 2 / 2),
      (NormedSpace.fromTangentSpace (f x)) ((mfderiv I 𝓘(ℝ, ℝ) f x) (v x)) = -1)
    (hrate : ∀ x,
      -1 ≤ (NormedSpace.fromTangentSpace (f x)) ((mfderiv I 𝓘(ℝ, ℝ) f x) (v x)) ∧
      (NormedSpace.fromTangentSpace (f x)) ((mfderiv I 𝓘(ℝ, ℝ) f x) (v x)) ≤ 0)
    (z : SublevelSpace f (c - ε)) :
    f (morseFarExpandMap hk c ε r δ ε' R₀ R₁ data v hv hsupp z) =
      f z.1 - morseFarCutoff hk c r ε' R₀ R₁ data z.1 * morseFarExpandTime c ε δ (f z.1) := by
  let hcomplete : ∀ x : M, ∃ γ : ℝ → M, γ 0 = x ∧ IsMIntegralCurve γ v :=
    exists_globalIntegralCurve_of_compactSupport v hv hsupp
  let τ : ℝ := morseFarCutoff hk c r ε' R₀ R₁ data z.1 * morseFarExpandTime c ε δ (f z.1)
  have hcut : morseFarCutoff hk c r ε' R₀ R₁ data z.1 ∈ Set.Icc (0 : ℝ) 1 :=
    morseFarCutoff_mem hk c r ε' R₀ R₁ data z.1
  have hz : f z.1 ≤ c - ε := z.2
  by_cases hdeep : f z.1 ≤ c - ε - δ
  · have hτ : τ = 0 := by
      dsimp [τ]
      rw [morseFarExpandTime_zero hdeep]
      ring
    have hmap : morseFarExpandMap hk c ε r δ ε' R₀ R₁ data v hv hsupp z = z.1 := by
      simp [morseFarExpandMap, morseFarExpandTime_zero hdeep, curveAt_zero]
    rw [hmap]
    change f z.1 = f z.1 - τ
    rw [hτ]
    ring
  · have hnotdeep : c - ε - δ < f z.1 := lt_of_not_ge hdeep
    have hle : c - ε - δ ≤ f z.1 := le_of_lt hnotdeep
    have he0 : morseFarExpandTime c ε δ (f z.1) ≤ 0 := morseFarExpandTime_le_zero hδ hε
    have hge : -(2 * ε) ≤ morseFarExpandTime c ε δ (f z.1) := morseFarExpandTime_ge hδ hε hz
    have hpe : morseFarCutoff hk c r ε' R₀ R₁ data z.1 * morseFarExpandTime c ε δ (f z.1) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hcut.1 he0
    have hne : -morseFarExpandTime c ε δ (f z.1) ≤ 2 * ε := by nlinarith only [hge]
    have hρne : morseFarCutoff hk c r ε' R₀ R₁ data z.1 * (-morseFarExpandTime c ε δ (f z.1)) ≤ 2 * ε := by
      exact le_trans (mul_le_mul_of_nonneg_left hne hcut.1)
        (by
          have hρ2 : (2 * ε) * morseFarCutoff hk c r ε' R₀ R₁ data z.1 ≤ 2 * ε :=
            mul_le_of_le_one_right (by nlinarith only [hε]) hcut.2
          nlinarith only [hρ2])
    have hτmem : τ ∈ Set.Icc (f z.1 - (c + r ^ 2 / 2)) (f z.1 - (c - ε - δ)) := by
      constructor
      · have hmain : f z.1 - τ ≤ c + r ^ 2 / 2 := by
          dsimp [τ]
          have hr2' : r ^ 2 / 2 = ε := by rw [hr2]; ring
          nlinarith only [hρne, hz, hr2']
        nlinarith only [hmain]
      · have hmain : f z.1 - τ ≥ c - ε - δ := by
          dsimp [τ]
          nlinarith only [hle, hpe]
        nlinarith only [hmain]
    have hval := morseCollarFlow_valueOnStrip (I := I) f c ε r δ hf v hv hsupp hdfOn hrate
      (by
        constructor
        · exact hnotdeep.le
        · nlinarith only [hz, hr2])
      (by exact hτmem.1) (by exact hτmem.2)
    dsimp [morseFarExpandMap]
    change f (curveAt v hcomplete z.1 τ) = f z.1 - τ
    exact hval

theorem morseFarExpandMap_mem_upper {m k : ℕ} (hk : k ≤ m + 1) (c ε r δ ε' R₀ R₁ : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} [I.Boundaryless]
    [IsManifold I (↑(⊤ : ℕ∞) : WithTop ℕ∞) M] {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hf : ContMDiff I 𝓘(ℝ, ℝ) (↑(⊤ : ℕ∞) : WithTop ℕ∞) f)
    (hε : 0 < ε) (hδ : 0 < δ) (hr2 : r ^ 2 = 2 * ε)
    (v : (x : M) → TangentSpace I x)
    (hv : ContMDiff I (I.prod 𝓘(ℝ, MorseModel (m + 1))) ∞
      (fun x : M => (⟨x, v x⟩ : TangentBundle I M)))
    (hsupp : IsCompact (tsupport v))
    (hdfOn : ∀ x ∈ f ⁻¹' Set.Icc (c - ε - δ) (c + r ^ 2 / 2),
      (NormedSpace.fromTangentSpace (f x)) ((mfderiv I 𝓘(ℝ, ℝ) f x) (v x)) = -1)
    (hrate : ∀ x,
      -1 ≤ (NormedSpace.fromTangentSpace (f x)) ((mfderiv I 𝓘(ℝ, ℝ) f x) (v x)) ∧
      (NormedSpace.fromTangentSpace (f x)) ((mfderiv I 𝓘(ℝ, ℝ) f x) (v x)) ≤ 0)
    (z : SublevelSpace f (c - ε)) :
    f (morseFarExpandMap hk c ε r δ ε' R₀ R₁ data v hv hsupp z) ≤ c + r ^ 2 / 2 := by
  have hval := morseFarExpandMap_value hk c ε r δ ε' R₀ R₁ data hf hε hδ hr2 v hv hsupp hdfOn hrate z
  rw [hval]
  have hcut : morseFarCutoff hk c r ε' R₀ R₁ data z.1 ∈ Set.Icc (0 : ℝ) 1 :=
    morseFarCutoff_mem hk c r ε' R₀ R₁ data z.1
  have hz : f z.1 ≤ c - ε := z.2
  by_cases hdeep : f z.1 ≤ c - ε - δ
  · have hτ : morseFarCutoff hk c r ε' R₀ R₁ data z.1 * morseFarExpandTime c ε δ (f z.1) = 0 := by
      rw [morseFarExpandTime_zero hdeep]
      ring
    rw [hτ]
    have hr2' : c + ε = c + r ^ 2 / 2 := by rw [hr2]; ring
    nlinarith only [hz, hr2']
  · have hnotdeep : c - ε - δ < f z.1 := lt_of_not_ge hdeep
    have htop := morseFarExpandLevel_le_top hδ hε hz hcut
    have hr2' : c + ε = c + r ^ 2 / 2 := by rw [hr2]; ring
    nlinarith only [htop, hr2']

theorem morseFarExpandMap_deep {m k : ℕ} (hk : k ≤ m + 1) (c ε r δ ε' R₀ R₁ : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} [I.Boundaryless]
    [IsManifold I (↑(⊤ : ℕ∞) : WithTop ℕ∞) M] {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (v : (x : M) → TangentSpace I x)
    (hv : ContMDiff I (I.prod 𝓘(ℝ, MorseModel (m + 1))) ∞
      (fun x : M => (⟨x, v x⟩ : TangentBundle I M)))
    (hsupp : IsCompact (tsupport v))
    (z : SublevelSpace f (c - ε)) (hz : f z.1 ≤ c - ε - δ) :
    morseFarExpandMap hk c ε r δ ε' R₀ R₁ data v hv hsupp z = z.1 := by
  simp [morseFarExpandMap, morseFarExpandTime_zero hz, curveAt_zero]

noncomputable def morseFarExpandMapSmooth {m : ℕ} (c ε δ ρ ρ' : ℝ) {H : Type}
    [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} [I.Boundaryless]
    [IsManifold I (↑(⊤ : ℕ∞) : WithTop ℕ∞) M] (f : M → ℝ)
    (v : (x : M) → TangentSpace I x)
    (hv : ContMDiff I (I.prod 𝓘(ℝ, MorseModel (m + 1))) (↑(⊤ : ℕ∞) : WithTop ℕ∞)
      (fun x : M => (⟨x, v x⟩ : TangentBundle I M)))
    (hsupp : IsCompact (tsupport v)) (x : M) : M :=
  curveAt v (exists_globalIntegralCurve_of_compactSupport v hv hsupp) x
    (morseFarExpandTimeSmooth c ε δ ρ ρ' (f x))

theorem contMDiff_morseFarExpandMapSmooth {m : ℕ} (c ε δ ρ ρ' : ℝ) {H : Type}
    [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} [I.Boundaryless]
    [IsManifold I (↑(⊤ : ℕ∞) : WithTop ℕ∞) M] (f : M → ℝ)
    (v : (x : M) → TangentSpace I x)
    (hv : ContMDiff I (I.prod 𝓘(ℝ, MorseModel (m + 1))) (↑(⊤ : ℕ∞) : WithTop ℕ∞)
      (fun x : M => (⟨x, v x⟩ : TangentBundle I M)))
    (hsupp : IsCompact (tsupport v))
    (hρ : 0 < ρ) (hρ' : 0 < ρ') (hδ : 0 < δ)
    (hf : ContMDiff I 𝓘(ℝ, ℝ) (↑(⊤ : ℕ∞) : WithTop ℕ∞) f) :
    ContMDiff I I (↑(⊤ : ℕ∞) : WithTop ℕ∞)
      (morseFarExpandMapSmooth c ε δ ρ ρ' f v hv hsupp) := by
  have hτ : ContMDiff I 𝓘(ℝ, ℝ) (↑(⊤ : ℕ∞) : WithTop ℕ∞)
      (fun x : M => morseFarExpandTimeSmooth c ε δ ρ ρ' (f x)) := by
    have hT : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (↑(⊤ : ℕ∞) : WithTop ℕ∞)
        (morseFarExpandTimeSmooth c ε δ ρ ρ') := by
      exact (contMDiffOn_univ.mp ((contMDiffOn_iff_contDiffOn (𝕜 := ℝ) (E := ℝ) (E' := ℝ)
        (f := morseFarExpandTimeSmooth c ε δ ρ ρ') (s := Set.univ) (n := (↑(⊤ : ℕ∞) : WithTop ℕ∞))).mpr
        (contDiff_morseFarExpandTimeSmooth hρ hρ' hδ).contDiffOn))
    have hcomp : ContMDiff I 𝓘(ℝ, ℝ) (↑(⊤ : ℕ∞) : WithTop ℕ∞)
        (morseFarExpandTimeSmooth c ε δ ρ ρ' ∘ f) := hT.comp hf
    exact hcomp.congr (fun x => rfl)
  have hjoint : ContMDiff (𝓘(ℝ, ℝ).prod I) I (⊤ : ℕ∞)
      (fun p : ℝ × M => curveAt v (exists_globalIntegralCurve_of_compactSupport v hv hsupp) p.2 p.1) :=
    contMDiff_globalFlow_joint_of_compactSupport v hv hsupp
  have hpair : ContMDiff I (𝓘(ℝ, ℝ).prod I) (↑(⊤ : ℕ∞) : WithTop ℕ∞)
      (fun x : M => (morseFarExpandTimeSmooth c ε δ ρ ρ' (f x), x)) :=
    hτ.prodMk (contMDiff_id : ContMDiff I I (↑(⊤ : ℕ∞) : WithTop ℕ∞) (fun x : M => x))
  have hcomp : ContMDiff I I (↑(⊤ : ℕ∞) : WithTop ℕ∞)
      (fun x : M => curveAt v (exists_globalIntegralCurve_of_compactSupport v hv hsupp)
        (morseFarExpandTimeSmooth c ε δ ρ ρ' (f x), x).2
        (morseFarExpandTimeSmooth c ε δ ρ ρ' (f x), x).1) := by
    have hc := hjoint.comp hpair
    simpa [Function.comp_def] using hc
  change ContMDiff I I (↑(⊤ : ℕ∞) : WithTop ℕ∞)
    (fun x : M => curveAt v (exists_globalIntegralCurve_of_compactSupport v hv hsupp) x
      (morseFarExpandTimeSmooth c ε δ ρ ρ' (f x)))
  exact hcomp

theorem morseFarExpandMapSmooth_deep {m : ℕ} (c ε δ ρ ρ' : ℝ) {H : Type}
    [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} [I.Boundaryless]
    [IsManifold I (↑(⊤ : ℕ∞) : WithTop ℕ∞) M] (f : M → ℝ)
    (v : (x : M) → TangentSpace I x)
    (hv : ContMDiff I (I.prod 𝓘(ℝ, MorseModel (m + 1))) (↑(⊤ : ℕ∞) : WithTop ℕ∞)
      (fun x : M => (⟨x, v x⟩ : TangentBundle I M)))
    (hsupp : IsCompact (tsupport v))
    (hρ : 0 < ρ) {x : M} (hx : f x ≤ c - ε - δ + ρ') :
    morseFarExpandMapSmooth c ε δ ρ ρ' f v hv hsupp x = x := by
  dsimp [morseFarExpandMapSmooth]
  rw [morseFarExpandTimeSmooth_zero hρ hx]
  exact curveAt_zero v (exists_globalIntegralCurve_of_compactSupport v hv hsupp) x

theorem morseFarExpandMapSmooth_value {m : ℕ} (c ε r δ ρ ρ' : ℝ) {H : Type}
    [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} [I.Boundaryless]
    [IsManifold I (↑(⊤ : ℕ∞) : WithTop ℕ∞) M] {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) (↑(⊤ : ℕ∞) : WithTop ℕ∞) f)
    (hε : 0 < ε) (hδ : 0 < δ) (hρ : 0 < ρ) (hρ' : 0 < ρ') (hr2 : r ^ 2 = 2 * ε)
    (v : (x : M) → TangentSpace I x)
    (hv : ContMDiff I (I.prod 𝓘(ℝ, MorseModel (m + 1))) (↑(⊤ : ℕ∞) : WithTop ℕ∞)
      (fun x : M => (⟨x, v x⟩ : TangentBundle I M)))
    (hsupp : IsCompact (tsupport v))
    (hdfOn : ∀ x ∈ f ⁻¹' Set.Icc (c - ε - δ) (c + r ^ 2 / 2),
      (NormedSpace.fromTangentSpace (f x)) ((mfderiv I 𝓘(ℝ, ℝ) f x) (v x)) = -1)
    (hrate : ∀ x,
      -1 ≤ (NormedSpace.fromTangentSpace (f x)) ((mfderiv I 𝓘(ℝ, ℝ) f x) (v x)) ∧
      (NormedSpace.fromTangentSpace (f x)) ((mfderiv I 𝓘(ℝ, ℝ) f x) (v x)) ≤ 0)
    (z : SublevelSpace f (c - ε)) :
    f (morseFarExpandMapSmooth c ε δ ρ ρ' f v hv hsupp z.1) =
      f z.1 - morseFarExpandTimeSmooth c ε δ ρ ρ' (f z.1) := by
  have hval := morseRoundedCollarMapSmooth_value (n := m + 1) c ε r δ ρ ρ' hf hε hδ hρ hρ' hr2
    v hv hsupp hdfOn hrate z
  dsimp [morseFarExpandMapSmooth]
  exact hval

theorem morseFarExpandMapSmooth_mem_upper {m : ℕ} (c ε r δ ρ ρ' : ℝ) {H : Type}
    [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} [I.Boundaryless]
    [IsManifold I (↑(⊤ : ℕ∞) : WithTop ℕ∞) M] {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) (↑(⊤ : ℕ∞) : WithTop ℕ∞) f)
    (hε : 0 < ε) (hδ : 0 < δ) (hρ : 0 < ρ) (hρ' : 0 < ρ') (hr2 : r ^ 2 = 2 * ε)
    (v : (x : M) → TangentSpace I x)
    (hv : ContMDiff I (I.prod 𝓘(ℝ, MorseModel (m + 1))) (↑(⊤ : ℕ∞) : WithTop ℕ∞)
      (fun x : M => (⟨x, v x⟩ : TangentBundle I M)))
    (hsupp : IsCompact (tsupport v))
    (hdfOn : ∀ x ∈ f ⁻¹' Set.Icc (c - ε - δ) (c + r ^ 2 / 2),
      (NormedSpace.fromTangentSpace (f x)) ((mfderiv I 𝓘(ℝ, ℝ) f x) (v x)) = -1)
    (hrate : ∀ x,
      -1 ≤ (NormedSpace.fromTangentSpace (f x)) ((mfderiv I 𝓘(ℝ, ℝ) f x) (v x)) ∧
      (NormedSpace.fromTangentSpace (f x)) ((mfderiv I 𝓘(ℝ, ℝ) f x) (v x)) ≤ 0)
    (z : SublevelSpace f (c - ε)) :
    f (morseFarExpandMapSmooth c ε δ ρ ρ' f v hv hsupp z.1) ≤ c + r ^ 2 / 2 := by
  have hval := morseFarExpandMapSmooth_value (m := m) (c := c) (ε := ε) (r := r) (δ := δ)
    (ρ := ρ) (ρ' := ρ') (hf := hf) (hε := hε) (hδ := hδ) (hρ := hρ) (hρ' := hρ') (hr2 := hr2)
    (v := v) (hv := hv) (hsupp := hsupp) (hdfOn := hdfOn) (hrate := hrate) z
  rw [hval]
  have hle := morseFarExpandTimeSmooth_levelMap_le_top (c := c) (ε := ε) (δ := δ) (ρ := ρ)
    (ρ' := ρ') hρ hρ' hε hδ (show f z.1 ≤ c - ε from z.2)
  have hr2' : c + ε = c + r ^ 2 / 2 := by
    rw [hr2]
    ring
  rw [← hr2']
  exact hle

theorem morseFarExpandMapSmooth_left_inv {m : ℕ} (c ε r δ ρ ρ' : ℝ) {H : Type}
    [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} [I.Boundaryless]
    [IsManifold I (↑(⊤ : ℕ∞) : WithTop ℕ∞) M] {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) (↑(⊤ : ℕ∞) : WithTop ℕ∞) f)
    (hε : 0 < ε) (hδ : 0 < δ) (hρ : 0 < ρ) (hρ' : 0 < ρ') (hρρ' : ρ + ρ' ≤ δ)
    (v : (x : M) → TangentSpace I x)
    (hv : ContMDiff I (I.prod 𝓘(ℝ, MorseModel (m + 1))) (↑(⊤ : ℕ∞) : WithTop ℕ∞)
      (fun x : M => (⟨x, v x⟩ : TangentBundle I M)))
    (hsupp : IsCompact (tsupport v))
    (hdfOn : ∀ x ∈ f ⁻¹' Set.Icc (c - ε - δ) (c + r ^ 2 / 2),
      (NormedSpace.fromTangentSpace (f x)) ((mfderiv I 𝓘(ℝ, ℝ) f x) (v x)) = -1)
    (hrate : ∀ x,
      -1 ≤ (NormedSpace.fromTangentSpace (f x)) ((mfderiv I 𝓘(ℝ, ℝ) f x) (v x)) ∧
      (NormedSpace.fromTangentSpace (f x)) ((mfderiv I 𝓘(ℝ, ℝ) f x) (v x)) ≤ 0)
    {y : M} (hy : f y ≤ c + r ^ 2 / 2) :
    morseFarExpandMapSmooth c ε δ ρ ρ' f v hv hsupp
      (morseFarExpandMapInverse c ε δ ρ ρ' f v hv hsupp hρ hρ' hε hδ hρρ' y) = y := by
  let hcomplete : ∀ x : M, ∃ γ : ℝ → M, γ 0 = x ∧ IsMIntegralCurve γ v :=
    exists_globalIntegralCurve_of_compactSupport v hv hsupp
  let u : ℝ := f y
  let s : ℝ := morseFarExpandLevelInverse c ε δ ρ ρ' hρ hρ' hε hδ hρρ' u
  let t : ℝ := u - s
  have hspec : s - morseFarExpandTimeSmooth c ε δ ρ ρ' s = u :=
    morseFarExpandLevelInverse_spec hρ hρ' hε hδ hρρ' u
  have hτs : morseFarExpandTimeSmooth c ε δ ρ ρ' s = s - u := by linarith
  have hGval : f (morseFarExpandMapInverse c ε δ ρ ρ' f v hv hsupp hρ hρ' hε hδ hρρ' y) = s := by
    have hval := morseFarExpandMapInverse_value (m := m) (c := c) (ε := ε) (r := r) (δ := δ)
      (ρ := ρ) (ρ' := ρ') (hf := hf) (hε := hε) (hδ := hδ) (hρ := hρ) (hρ' := hρ')
      (hρρ' := hρρ') (v := v) (hv := hv) (hsupp := hsupp) (hdfOn := hdfOn) (hrate := hrate)
      (y := y) hy
    exact hval
  have hG : morseFarExpandMapInverse c ε δ ρ ρ' f v hv hsupp hρ hρ' hε hδ hρρ' y =
      curveAt v hcomplete y t := by
    dsimp [morseFarExpandMapInverse, t, u, s]
  have hτG : morseFarExpandTimeSmooth c ε δ ρ ρ'
      (f (morseFarExpandMapInverse c ε δ ρ ρ' f v hv hsupp hρ hρ' hε hδ hρρ' y)) = s - u := by
    rw [hGval]
    exact hτs
  have hF : morseFarExpandMapSmooth c ε δ ρ ρ' f v hv hsupp
      (morseFarExpandMapInverse c ε δ ρ ρ' f v hv hsupp hρ hρ' hε hδ hρρ' y) =
      curveAt v hcomplete (morseFarExpandMapInverse c ε δ ρ ρ' f v hv hsupp hρ hρ' hε hδ hρρ' y)
        (morseFarExpandTimeSmooth c ε δ ρ ρ'
          (f (morseFarExpandMapInverse c ε δ ρ ρ' f v hv hsupp hρ hρ' hε hδ hρρ' y))) := by
    dsimp [morseFarExpandMapSmooth]
  rw [hF, hτG, hG]
  have hadd : t + (s - u) = 0 := by
    dsimp [t]
    ring
  have hc := (curveAt_add v (hv.of_le (by norm_num))
    hcomplete y t (s - u)).symm
  rw [hc]
  rw [hadd]
  exact curveAt_zero v hcomplete y

theorem morseFarExpandMapInverse_left_inv {m : ℕ} (c ε r δ ρ ρ' : ℝ) {H : Type}
    [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} [I.Boundaryless]
    [IsManifold I (↑(⊤ : ℕ∞) : WithTop ℕ∞) M] {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) (↑(⊤ : ℕ∞) : WithTop ℕ∞) f)
    (hε : 0 < ε) (hδ : 0 < δ) (hρ : 0 < ρ) (hρ' : 0 < ρ') (hr2 : r ^ 2 = 2 * ε)
    (hρρ' : ρ + ρ' ≤ δ)
    (v : (x : M) → TangentSpace I x)
    (hv : ContMDiff I (I.prod 𝓘(ℝ, MorseModel (m + 1))) (↑(⊤ : ℕ∞) : WithTop ℕ∞)
      (fun x : M => (⟨x, v x⟩ : TangentBundle I M)))
    (hsupp : IsCompact (tsupport v))
    (hdfOn : ∀ x ∈ f ⁻¹' Set.Icc (c - ε - δ) (c + r ^ 2 / 2),
      (NormedSpace.fromTangentSpace (f x)) ((mfderiv I 𝓘(ℝ, ℝ) f x) (v x)) = -1)
    (hrate : ∀ x,
      -1 ≤ (NormedSpace.fromTangentSpace (f x)) ((mfderiv I 𝓘(ℝ, ℝ) f x) (v x)) ∧
      (NormedSpace.fromTangentSpace (f x)) ((mfderiv I 𝓘(ℝ, ℝ) f x) (v x)) ≤ 0)
    {x : M} (hx : f x ≤ c - ε) :
    morseFarExpandMapInverse c ε δ ρ ρ' f v hv hsupp hρ hρ' hε hδ hρρ'
      (morseFarExpandMapSmooth c ε δ ρ ρ' f v hv hsupp x) = x := by
  let hcomplete : ∀ x : M, ∃ γ : ℝ → M, γ 0 = x ∧ IsMIntegralCurve γ v :=
    exists_globalIntegralCurve_of_compactSupport v hv hsupp
  let u : ℝ := f x
  have hspec : ∀ w : ℝ, morseFarExpandLevelInverse c ε δ ρ ρ' hρ hρ' hε hδ hρρ' w -
        morseFarExpandTimeSmooth c ε δ ρ ρ'
          (morseFarExpandLevelInverse c ε δ ρ ρ' hρ hρ' hε hδ hρρ' w) = w :=
    fun w => morseFarExpandLevelInverse_spec hρ hρ' hε hδ hρρ' w
  have hvalF : f (morseFarExpandMapSmooth c ε δ ρ ρ' f v hv hsupp x) =
      u - morseFarExpandTimeSmooth c ε δ ρ ρ' u := by
    have hval := morseFarExpandMapSmooth_value (m := m) (c := c) (ε := ε) (r := r) (δ := δ)
      (ρ := ρ) (ρ' := ρ') (hf := hf) (hε := hε) (hδ := hδ) (hρ := hρ) (hρ' := hρ')
      (hr2 := hr2) (v := v) (hv := hv) (hsupp := hsupp) (hdfOn := hdfOn) (hrate := hrate)
      (z := ⟨x, hx⟩)
    dsimp [u] at hval
    exact hval
  let L : ℝ → ℝ := fun w => w - morseFarExpandTimeSmooth c ε δ ρ ρ' w
  have hstrict : StrictMono L := by
    intro t₁ t₂ hlt
    dsimp [L]
    exact morseFarExpandTimeSmooth_levelMap_strictMono hρ hρ' hε hδ hlt
  have hsL : morseFarExpandLevelInverse c ε δ ρ ρ' hρ hρ' hε hδ hρρ' (L u) = u := by
    have h₁ : L (morseFarExpandLevelInverse c ε δ ρ ρ' hρ hρ' hε hδ hρρ' (L u)) = L u := by
      dsimp [L]
      exact hspec (L u)
    exact hstrict.injective h₁
  have htime : u - morseFarExpandTimeSmooth c ε δ ρ ρ' u -
      morseFarExpandLevelInverse c ε δ ρ ρ' hρ hρ' hε hδ hρρ'
        (u - morseFarExpandTimeSmooth c ε δ ρ ρ' u) =
      -morseFarExpandTimeSmooth c ε δ ρ ρ' u := by
    have hmain : u - morseFarExpandTimeSmooth c ε δ ρ ρ' u = L u := by
      dsimp [L]
    rw [hmain]
    rw [hsL]
    dsimp [L]
    ring
  have hF : morseFarExpandMapSmooth c ε δ ρ ρ' f v hv hsupp x = curveAt v hcomplete x
      (morseFarExpandTimeSmooth c ε δ ρ ρ' u) := by
    dsimp [morseFarExpandMapSmooth]
  have hG : morseFarExpandMapInverse c ε δ ρ ρ' f v hv hsupp hρ hρ' hε hδ hρρ'
      (morseFarExpandMapSmooth c ε δ ρ ρ' f v hv hsupp x) =
      curveAt v hcomplete (morseFarExpandMapSmooth c ε δ ρ ρ' f v hv hsupp x)
        (f (morseFarExpandMapSmooth c ε δ ρ ρ' f v hv hsupp x) -
          morseFarExpandLevelInverse c ε δ ρ ρ' hρ hρ' hε hδ hρρ'
            (f (morseFarExpandMapSmooth c ε δ ρ ρ' f v hv hsupp x))) := by
    dsimp [morseFarExpandMapInverse]
  rw [hG, hvalF, hF, htime]
  have hc := (curveAt_add v (hv.of_le (by norm_num))
    hcomplete x (morseFarExpandTimeSmooth c ε δ ρ ρ' u)
    (-morseFarExpandTimeSmooth c ε δ ρ ρ' u)).symm
  rw [hc]
  have hz : morseFarExpandTimeSmooth c ε δ ρ ρ' u + -morseFarExpandTimeSmooth c ε δ ρ ρ' u = 0 := by
    ring
  rw [hz]
  exact curveAt_zero v hcomplete x

theorem morseFarExpandMapInverse_mem_lower {m : ℕ} (c ε r δ ρ ρ' : ℝ) {H : Type}
    [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} [I.Boundaryless]
    [IsManifold I (↑(⊤ : ℕ∞) : WithTop ℕ∞) M] {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) (↑(⊤ : ℕ∞) : WithTop ℕ∞) f)
    (hε : 0 < ε) (hδ : 0 < δ) (hρ : 0 < ρ) (hρ' : 0 < ρ') (hr2 : r ^ 2 = 2 * ε)
    (hρρ' : ρ + ρ' ≤ δ)
    (v : (x : M) → TangentSpace I x)
    (hv : ContMDiff I (I.prod 𝓘(ℝ, MorseModel (m + 1))) (↑(⊤ : ℕ∞) : WithTop ℕ∞)
      (fun x : M => (⟨x, v x⟩ : TangentBundle I M)))
    (hsupp : IsCompact (tsupport v))
    (hdfOn : ∀ x ∈ f ⁻¹' Set.Icc (c - ε - δ) (c + r ^ 2 / 2),
      (NormedSpace.fromTangentSpace (f x)) ((mfderiv I 𝓘(ℝ, ℝ) f x) (v x)) = -1)
    (hrate : ∀ x,
      -1 ≤ (NormedSpace.fromTangentSpace (f x)) ((mfderiv I 𝓘(ℝ, ℝ) f x) (v x)) ∧
      (NormedSpace.fromTangentSpace (f x)) ((mfderiv I 𝓘(ℝ, ℝ) f x) (v x)) ≤ 0)
    {y : M} (hy : f y ≤ c + r ^ 2 / 2) :
    f (morseFarExpandMapInverse c ε δ ρ ρ' f v hv hsupp hρ hρ' hε hδ hρρ' y) ≤ c - ε := by
  have hval := morseFarExpandMapInverse_value (m := m) (c := c) (ε := ε) (r := r) (δ := δ)
    (ρ := ρ) (ρ' := ρ') (hf := hf) (hε := hε) (hδ := hδ) (hρ := hρ) (hρ' := hρ')
    (hρρ' := hρρ') (v := v) (hv := hv) (hsupp := hsupp) (hdfOn := hdfOn) (hrate := hrate)
    (y := y) hy
  rw [hval]
  have hr2' : c + ε = c + r ^ 2 / 2 := by rw [hr2]; ring
  exact morseFarExpandLevelInverse_mem_lower hρ hρ' hε hδ hρρ' (f y) (by rwa [← hr2'] at hy)

theorem morseFarExpandMapSmooth_boundary {m : ℕ} (c ε r δ ρ ρ' : ℝ) {H : Type}
    [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} [I.Boundaryless]
    [IsManifold I (↑(⊤ : ℕ∞) : WithTop ℕ∞) M] {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) (↑(⊤ : ℕ∞) : WithTop ℕ∞) f)
    (hε : 0 < ε) (hδ : 0 < δ) (hρ : 0 < ρ) (hρ' : 0 < ρ') (hr2 : r ^ 2 = 2 * ε)
    (hρρ' : ρ + ρ' ≤ δ)
    (v : (x : M) → TangentSpace I x)
    (hv : ContMDiff I (I.prod 𝓘(ℝ, MorseModel (m + 1))) (↑(⊤ : ℕ∞) : WithTop ℕ∞)
      (fun x : M => (⟨x, v x⟩ : TangentBundle I M)))
    (hsupp : IsCompact (tsupport v))
    (hdfOn : ∀ x ∈ f ⁻¹' Set.Icc (c - ε - δ) (c + r ^ 2 / 2),
      (NormedSpace.fromTangentSpace (f x)) ((mfderiv I 𝓘(ℝ, ℝ) f x) (v x)) = -1)
    (hrate : ∀ x,
      -1 ≤ (NormedSpace.fromTangentSpace (f x)) ((mfderiv I 𝓘(ℝ, ℝ) f x) (v x)) ∧
      (NormedSpace.fromTangentSpace (f x)) ((mfderiv I 𝓘(ℝ, ℝ) f x) (v x)) ≤ 0)
    (z : SublevelSpace f (c - ε)) (hz : f z.1 = c - ε) :
    f (morseFarExpandMapSmooth c ε δ ρ ρ' f v hv hsupp z.1) = c + r ^ 2 / 2 := by
  have hval := morseFarExpandMapSmooth_value (m := m) (c := c) (ε := ε) (r := r) (δ := δ)
    (ρ := ρ) (ρ' := ρ') (hf := hf) (hε := hε) (hδ := hδ) (hρ := hρ) (hρ' := hρ')
    (hr2 := hr2) (v := v) (hv := hv) (hsupp := hsupp) (hdfOn := hdfOn) (hrate := hrate) z
  rw [hval, hz]
  have htop : (c - ε) - morseFarExpandTimeSmooth c ε δ ρ ρ' (c - ε) = c + ε := by
    rw [morseFarExpandTimeSmooth_top hρ hε hδ hρρ']
    ring
  have hr2' : c + ε = c + r ^ 2 / 2 := by rw [hr2]; ring
  rw [← hr2']
  exact htop

theorem morseFarExpandMapSmooth_strict {m : ℕ} (c ε r δ ρ ρ' : ℝ) {H : Type}
    [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} [I.Boundaryless]
    [IsManifold I (↑(⊤ : ℕ∞) : WithTop ℕ∞) M] {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) (↑(⊤ : ℕ∞) : WithTop ℕ∞) f)
    (hε : 0 < ε) (hδ : 0 < δ) (hρ : 0 < ρ) (hρ' : 0 < ρ') (hr2 : r ^ 2 = 2 * ε)
    (hρρ' : ρ + ρ' ≤ δ)
    (v : (x : M) → TangentSpace I x)
    (hv : ContMDiff I (I.prod 𝓘(ℝ, MorseModel (m + 1))) (↑(⊤ : ℕ∞) : WithTop ℕ∞)
      (fun x : M => (⟨x, v x⟩ : TangentBundle I M)))
    (hsupp : IsCompact (tsupport v))
    (hdfOn : ∀ x ∈ f ⁻¹' Set.Icc (c - ε - δ) (c + r ^ 2 / 2),
      (NormedSpace.fromTangentSpace (f x)) ((mfderiv I 𝓘(ℝ, ℝ) f x) (v x)) = -1)
    (hrate : ∀ x,
      -1 ≤ (NormedSpace.fromTangentSpace (f x)) ((mfderiv I 𝓘(ℝ, ℝ) f x) (v x)) ∧
      (NormedSpace.fromTangentSpace (f x)) ((mfderiv I 𝓘(ℝ, ℝ) f x) (v x)) ≤ 0)
    (z : SublevelSpace f (c - ε)) (hz : f z.1 < c - ε) :
    f (morseFarExpandMapSmooth c ε δ ρ ρ' f v hv hsupp z.1) < c + r ^ 2 / 2 := by
  have hval := morseFarExpandMapSmooth_value (m := m) (c := c) (ε := ε) (r := r) (δ := δ)
    (ρ := ρ) (ρ' := ρ') (hf := hf) (hε := hε) (hδ := hδ) (hρ := hρ) (hρ' := hρ')
    (hr2 := hr2) (v := v) (hv := hv) (hsupp := hsupp) (hdfOn := hdfOn) (hrate := hrate) z
  rw [hval]
  have htop : (c - ε) - morseFarExpandTimeSmooth c ε δ ρ ρ' (c - ε) = c + ε := by
    rw [morseFarExpandTimeSmooth_top hρ hε hδ hρρ']
    ring
  have hr2' : c + ε = c + r ^ 2 / 2 := by rw [hr2]; ring
  rw [← hr2']
  have hmono : f z.1 - morseFarExpandTimeSmooth c ε δ ρ ρ' (f z.1) <
      (c - ε) - morseFarExpandTimeSmooth c ε δ ρ ρ' (c - ε) :=
    morseFarExpandTimeSmooth_levelMap_strictMono hρ hρ' hε hδ hz
  calc
    f z.1 - morseFarExpandTimeSmooth c ε δ ρ ρ' (f z.1) <
        (c - ε) - morseFarExpandTimeSmooth c ε δ ρ ρ' (c - ε) := hmono
    _ = c + ε := htop

theorem morseFarExpandMapInverse_boundary {m : ℕ} (c ε r δ ρ ρ' : ℝ) {H : Type}
    [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} [I.Boundaryless]
    [IsManifold I (↑(⊤ : ℕ∞) : WithTop ℕ∞) M] {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) (↑(⊤ : ℕ∞) : WithTop ℕ∞) f)
    (hε : 0 < ε) (hδ : 0 < δ) (hρ : 0 < ρ) (hρ' : 0 < ρ') (hr2 : r ^ 2 = 2 * ε)
    (hρρ' : ρ + ρ' ≤ δ)
    (v : (x : M) → TangentSpace I x)
    (hv : ContMDiff I (I.prod 𝓘(ℝ, MorseModel (m + 1))) (↑(⊤ : ℕ∞) : WithTop ℕ∞)
      (fun x : M => (⟨x, v x⟩ : TangentBundle I M)))
    (hsupp : IsCompact (tsupport v))
    (hdfOn : ∀ x ∈ f ⁻¹' Set.Icc (c - ε - δ) (c + r ^ 2 / 2),
      (NormedSpace.fromTangentSpace (f x)) ((mfderiv I 𝓘(ℝ, ℝ) f x) (v x)) = -1)
    (hrate : ∀ x,
      -1 ≤ (NormedSpace.fromTangentSpace (f x)) ((mfderiv I 𝓘(ℝ, ℝ) f x) (v x)) ∧
      (NormedSpace.fromTangentSpace (f x)) ((mfderiv I 𝓘(ℝ, ℝ) f x) (v x)) ≤ 0)
    {y : M} (hy : f y = c + r ^ 2 / 2) :
    f (morseFarExpandMapInverse c ε δ ρ ρ' f v hv hsupp hρ hρ' hε hδ hρρ' y) = c - ε := by
  have hval := morseFarExpandMapInverse_value (m := m) (c := c) (ε := ε) (r := r) (δ := δ)
    (ρ := ρ) (ρ' := ρ') (hf := hf) (hε := hε) (hδ := hδ) (hρ := hρ) (hρ' := hρ')
    (hρρ' := hρρ') (v := v) (hv := hv) (hsupp := hsupp) (hdfOn := hdfOn) (hrate := hrate)
    (y := y) (le_of_eq hy)
  rw [hval]
  let L : ℝ → ℝ := fun t => t - morseFarExpandTimeSmooth c ε δ ρ ρ' t
  have hstrict : StrictMono L := by
    intro t₁ t₂ hlt
    dsimp [L]
    exact morseFarExpandTimeSmooth_levelMap_strictMono hρ hρ' hε hδ hlt
  have hspec : morseFarExpandLevelInverse c ε δ ρ ρ' hρ hρ' hε hδ hρρ' (f y) -
      morseFarExpandTimeSmooth c ε δ ρ ρ'
        (morseFarExpandLevelInverse c ε δ ρ ρ' hρ hρ' hε hδ hρρ' (f y)) = f y :=
    morseFarExpandLevelInverse_spec hρ hρ' hε hδ hρρ' (f y)
  have htop : (c - ε) - morseFarExpandTimeSmooth c ε δ ρ ρ' (c - ε) = c + ε := by
    rw [morseFarExpandTimeSmooth_top hρ hε hδ hρρ']
    ring
  have hr2' : c + ε = c + r ^ 2 / 2 := by rw [hr2]; ring
  apply hstrict.injective
  dsimp [L]
  rw [hspec, hy, ← hr2']
  exact htop.symm

theorem morseFarExpandMapInverse_strict {m : ℕ} (c ε r δ ρ ρ' : ℝ) {H : Type}
    [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} [I.Boundaryless]
    [IsManifold I (↑(⊤ : ℕ∞) : WithTop ℕ∞) M] {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) (↑(⊤ : ℕ∞) : WithTop ℕ∞) f)
    (hε : 0 < ε) (hδ : 0 < δ) (hρ : 0 < ρ) (hρ' : 0 < ρ') (hr2 : r ^ 2 = 2 * ε)
    (hρρ' : ρ + ρ' ≤ δ)
    (v : (x : M) → TangentSpace I x)
    (hv : ContMDiff I (I.prod 𝓘(ℝ, MorseModel (m + 1))) (↑(⊤ : ℕ∞) : WithTop ℕ∞)
      (fun x : M => (⟨x, v x⟩ : TangentBundle I M)))
    (hsupp : IsCompact (tsupport v))
    (hdfOn : ∀ x ∈ f ⁻¹' Set.Icc (c - ε - δ) (c + r ^ 2 / 2),
      (NormedSpace.fromTangentSpace (f x)) ((mfderiv I 𝓘(ℝ, ℝ) f x) (v x)) = -1)
    (hrate : ∀ x,
      -1 ≤ (NormedSpace.fromTangentSpace (f x)) ((mfderiv I 𝓘(ℝ, ℝ) f x) (v x)) ∧
      (NormedSpace.fromTangentSpace (f x)) ((mfderiv I 𝓘(ℝ, ℝ) f x) (v x)) ≤ 0)
    {y : M} (hy : f y < c + r ^ 2 / 2) :
    f (morseFarExpandMapInverse c ε δ ρ ρ' f v hv hsupp hρ hρ' hε hδ hρρ' y) < c - ε := by
  have hval := morseFarExpandMapInverse_value (m := m) (c := c) (ε := ε) (r := r) (δ := δ)
    (ρ := ρ) (ρ' := ρ') (hf := hf) (hε := hε) (hδ := hδ) (hρ := hρ) (hρ' := hρ')
    (hρρ' := hρρ') (v := v) (hv := hv) (hsupp := hsupp) (hdfOn := hdfOn) (hrate := hrate)
    (y := y) (le_of_lt hy)
  rw [hval]
  let L : ℝ → ℝ := fun t => t - morseFarExpandTimeSmooth c ε δ ρ ρ' t
  have hstrict : StrictMono L := by
    intro t₁ t₂ hlt
    dsimp [L]
    exact morseFarExpandTimeSmooth_levelMap_strictMono hρ hρ' hε hδ hlt
  have hspec : morseFarExpandLevelInverse c ε δ ρ ρ' hρ hρ' hε hδ hρρ' (f y) -
      morseFarExpandTimeSmooth c ε δ ρ ρ'
        (morseFarExpandLevelInverse c ε δ ρ ρ' hρ hρ' hε hδ hρρ' (f y)) = f y :=
    morseFarExpandLevelInverse_spec hρ hρ' hε hδ hρρ' (f y)
  have htop : (c - ε) - morseFarExpandTimeSmooth c ε δ ρ ρ' (c - ε) = c + ε := by
    rw [morseFarExpandTimeSmooth_top hρ hε hδ hρρ']
    ring
  have hr2' : c + ε = c + r ^ 2 / 2 := by rw [hr2]; ring
  have hlt : f y < (c - ε) - morseFarExpandTimeSmooth c ε δ ρ ρ' (c - ε) := by
    rw [htop, hr2']
    exact hy
  have hlt' : morseFarExpandLevelInverse c ε δ ρ ρ' hρ hρ' hε hδ hρρ' (f y) -
      morseFarExpandTimeSmooth c ε δ ρ ρ'
        (morseFarExpandLevelInverse c ε δ ρ ρ' hρ hρ' hε hδ hρρ' (f y)) <
      (c - ε) - morseFarExpandTimeSmooth c ε δ ρ ρ' (c - ε) := by
    rwa [← hspec] at hlt
  exact (hstrict.lt_iff_lt).1 hlt'

noncomputable def morseFarExpandMapSmoothSublevelDiffeomorph {m : ℕ} (c ε r δ ρ ρ' : ℝ) {H : Type}
    [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} [I.Boundaryless]
    [IsManifold I (↑(⊤ : ℕ∞) : WithTop ℕ∞) M] {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) (↑(⊤ : ℕ∞) : WithTop ℕ∞) f)
    (hreg₁ : ∀ x : M, f x = c - ε → ¬ IsCriticalPointAt I f x)
    (hreg₂ : ∀ x : M, f x = c + r ^ 2 / 2 → ¬ IsCriticalPointAt I f x)
    (hε : 0 < ε) (hδ : 0 < δ) (hρ : 0 < ρ) (hρ' : 0 < ρ') (hr2 : r ^ 2 = 2 * ε)
    (hρρ' : ρ + ρ' ≤ δ)
    (v : (x : M) → TangentSpace I x)
    (hv : ContMDiff I (I.prod 𝓘(ℝ, MorseModel (m + 1))) (↑(⊤ : ℕ∞) : WithTop ℕ∞)
      (fun x : M => (⟨x, v x⟩ : TangentBundle I M)))
    (hsupp : IsCompact (tsupport v))
    (hdfOn : ∀ x ∈ f ⁻¹' Set.Icc (c - ε - δ) (c + r ^ 2 / 2),
      (NormedSpace.fromTangentSpace (f x)) ((mfderiv I 𝓘(ℝ, ℝ) f x) (v x)) = -1)
    (hrate : ∀ x,
      -1 ≤ (NormedSpace.fromTangentSpace (f x)) ((mfderiv I 𝓘(ℝ, ℝ) f x) (v x)) ∧
      (NormedSpace.fromTangentSpace (f x)) ((mfderiv I 𝓘(ℝ, ℝ) f x) (v x)) ≤ 0) :
    @Diffeomorph ℝ _ (MorseModel (m + 1)) _ _ (MorseModel (m + 1)) _ _
      (MorseHalfSpace m) _ (MorseHalfSpace m) _ (morseModelWithCornersHalfSpace m)
      (morseModelWithCornersHalfSpace m)
      (SublevelSpace f (c - ε)) _
      (manifoldSublevelChartedSpace I f (c - ε) hf hreg₁)
      (SublevelSpace f (c + r ^ 2 / 2)) _
      (manifoldSublevelChartedSpace I f (c + r ^ 2 / 2) hf hreg₂)
      (⊤ : ℕ∞) := by
  let _ : ChartedSpace (MorseHalfSpace m) (SublevelSpace f (c - ε)) :=
    manifoldSublevelChartedSpace I f (c - ε) hf hreg₁
  let _ : ChartedSpace (MorseHalfSpace m) (SublevelSpace f (c + r ^ 2 / 2)) :=
    manifoldSublevelChartedSpace I f (c + r ^ 2 / 2) hf hreg₂
  let F : M → M := morseFarExpandMapSmooth c ε δ ρ ρ' f v hv hsupp
  let G : M → M := morseFarExpandMapInverse c ε δ ρ ρ' f v hv hsupp hρ hρ' hε hδ hρρ'
  have hFsm : ContMDiff I I (↑(⊤ : ℕ∞) : WithTop ℕ∞) F := by
    dsimp [F]
    exact contMDiff_morseFarExpandMapSmooth (m := m) (c := c) (ε := ε) (δ := δ) (ρ := ρ)
      (ρ' := ρ') (f := f) (v := v) (hv := hv) (hsupp := hsupp) hρ hρ' hδ hf
  have hGsm : ContMDiff I I (↑(⊤ : ℕ∞) : WithTop ℕ∞) G := by
    dsimp [G]
    exact contMDiff_morseFarExpandMapInverse (m := m) (c := c) (ε := ε) (δ := δ) (ρ := ρ)
      (ρ' := ρ') (f := f) (hf := hf) (v := v) (hv := hv) (hsupp := hsupp) hρ hρ' hε hδ hρρ'
  have hmapF : ∀ x : M, f x ≤ c - ε → f (F x) ≤ c + r ^ 2 / 2 := by
    intro x hx
    dsimp [F]
    exact morseFarExpandMapSmooth_mem_upper (m := m) (c := c) (ε := ε) (r := r) (δ := δ)
      (ρ := ρ) (ρ' := ρ') (hf := hf) (hε := hε) (hδ := hδ) (hρ := hρ) (hρ' := hρ')
      (hr2 := hr2) (v := v) (hv := hv) (hsupp := hsupp) (hdfOn := hdfOn) (hrate := hrate)
      ⟨x, hx⟩
  have hbndF : ∀ x : M, f x = c - ε → f (F x) = c + r ^ 2 / 2 := by
    intro x hx
    dsimp [F]
    exact morseFarExpandMapSmooth_boundary (m := m) (c := c) (ε := ε) (r := r) (δ := δ)
      (ρ := ρ) (ρ' := ρ') (hf := hf) (hε := hε) (hδ := hδ) (hρ := hρ) (hρ' := hρ')
      (hr2 := hr2) (hρρ' := hρρ') (v := v) (hv := hv) (hsupp := hsupp) (hdfOn := hdfOn)
      (hrate := hrate) ⟨x, le_of_eq hx⟩ hx
  have hstrictF : ∀ x : M, f x < c - ε → f (F x) < c + r ^ 2 / 2 := by
    intro x hx
    dsimp [F]
    exact morseFarExpandMapSmooth_strict (m := m) (c := c) (ε := ε) (r := r) (δ := δ)
      (ρ := ρ) (ρ' := ρ') (hf := hf) (hε := hε) (hδ := hδ) (hρ := hρ) (hρ' := hρ')
      (hr2 := hr2) (hρρ' := hρρ') (v := v) (hv := hv) (hsupp := hsupp) (hdfOn := hdfOn)
      (hrate := hrate) ⟨x, le_of_lt hx⟩ hx
  have hmapG : ∀ y : M, f y ≤ c + r ^ 2 / 2 → f (G y) ≤ c - ε := by
    intro y hy
    dsimp [G]
    exact morseFarExpandMapInverse_mem_lower (m := m) (c := c) (ε := ε) (r := r) (δ := δ)
      (ρ := ρ) (ρ' := ρ') (hf := hf) (hε := hε) (hδ := hδ) (hρ := hρ) (hρ' := hρ')
      (hr2 := hr2) (hρρ' := hρρ') (v := v) (hv := hv) (hsupp := hsupp) (hdfOn := hdfOn)
      (hrate := hrate) hy
  have hbndG : ∀ y : M, f y = c + r ^ 2 / 2 → f (G y) = c - ε := by
    intro y hy
    dsimp [G]
    exact morseFarExpandMapInverse_boundary (m := m) (c := c) (ε := ε) (r := r) (δ := δ)
      (ρ := ρ) (ρ' := ρ') (hf := hf) (hε := hε) (hδ := hδ) (hρ := hρ) (hρ' := hρ')
      (hr2 := hr2) (hρρ' := hρρ') (v := v) (hv := hv) (hsupp := hsupp) (hdfOn := hdfOn)
      (hrate := hrate) hy
  have hstrictG : ∀ y : M, f y < c + r ^ 2 / 2 → f (G y) < c - ε := by
    intro y hy
    dsimp [G]
    exact morseFarExpandMapInverse_strict (m := m) (c := c) (ε := ε) (r := r) (δ := δ)
      (ρ := ρ) (ρ' := ρ') (hf := hf) (hε := hε) (hδ := hδ) (hρ := hρ) (hρ' := hρ')
      (hr2 := hr2) (hρρ' := hρρ') (v := v) (hv := hv) (hsupp := hsupp) (hdfOn := hdfOn)
      (hrate := hrate) hy
  let toFun : SublevelSpace f (c - ε) → SublevelSpace f (c + r ^ 2 / 2) :=
    fun x => ⟨F x.1, hmapF x.1 x.2⟩
  let invFun : SublevelSpace f (c + r ^ 2 / 2) → SublevelSpace f (c - ε) :=
    fun y => ⟨G y.1, hmapG y.1 y.2⟩
  let e : SublevelSpace f (c - ε) ≃ SublevelSpace f (c + r ^ 2 / 2) := by
    refine { toFun := toFun, invFun := invFun, left_inv := ?_, right_inv := ?_ }
    · intro x
      apply Subtype.ext
      dsimp [toFun, invFun, F, G]
      exact morseFarExpandMapInverse_left_inv (m := m) (c := c) (ε := ε) (r := r) (δ := δ)
        (ρ := ρ) (ρ' := ρ') (hf := hf) (hε := hε) (hδ := hδ) (hρ := hρ) (hρ' := hρ')
        (hr2 := hr2) (hρρ' := hρρ') (v := v) (hv := hv) (hsupp := hsupp) (hdfOn := hdfOn)
        (hrate := hrate) (x := x.1) x.2
    · intro y
      apply Subtype.ext
      dsimp [toFun, invFun, F, G]
      exact morseFarExpandMapSmooth_left_inv (m := m) (c := c) (ε := ε) (r := r) (δ := δ)
        (ρ := ρ) (ρ' := ρ') (hf := hf) (hε := hε) (hδ := hδ) (hρ := hρ) (hρ' := hρ')
        (hρρ' := hρρ') (v := v) (hv := hv) (hsupp := hsupp) (hdfOn := hdfOn) (hrate := hrate)
        (y := y.1) y.2
  refine { toEquiv := e, contMDiff_toFun := ?_, contMDiff_invFun := ?_ }
  · have hmain := contMDiff_manifoldSublevelMap (I := I) f f (c - ε) (c + r ^ 2 / 2)
      hf hf hreg₁ hreg₂ F hFsm hmapF hbndF hstrictF
      (hcs₁ := manifoldSublevelChartedSpace I f (c - ε) hf hreg₁)
      (hcs₂ := manifoldSublevelChartedSpace I f (c + r ^ 2 / 2) hf hreg₂)
    exact hmain.congr (fun y => rfl)
  · have hmain := contMDiff_manifoldSublevelMap (I := I) f f (c + r ^ 2 / 2) (c - ε)
      hf hf hreg₂ hreg₁ G hGsm hmapG hbndG hstrictG
      (hcs₁ := manifoldSublevelChartedSpace I f (c + r ^ 2 / 2) hf hreg₂)
      (hcs₂ := manifoldSublevelChartedSpace I f (c - ε) hf hreg₁)
    exact hmain.congr (fun y => rfl)

theorem morseFarExpandTime_antiMonotone {c ε δ : ℝ} (hδ : 0 < δ) (hε : 0 < ε)
    {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) :
    morseFarExpandTime c ε δ t₂ ≤ morseFarExpandTime c ε δ t₁ := by
  by_cases ht₁ : t₁ ≤ c - ε - δ
  · have he₁ : morseFarExpandTime c ε δ t₁ = 0 := morseFarExpandTime_zero ht₁
    rw [he₁]
    exact (morseFarExpandTime_le_zero (c := c) (ε := ε) (δ := δ) hδ hε : morseFarExpandTime c ε δ t₂ ≤ 0)
  · have ht₁' : c - ε - δ < t₁ := lt_of_not_ge ht₁
    have ht₂' : c - ε - δ < t₂ := lt_of_lt_of_le ht₁' ht
    rw [morseFarExpandTime_eq hδ ht₂']
    rw [morseFarExpandTime_eq hδ ht₁']
    have hnum : -(t₂ - c + ε + δ) * (2 * ε) ≤ -(t₁ - c + ε + δ) * (2 * ε) := by
      have hmul : (t₁ - c + ε + δ) * (2 * ε) ≤ (t₂ - c + ε + δ) * (2 * ε) :=
        mul_le_mul_of_nonneg_right (by nlinarith) (by nlinarith only [hε])
      nlinarith only [hmul]
    exact div_le_div_of_nonneg_right hnum (le_of_lt hδ)

theorem morseFarExpandLevel_mono {c ε δ : ℝ} (hδ : 0 < δ) (hε : 0 < ε)
    {t₁ t₂ ρ₁ ρ₂ : ℝ} (ht : t₁ ≤ t₂) (hρ0 : 0 ≤ ρ₁) (hρle : ρ₁ ≤ ρ₂)
    (he2 : morseFarExpandTime c ε δ t₂ ≤ 0) :
    (t₂ - ρ₂ * morseFarExpandTime c ε δ t₂) - (t₁ - ρ₁ * morseFarExpandTime c ε δ t₁) ≥ t₂ - t₁ := by
  have hem := morseFarExpandTime_antiMonotone (c := c) (ε := ε) (δ := δ) hδ hε ht
  have he1 : morseFarExpandTime c ε δ t₁ ≤ 0 :=
    (morseFarExpandTime_le_zero (c := c) (ε := ε) (δ := δ) hδ hε : morseFarExpandTime c ε δ t₁ ≤ 0)
  have h1 : ρ₁ * (morseFarExpandTime c ε δ t₁ - morseFarExpandTime c ε δ t₂) ≥ 0 := by
    exact mul_nonneg hρ0 (sub_nonneg.mpr hem)
  have h2 : (ρ₁ - ρ₂) * morseFarExpandTime c ε δ t₂ ≥ 0 := by
    exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hρle) he2
  have hdiff : ρ₁ * morseFarExpandTime c ε δ t₁ - ρ₂ * morseFarExpandTime c ε δ t₂ ≥ 0 := by
    nlinarith only [h1, h2]
  nlinarith only [hdiff, ht]

theorem morseFarCutoffModel_mono {m k : ℕ} (hk : k ≤ m + 1) (c : ℝ) (r ε' R₀ R₁ : ℝ)
    (hε' : 0 < ε') (hR : R₀ < R₁)
    {y₁ y₂ : MorseModel (m + 1)} (hneg : ‖negPart hk y₂‖ = ‖negPart hk y₁‖)
    (hlev : morseNormalForm hk c y₁ ≤ morseNormalForm hk c y₂) :
    max (Real.smoothStep r (r + ε') (‖posPart hk y₁‖)) (Real.smoothStep R₀ R₁ (morseNorm (m + 1) y₁))
      ≤ max (Real.smoothStep r (r + ε') (‖posPart hk y₂‖)) (Real.smoothStep R₀ R₁ (morseNorm (m + 1) y₂)) := by
  have hneg2 : ‖negPart hk y₂‖ ^ 2 = ‖negPart hk y₁‖ ^ 2 := by rw [hneg]
  have hpos2 : ‖posPart hk y₂‖ ^ 2 ≥ ‖posPart hk y₁‖ ^ 2 := by
    have h1 := morseNormalForm_split hk c y₁
    have h2 := morseNormalForm_split hk c y₂
    nlinarith only [hlev, h1, h2, hneg2]
  have hpos : ‖posPart hk y₁‖ ≤ ‖posPart hk y₂‖ := by
    exact le_of_sq_le_sq hpos2 (norm_nonneg _)
  have hnorm2 : morseNorm (m + 1) y₂ ^ 2 ≥ morseNorm (m + 1) y₁ ^ 2 := by
    have h1 : morseNorm (m + 1) y₁ ^ 2 = ‖negPart hk y₁‖ ^ 2 + ‖posPart hk y₁‖ ^ 2 :=
      morseNorm_sq_eq_negPart_add_posPart hk y₁
    have h2 : morseNorm (m + 1) y₂ ^ 2 = ‖negPart hk y₂‖ ^ 2 + ‖posPart hk y₂‖ ^ 2 :=
      morseNorm_sq_eq_negPart_add_posPart hk y₂
    nlinarith only [h1, h2, hpos2, hneg2]
  have hnorm : morseNorm (m + 1) y₁ ≤ morseNorm (m + 1) y₂ := by
    exact le_of_sq_le_sq hnorm2 (norm_nonneg _)
  exact max_le_max (Real.smoothStep.monotone (lt_add_of_pos_right r hε') hpos)
    (Real.smoothStep.monotone hR hnorm)

theorem morseFarCutoff_mono_on_orbit {m k : ℕ} (hk : k ≤ m + 1) (c r ε' R₀ R₁ : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hε' : 0 < ε') (hR : R₀ < R₁) (hRle : data.smoothRadius ≤ data.R)
    {y₁ y₂ : MorseModel (m + 1)} (hy₁ : y₁ ∈ data.χ.source) (hy₂ : y₂ ∈ data.χ.source)
    (hneg : ‖negPart hk y₂‖ = ‖negPart hk y₁‖)
    (hlev : f (data.χ y₁) ≤ f (data.χ y₂))
    (hy1 : morseNorm (m + 1) y₁ < data.smoothRadius) (hy2 : morseNorm (m + 1) y₂ < data.smoothRadius) :
    morseFarCutoff hk c r ε' R₀ R₁ data (data.χ y₁) ≤
      morseFarCutoff hk c r ε' R₀ R₁ data (data.χ y₂) := by
  have hchart1 : data.χ y₁ ∈ data.χ.target := data.χ.map_source (by
    exact data.closedBall_subset_source y₁ (le_trans (le_of_lt hy1) hRle))
  have hchart2 : data.χ y₂ ∈ data.χ.target := data.χ.map_source (by
    exact data.closedBall_subset_source y₂ (le_trans (le_of_lt hy2) hRle))
  have hf1 : f (data.χ y₁) = morseNormalForm hk c y₁ := data.normalForm_on y₁ (le_trans (le_of_lt hy1) hRle)
  have hf2 : f (data.χ y₂) = morseNormalForm hk c y₂ := data.normalForm_on y₂ (le_trans (le_of_lt hy2) hRle)
  have hlev' : morseNormalForm hk c y₁ ≤ morseNormalForm hk c y₂ := by
    rw [← hf1, ← hf2]
    exact hlev
  dsimp [morseFarCutoff]
  rw [ite_eq_left hchart1]
  rw [ite_eq_left hchart2]
  have hsymm1 : data.χ.symm (data.χ y₁) = y₁ := data.χ.left_inv hy₁
  have hsymm2 : data.χ.symm (data.χ y₂) = y₂ := data.χ.left_inv hy₂
  have hmono := morseFarCutoffModel_mono hk c r ε' R₀ R₁ hε' hR hneg hlev'
  simpa [hsymm1, hsymm2] using hmono

theorem morseFarExpandTime_cut_bounds {c ε δ : ℝ} (hδ : 0 < δ) (hε : 0 < ε)
    {ρ t : ℝ} (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) (ht : t ≤ c - ε) :
    ρ * morseFarExpandTime c ε δ t ∈ Set.Icc (-(2 * ε)) 0 := by
  have he0 : morseFarExpandTime c ε δ t ≤ 0 := morseFarExpandTime_le_zero hδ hε
  have hge : -(2 * ε) ≤ morseFarExpandTime c ε δ t := morseFarExpandTime_ge hδ hε ht
  have hne : -morseFarExpandTime c ε δ t ≤ 2 * ε := by nlinarith only [hge]
  have hρne : ρ * (-morseFarExpandTime c ε δ t) ≤ 2 * ε := by
    exact le_trans (mul_le_mul_of_nonneg_left hne hρ.1)
      (by
        have hρ2 : (2 * ε) * ρ ≤ 2 * ε := mul_le_of_le_one_right (by nlinarith only [hε]) hρ.2
        nlinarith only [hρ2])
  constructor
  · nlinarith only [hρne]
  · exact mul_nonpos_of_nonneg_of_nonpos hρ.1 he0

theorem morseFarCutoff_mono_on_orbit_expand {m k : ℕ} (hk : k ≤ m + 1) (c ε r ε' R₀ R₁ : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} [I.Boundaryless]
    [IsManifold I (↑(⊤ : ℕ∞) : WithTop ℕ∞) M] {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hε : 0 < ε) (hε' : 0 < ε') (hR : R₀ < R₁) (hRle : data.smoothRadius ≤ data.R)
    (hRbig : data.smoothRadius ^ 2 + 4 * ε ≤ data.R ^ 2)
    (v : (x : M) → TangentSpace I x)
    (hv : ContMDiff I (I.prod 𝓘(ℝ, MorseModel (m + 1))) ∞
      (fun x : M => (⟨x, v x⟩ : TangentBundle I M)))
    (hsupp : IsCompact (tsupport v))
    (hflowChart : ∀ y : MorseModel (m + 1), y ∈ data.χ.source →
      ∀ t : ℝ, curveAt v (exists_globalIntegralCurve_of_compactSupport v hv hsupp) (data.χ y) t =
        data.χ (modelFlow hk t y))
    (hstay : ∀ z : M, f z ≤ c - ε →
      ∀ t ∈ Set.Icc (-(2 * ε)) 0,
        curveAt v (exists_globalIntegralCurve_of_compactSupport v hv hsupp) z t ∈
          data.χ '' {y : MorseModel (m + 1) | morseNorm (m + 1) y < data.smoothRadius})
    {τ₁ τ₂ : ℝ} {z₁ z₂ : M} (hz₁ : f z₁ ≤ c - ε) (hz₂ : f z₂ ≤ c - ε)
    (hle : f z₁ ≤ f z₂)
    (horbit : z₂ = curveAt v (exists_globalIntegralCurve_of_compactSupport v hv hsupp) z₁ (τ₁ - τ₂))
    (hτ1 : τ₁ ∈ Set.Icc (-(2 * ε)) 0) (hτ2 : τ₂ ∈ Set.Icc (-(2 * ε)) 0) :
    morseFarCutoff hk c r ε' R₀ R₁ data z₁ ≤ morseFarCutoff hk c r ε' R₀ R₁ data z₂ := by
  let hcomplete : ∀ x : M, ∃ γ : ℝ → M, γ 0 = x ∧ IsMIntegralCurve γ v :=
    exists_globalIntegralCurve_of_compactSupport v hv hsupp
  have hs1 : z₁ ∈ data.χ '' {y : MorseModel (m + 1) | morseNorm (m + 1) y < data.smoothRadius} := by
    have hh := hstay z₁ hz₁ 0 (by constructor <;> nlinarith)
    simpa [curveAt_zero] using hh
  have hs2 : z₂ ∈ data.χ '' {y : MorseModel (m + 1) | morseNorm (m + 1) y < data.smoothRadius} := by
    have hh := hstay z₂ hz₂ 0 (by constructor <;> nlinarith)
    simpa [curveAt_zero] using hh
  rcases hs1 with ⟨y₁, hy₁, hz₁eq⟩
  rcases hs2 with ⟨y₂, hy₂, hz₂eq⟩
  have hsrc1 : y₁ ∈ data.χ.source := data.closedBall_subset_source y₁ (le_trans (le_of_lt hy₁) hRle)
  have hsrc2 : y₂ ∈ data.χ.source := data.closedBall_subset_source y₂ (le_trans (le_of_lt hy₂) hRle)
  have hnormFlow : morseNorm (m + 1) (modelFlow hk (τ₁ - τ₂) y₁) ≤ data.R := by
    have habs : |τ₁ - τ₂| ≤ 2 * ε := by
      rw [abs_le]
      constructor <;> nlinarith only [hτ1.1, hτ1.2, hτ2.1, hτ2.2]
    have hsq := modelFlow_norm_sq_le_add hk ε (by nlinarith) habs y₁
    have hR' : morseNorm (m + 1) y₁ ^ 2 ≤ data.smoothRadius ^ 2 := by
      have hnorm : morseNorm (m + 1) y₁ ≤ data.smoothRadius := le_of_lt hy₁
      exact sq_le_sq.mpr (by
        rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (le_of_lt data.smoothRadius_pos)]
        exact hnorm)
    have hmain : morseNorm (m + 1) (modelFlow hk (τ₁ - τ₂) y₁) ^ 2 ≤ data.R ^ 2 := by
      nlinarith only [hsq, hR', hRbig]
    exact le_of_sq_le_sq hmain (le_of_lt data.radius_pos)
  have hsrcFlow : modelFlow hk (τ₁ - τ₂) y₁ ∈ data.χ.source :=
    data.closedBall_subset_source (modelFlow hk (τ₁ - τ₂) y₁) hnormFlow
  have hflow1 : curveAt v hcomplete (data.χ y₁) (τ₁ - τ₂) = data.χ (modelFlow hk (τ₁ - τ₂) y₁) :=
    hflowChart y₁ hsrc1 (τ₁ - τ₂)
  have hz₂' : data.χ y₂ = data.χ (modelFlow hk (τ₁ - τ₂) y₁) := by
    rw [hz₂eq]
    rw [hz₁eq] at hflow1
    exact horbit.trans hflow1
  have hy₂' : y₂ = modelFlow hk (τ₁ - τ₂) y₁ := data.χ.injOn hsrc2 hsrcFlow hz₂'
  have hneg : ‖negPart hk y₂‖ = ‖negPart hk y₁‖ := by
    rw [hy₂']
    rw [modelFlow_negPart]
  have hlev : f (data.χ y₁) ≤ f (data.χ y₂) := by
    simpa [hz₁eq, hz₂eq] using hle
  have hmono : morseFarCutoff hk c r ε' R₀ R₁ data (data.χ y₁) ≤
      morseFarCutoff hk c r ε' R₀ R₁ data (data.χ y₂) :=
    morseFarCutoff_mono_on_orbit hk c r ε' R₀ R₁ data hε' hR hRle (y₁ := y₁) (y₂ := y₂)
      hsrc1 hsrc2 hneg hlev hy₁ hy₂
  simpa [hz₁eq, hz₂eq] using hmono

theorem morseFarExpandMap_injective {m k : ℕ} (hk : k ≤ m + 1) (c ε r δ ε' R₀ R₁ : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} [I.Boundaryless]
    [IsManifold I (↑(⊤ : ℕ∞) : WithTop ℕ∞) M] {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hf : ContMDiff I 𝓘(ℝ, ℝ) (↑(⊤ : ℕ∞) : WithTop ℕ∞) f)
    (hε : 0 < ε) (hδ : 0 < δ) (hr2 : r ^ 2 = 2 * ε)
    (hε' : 0 < ε') (hR : R₀ < R₁) (hRle : data.smoothRadius ≤ data.R)
    (hRbig : data.smoothRadius ^ 2 + 4 * ε ≤ data.R ^ 2)
    (v : (x : M) → TangentSpace I x)
    (hv : ContMDiff I (I.prod 𝓘(ℝ, MorseModel (m + 1))) ∞
      (fun x : M => (⟨x, v x⟩ : TangentBundle I M)))
    (hsupp : IsCompact (tsupport v))
    (hdfOn : ∀ x ∈ f ⁻¹' Set.Icc (c - ε - δ) (c + r ^ 2 / 2),
      (NormedSpace.fromTangentSpace (f x)) ((mfderiv I 𝓘(ℝ, ℝ) f x) (v x)) = -1)
    (hrate : ∀ x,
      -1 ≤ (NormedSpace.fromTangentSpace (f x)) ((mfderiv I 𝓘(ℝ, ℝ) f x) (v x)) ∧
      (NormedSpace.fromTangentSpace (f x)) ((mfderiv I 𝓘(ℝ, ℝ) f x) (v x)) ≤ 0)
    (hflowChart : ∀ y : MorseModel (m + 1), y ∈ data.χ.source →
      ∀ t : ℝ, curveAt v (exists_globalIntegralCurve_of_compactSupport v hv hsupp) (data.χ y) t =
        data.χ (modelFlow hk t y))
    (hstay : ∀ z : M, f z ≤ c - ε →
      ∀ t ∈ Set.Icc (-(2 * ε)) 0,
        curveAt v (exists_globalIntegralCurve_of_compactSupport v hv hsupp) z t ∈
          data.χ '' {y : MorseModel (m + 1) | morseNorm (m + 1) y < data.smoothRadius}) :
    Function.Injective (morseFarExpandMap hk c ε r δ ε' R₀ R₁ data v hv hsupp) := by
  intro z₁ z₂ h
  let hcomplete : ∀ x : M, ∃ γ : ℝ → M, γ 0 = x ∧ IsMIntegralCurve γ v :=
    exists_globalIntegralCurve_of_compactSupport v hv hsupp
  let τ₁ : ℝ := morseFarCutoff hk c r ε' R₀ R₁ data z₁.1 * morseFarExpandTime c ε δ (f z₁.1)
  let τ₂ : ℝ := morseFarCutoff hk c r ε' R₀ R₁ data z₂.1 * morseFarExpandTime c ε δ (f z₂.1)
  have hz₁ : f z₁.1 ≤ c - ε := z₁.2
  have hz₂ : f z₂.1 ≤ c - ε := z₂.2
  have hv1 : ContMDiff I (I.prod 𝓘(ℝ, MorseModel (m + 1))) (1 : WithTop ℕ∞)
      (fun x : M => (⟨x, v x⟩ : TangentBundle I M)) :=
    hv.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ ∞)
  have horbit : z₂.1 = curveAt v hcomplete z₁.1 (τ₁ - τ₂) := by
    have hh := curveAt_add v hv1 hcomplete z₁.1 τ₁ (-τ₂)
    have hz : τ₁ + (-τ₂) = τ₁ - τ₂ := by ring
    rw [hz] at hh
    have hγ : curveAt v hcomplete (curveAt v hcomplete z₁.1 τ₁) (-τ₂) =
        curveAt v hcomplete (curveAt v hcomplete z₂.1 τ₂) (-τ₂) := by
      exact congrArg (fun x : M => curveAt v hcomplete x (-τ₂)) h
    have hrev : curveAt v hcomplete (curveAt v hcomplete z₂.1 τ₂) (-τ₂) = z₂.1 := by
      have hh2 := curveAt_add v hv1 hcomplete z₂.1 τ₂ (-τ₂)
      have hz2 : τ₂ + (-τ₂) = 0 := by ring
      rw [hz2] at hh2
      simpa [curveAt_zero v hcomplete z₂.1] using hh2.symm
    have hmain : curveAt v hcomplete z₁.1 (τ₁ - τ₂) = z₂.1 := by
      calc
        curveAt v hcomplete z₁.1 (τ₁ - τ₂) = curveAt v hcomplete (curveAt v hcomplete z₁.1 τ₁) (-τ₂) := hh
        _ = curveAt v hcomplete (curveAt v hcomplete z₂.1 τ₂) (-τ₂) := hγ
        _ = z₂.1 := hrev
    exact hmain.symm
  have hval1 := morseFarExpandMap_value hk c ε r δ ε' R₀ R₁ data hf hε hδ hr2 v hv hsupp hdfOn hrate z₁
  have hval2 := morseFarExpandMap_value hk c ε r δ ε' R₀ R₁ data hf hε hδ hr2 v hv hsupp hdfOn hrate z₂
  have hlevel : f z₁.1 - τ₁ = f z₂.1 - τ₂ := by
    have hf1 : f (morseFarExpandMap hk c ε r δ ε' R₀ R₁ data v hv hsupp z₁) = f z₁.1 - τ₁ := by
      simpa [τ₁] using hval1
    have hf2 : f (morseFarExpandMap hk c ε r δ ε' R₀ R₁ data v hv hsupp z₂) = f z₂.1 - τ₂ := by
      simpa [τ₂] using hval2
    rw [← hf1, ← hf2]
    exact congrArg f h
  have hcut1 : morseFarCutoff hk c r ε' R₀ R₁ data z₁.1 ∈ Set.Icc (0 : ℝ) 1 :=
    morseFarCutoff_mem hk c r ε' R₀ R₁ data z₁.1
  have hcut2 : morseFarCutoff hk c r ε' R₀ R₁ data z₂.1 ∈ Set.Icc (0 : ℝ) 1 :=
    morseFarCutoff_mem hk c r ε' R₀ R₁ data z₂.1
  have hτ1 : τ₁ ∈ Set.Icc (-(2 * ε)) 0 := by
    dsimp [τ₁]
    exact morseFarExpandTime_cut_bounds hδ hε hcut1 hz₁
  have hτ2 : τ₂ ∈ Set.Icc (-(2 * ε)) 0 := by
    dsimp [τ₂]
    exact morseFarExpandTime_cut_bounds hδ hε hcut2 hz₂
  have hτeq : τ₁ = τ₂ := by
    have hsum : f z₁.1 - τ₁ = f z₂.1 - τ₂ := hlevel
    have hb : f z₁.1 = f z₂.1 := by
      by_cases hle : f z₁.1 ≤ f z₂.1
      · have hρ12 : morseFarCutoff hk c r ε' R₀ R₁ data z₁.1 ≤ morseFarCutoff hk c r ε' R₀ R₁ data z₂.1 :=
          morseFarCutoff_mono_on_orbit_expand hk c ε r ε' R₀ R₁ data hε hε' hR hRle hRbig v hv hsupp
            hflowChart hstay (τ₁ := τ₁) (τ₂ := τ₂) (z₁ := z₁.1) (z₂ := z₂.1) hz₁ hz₂ hle horbit hτ1 hτ2
        have hmono := morseFarExpandLevel_mono (c := c) (ε := ε) (δ := δ) hδ hε
          (t₁ := f z₁.1) (t₂ := f z₂.1) (ρ₁ := morseFarCutoff hk c r ε' R₀ R₁ data z₁.1)
          (ρ₂ := morseFarCutoff hk c r ε' R₀ R₁ data z₂.1) hle hcut1.1 hρ12 (morseFarExpandTime_le_zero hδ hε)
        have hmain : (f z₂.1 - τ₂) - (f z₁.1 - τ₁) ≥ f z₂.1 - f z₁.1 := by
          dsimp [τ₁, τ₂]
          exact hmono
        nlinarith only [hmain, hsum, hle]
      · have hle' : f z₂.1 ≤ f z₁.1 := le_of_lt (lt_of_not_ge hle)
        have horbit' : z₁.1 = curveAt v hcomplete z₂.1 (τ₂ - τ₁) := by
          have hrev := curveAt_add v hv1 hcomplete z₂.1 τ₂ (τ₁ - τ₂)
          have hz : τ₂ + (τ₁ - τ₂) = τ₁ := by ring
          rw [hz] at hrev
          have hz₂back : curveAt v hcomplete z₂.1 τ₂ = curveAt v hcomplete z₁.1 τ₁ := h.symm
          have hmain2 : z₁.1 = curveAt v hcomplete z₂.1 (τ₂ - τ₁) := by
            calc
              z₁.1 = curveAt v hcomplete (curveAt v hcomplete z₁.1 τ₁) (-τ₁) := by
                have hh := curveAt_add v hv1 hcomplete z₁.1 τ₁ (-τ₁)
                have hz0 : τ₁ + (-τ₁) = 0 := by ring
                rw [hz0] at hh
                exact ((hh.symm).trans (curveAt_zero v hcomplete z₁.1)).symm
              _ = curveAt v hcomplete (curveAt v hcomplete z₂.1 τ₂) (-τ₁) := by rw [hz₂back]
              _ = curveAt v hcomplete z₂.1 (τ₂ - τ₁) := by
                have hh := curveAt_add v hv1 hcomplete z₂.1 τ₂ (-τ₁)
                have hz1 : τ₂ + (-τ₁) = τ₂ - τ₁ := by ring
                rw [hz1] at hh
                exact hh.symm
          exact hmain2
        have hρ21 : morseFarCutoff hk c r ε' R₀ R₁ data z₂.1 ≤ morseFarCutoff hk c r ε' R₀ R₁ data z₁.1 :=
          morseFarCutoff_mono_on_orbit_expand hk c ε r ε' R₀ R₁ data hε hε' hR hRle hRbig v hv hsupp
            hflowChart hstay (τ₁ := τ₂) (τ₂ := τ₁) (z₁ := z₂.1) (z₂ := z₁.1) hz₂ hz₁ hle' horbit' hτ2 hτ1
        have hmono := morseFarExpandLevel_mono (c := c) (ε := ε) (δ := δ) hδ hε
          (t₁ := f z₂.1) (t₂ := f z₁.1) (ρ₁ := morseFarCutoff hk c r ε' R₀ R₁ data z₂.1)
          (ρ₂ := morseFarCutoff hk c r ε' R₀ R₁ data z₁.1) hle' hcut2.1 hρ21 (morseFarExpandTime_le_zero hδ hε)
        have hmain : (f z₁.1 - τ₁) - (f z₂.1 - τ₂) ≥ f z₁.1 - f z₂.1 := by
          dsimp [τ₁, τ₂]
          exact hmono
        nlinarith only [hmain, hsum, hle']
    nlinarith only [hsum, hb]
  apply Subtype.ext
  rw [horbit]
  rw [hτeq]
  simp [curveAt_zero]

theorem morseCollarLevelMap_injective_of_level {m k : ℕ} (hk : k ≤ m + 1) (c ε r η : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    {f₀ : M → ℝ} (data : MorseChart (m + 1) k hk c I f₀)
    (hε : 0 < ε) (hη : 0 < η)
    (x : LevelSetSpace f (c - ε)) (σ₁ σ₂ : ℝ)
    (h : morseCollarLevelMap hk c ε r η data x σ₁ = morseCollarLevelMap hk c ε r η data x σ₂) :
    σ₁ = σ₂ := by
  have hT : 0 ≤ morseCollarTopLevel hk c ε r data x :=
    morseCollarTopLevel_nonneg hk c ε r data x
  have hden : r ^ 2 / 2 + ε + η ≠ 0 := by positivity
  have hTη : morseCollarTopLevel hk c ε r data x + η ≠ 0 := by
    have : 0 < morseCollarTopLevel hk c ε r data x + η := by nlinarith only [hT, hη]
    exact ne_of_gt this
  dsimp [morseCollarLevelMap] at h
  have hstep : (morseCollarTopLevel hk c ε r data x + η) * (σ₁ + η) / (r ^ 2 / 2 + ε + η) =
      (morseCollarTopLevel hk c ε r data x + η) * (σ₂ + η) / (r ^ 2 / 2 + ε + η) := by
    linarith
  have hcancel : σ₁ + η = σ₂ + η := by
    have hstep' := (div_eq_iff hden).mp hstep
    field_simp [hden] at hstep'
    exact hstep'
  linarith

theorem morseCollarLevelMap_surjective {m k : ℕ} (hk : k ≤ m + 1) (c ε r η : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    {f₀ : M → ℝ} (data : MorseChart (m + 1) k hk c I f₀)
    (hε : 0 < ε) (hη : 0 < η)
    (x : LevelSetSpace f (c - ε)) (t : ℝ)
    (ht : t ∈ Set.Icc (-η) (morseCollarTopLevel hk c ε r data x)) :
    ∃ σ ∈ Set.Icc (-η) (r ^ 2 / 2 + ε), morseCollarLevelMap hk c ε r η data x σ = t := by
  have hT : 0 ≤ morseCollarTopLevel hk c ε r data x :=
    morseCollarTopLevel_nonneg hk c ε r data x
  have hTη : 0 < morseCollarTopLevel hk c ε r data x + η := by nlinarith only [hT, hη]
  have hden : r ^ 2 / 2 + ε + η ≠ 0 := by positivity
  let σ : ℝ := -η + (t + η) * (r ^ 2 / 2 + ε + η) / (morseCollarTopLevel hk c ε r data x + η)
  refine ⟨σ, ?_, ?_⟩
  · constructor
    · dsimp [σ]
      have h1 : 0 ≤ (t + η) * (r ^ 2 / 2 + ε + η) / (morseCollarTopLevel hk c ε r data x + η) := by
        have h1' : 0 ≤ t + η := by nlinarith only [ht.1, hη]
        have h2' : 0 < r ^ 2 / 2 + ε + η := by positivity
        exact div_nonneg (mul_nonneg h1' (le_of_lt h2')) (le_of_lt hTη)
      nlinarith
    · dsimp [σ]
      have h1 : t ≤ morseCollarTopLevel hk c ε r data x := ht.2
      have hTle : morseCollarTopLevel hk c ε r data x ≤ r ^ 2 / 2 :=
        morseCollarTopLevel_le hk c ε r data x
      have hnum : (t + η) * (r ^ 2 / 2 + ε + η) ≤
          (morseCollarTopLevel hk c ε r data x + η) * (r ^ 2 / 2 + ε + η) := by
        have h1' : t + η ≤ morseCollarTopLevel hk c ε r data x + η := by nlinarith only [h1, hη]
        have h2' : 0 ≤ r ^ 2 / 2 + ε + η := by positivity
        exact mul_le_mul_of_nonneg_right h1' h2'
      have hdiv : (t + η) * (r ^ 2 / 2 + ε + η) / (morseCollarTopLevel hk c ε r data x + η) ≤
          r ^ 2 / 2 + ε + η := by
        exact (div_le_iff₀ hTη).mpr (by
          nlinarith only [hnum])
      have hmain : -η + (t + η) * (r ^ 2 / 2 + ε + η) / (morseCollarTopLevel hk c ε r data x + η) ≤
          r ^ 2 / 2 + ε := by
        nlinarith only [hdiv]
      exact hmain
  · dsimp [morseCollarLevelMap, σ]
    have hmain : -η + (morseCollarTopLevel hk c ε r data x + η) *
        ((-η + (t + η) * (r ^ 2 / 2 + ε + η) / (morseCollarTopLevel hk c ε r data x + η)) + η) /
          (r ^ 2 / 2 + ε + η) = t := by
      field_simp [show r ^ 2 / 2 + ε + η ≠ 0 by positivity, ne_of_gt hTη]
      ring
    exact hmain

theorem morseHandlePoint_f_mem {m k : ℕ} (hk : k ≤ m + 1) (c ε r : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hε : 0 < ε) (hr : 0 < r) (hεr : Real.sqrt (2 * ε + 2 * r ^ 2) < data.R)
    (w : MorseModel (m + 1)) (hw : w ∈ modelHandle hk ε r) :
    f (data.χ w) ∈ Set.Icc (c - ε) (c + r ^ 2 / 2) := by
  have hrange : w ∈ Set.range (modelHandleMap hk ε r) := by
    rw [← modelHandleMap_range hk ε r hε hr] at hw
    exact hw
  rcases hrange with ⟨d, hd⟩
  have hsrc : w ∈ data.χ.source := data.closedBall_subset_source w (by
    rw [← hd]
    exact le_trans (modelHandleMap_norm_le hk ε r (le_of_lt hε) d) (le_of_lt hεr))
  rw [data.normalForm_on w (by
    rw [← hd]
    exact le_trans (modelHandleMap_norm_le hk ε r (le_of_lt hε) d) (le_of_lt hεr))]
  rw [← hd]
  constructor
  · have hmem : c - ε ≤ morseNormalForm hk c w := by
      rw [modelHandle_eq_inter hk c ε r (le_of_lt hr)] at hw
      exact hw.2
    rw [← hd] at hmem
    exact hmem
  · exact modelHandleMap_f_le hk c ε r (le_of_lt hε) d

noncomputable def morseCollarLowerLevelProjection {m : ℕ} (c ε r η : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} [I.Boundaryless]
    [IsManifold I (↑(⊤ : ℕ∞) : WithTop ℕ∞) M] {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) (↑(⊤ : ℕ∞) : WithTop ℕ∞) f)
    (hε : 0 < ε) (hη : 0 < η)
    (v : (x : M) → TangentSpace I x)
    (hv : ContMDiff I (I.prod 𝓘(ℝ, MorseModel (m + 1))) ∞
      (fun x : M => (⟨x, v x⟩ : TangentBundle I M)))
    (hsupp : IsCompact (tsupport v))
    (hdfOn : ∀ x ∈ f ⁻¹' Set.Icc (c - ε - η) (c + r ^ 2 / 2),
      (NormedSpace.fromTangentSpace (f x)) ((mfderiv I 𝓘(ℝ, ℝ) f x) (v x)) = -1)
    (hrate : ∀ x,
      -1 ≤ (NormedSpace.fromTangentSpace (f x)) ((mfderiv I 𝓘(ℝ, ℝ) f x) (v x)) ∧
      (NormedSpace.fromTangentSpace (f x)) ((mfderiv I 𝓘(ℝ, ℝ) f x) (v x)) ≤ 0)
    (z : M) (hz : f z ∈ Set.Icc (c - ε - η) (c + r ^ 2 / 2)) : LevelSetSpace f (c - ε) :=
  ⟨curveAt v (exists_globalIntegralCurve_of_compactSupport v hv hsupp) z (f z - c + ε), by
    exact (morseCollarFlow_levelValue (I := I) f c ε r η hε (le_of_lt hη) hf v hv hsupp hdfOn
      hrate hz)⟩

theorem morseCollarTopLevel_ge_flowTime_of_handlePoint {m k : ℕ} (hk : k ≤ m + 1) (c ε r η : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} [I.Boundaryless]
    [IsManifold I (↑(⊤ : ℕ∞) : WithTop ℕ∞) M] {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hf : ContMDiff I 𝓘(ℝ, ℝ) (↑(⊤ : ℕ∞) : WithTop ℕ∞) f)
    (hε : 0 < ε) (hη : 0 < η) (hr : 0 < r) (hr2 : r ^ 2 = 2 * ε)
    (hεr' : Real.sqrt (2 * ε + 2 * r ^ 2) < data.R)
    (v : (x : M) → TangentSpace I x)
    (hv : ContMDiff I (I.prod 𝓘(ℝ, MorseModel (m + 1))) ∞
      (fun x : M => (⟨x, v x⟩ : TangentBundle I M)))
    (hsupp : IsCompact (tsupport v))
    (hdfOn : ∀ x ∈ f ⁻¹' Set.Icc (c - ε - η) (c + r ^ 2 / 2),
      (NormedSpace.fromTangentSpace (f x)) ((mfderiv I 𝓘(ℝ, ℝ) f x) (v x)) = -1)
    (hrate : ∀ x,
      -1 ≤ (NormedSpace.fromTangentSpace (f x)) ((mfderiv I 𝓘(ℝ, ℝ) f x) (v x)) ∧
      (NormedSpace.fromTangentSpace (f x)) ((mfderiv I 𝓘(ℝ, ℝ) f x) (v x)) ≤ 0)
    (hflowChart : ∀ y : MorseModel (m + 1), y ∈ data.χ.source →
      ∀ t : ℝ, curveAt v (exists_globalIntegralCurve_of_compactSupport v hv hsupp) (data.χ y) t =
        data.χ (modelFlow hk t y))
    (w : MorseModel (m + 1)) (hw : w ∈ modelHandle hk ε r)
    (hwneg : 2 * ε ≤ ‖negPart hk w‖ ^ 2) :
    morseCollarTopLevel hk c ε r data
      (morseCollarLowerLevelProjection c ε r η hf hε hη v hv hsupp hdfOn hrate (data.χ w)
        (by
          have hmem := morseHandlePoint_f_mem hk c ε r data hε hr hεr' w hw
          constructor
          · nlinarith only [hmem.1, hη]
          · exact hmem.2)) ≥
      f (data.χ w) - c + ε := by
  let hcomplete : ∀ x : M, ∃ γ : ℝ → M, γ 0 = x ∧ IsMIntegralCurve γ v :=
    exists_globalIntegralCurve_of_compactSupport v hv hsupp
  let σ' : ℝ := f (data.χ w) - c + ε
  have hmem : f (data.χ w) ∈ Set.Icc (c - ε) (c + r ^ 2 / 2) :=
    morseHandlePoint_f_mem hk c ε r data hε hr hεr' w hw
  have hσ0 : 0 ≤ σ' := by
    dsimp [σ']
    nlinarith only [hmem.1]
  have hrange : w ∈ Set.range (modelHandleMap hk ε r) := by
    rw [← modelHandleMap_range hk ε r hε hr] at hw
    exact hw
  rcases hrange with ⟨d, hd⟩
  have hwle : morseNorm (m + 1) w ≤ Real.sqrt (2 * ε + 2 * r ^ 2) := by
    rw [← hd]
    exact modelHandleMap_norm_le hk ε r (le_of_lt hε) d
  have hsrcw : w ∈ data.χ.source := data.closedBall_subset_source w (le_trans hwle (le_of_lt hεr'))
  have hfw : f (data.χ w) = morseNormalForm hk c w := data.normalForm_on w (le_trans hwle (le_of_lt hεr'))
  have hσ'eq : σ' = ε + (‖posPart hk w‖ ^ 2 - ‖negPart hk w‖ ^ 2) / 2 := by
    dsimp [σ']
    rw [hfw]
    rw [morseNormalForm_split hk c w]
    ring
  have hσposle : σ' ≤ ‖posPart hk w‖ ^ 2 / 2 := by
    rw [hσ'eq]
    nlinarith only [hwneg]
  let x : LevelSetSpace f (c - ε) :=
    morseCollarLowerLevelProjection c ε r η hf hε hη v hv hsupp hdfOn hrate (data.χ w)
      (by
        have hmem := morseHandlePoint_f_mem hk c ε r data hε hr hεr' w hw
        constructor
        · nlinarith only [hmem.1, hη]
        · exact hmem.2)
  have hxeq : x.1 = data.χ (modelFlow hk σ' w) := by
    dsimp [x, morseCollarLowerLevelProjection, σ']
    exact hflowChart w hsrcw (f (data.χ w) - c + ε)
  have hflowle : morseNorm (m + 1) (modelFlow hk σ' w) ≤ morseNorm (m + 1) w :=
    modelFlow_norm_le hk σ' w hσ0 hσposle
  have hsrcflow : modelFlow hk σ' w ∈ data.χ.source := data.closedBall_subset_source (modelFlow hk σ' w)
    (le_trans hflowle (le_trans hwle (le_of_lt hεr')))
  have hchart : x ∈ morseCollarChartSet hk c ε data := by
    dsimp [morseCollarChartSet]
    refine ⟨modelFlow hk σ' w, ?_, hxeq.symm⟩
    exact lt_of_le_of_lt hflowle (lt_of_le_of_lt hwle hεr')
  have htop := morseCollarTopLevel_eq_on_chart hk c ε r data x hchart
  have hz' : data.χ.symm x.1 = modelFlow hk σ' w := by
    rw [hxeq]
    exact data.χ.left_inv hsrcflow
  have hpossq : ‖posPart hk (modelFlow hk σ' w)‖ ^ 2 = ‖posPart hk w‖ ^ 2 - 2 * σ' :=
    modelFlow_posPart_norm_sq hk σ' w hσ0 hσposle
  have hpossq' : ‖posPart hk (modelFlow hk σ' w)‖ ^ 2 = ‖negPart hk w‖ ^ 2 - 2 * ε := by
    rw [hpossq]
    rw [hσ'eq]
    ring
  have htopval : morseCollarTopLevel hk c ε r data x = 2 * ε - ‖negPart hk w‖ ^ 2 / 2 := by
    rw [htop]
    rw [hz']
    rw [hpossq']
    rw [hr2]
    have harg : 0 ≤ (2 * ε - (‖negPart hk w‖ ^ 2 - 2 * ε)) / 2 := by
      have hnegle : ‖negPart hk w‖ ^ 2 ≤ r ^ 2 + 2 * ε := by
        have hposle : ‖posPart hk w‖ ^ 2 ≤ r ^ 2 := hw.1
        nlinarith only [hw.2, hposle]
      nlinarith only [hnegle, hr2]
    rw [max_eq_right harg]
    ring
  rw [htopval]
  change 2 * ε - ‖negPart hk w‖ ^ 2 / 2 ≥ σ'
  rw [hσ'eq]
  have hposle : ‖posPart hk w‖ ^ 2 ≤ r ^ 2 := hw.1
  rw [hr2] at hposle
  nlinarith only [hposle]

end ManifoldCellAttachment

end
end DifferentialGeometry.Topology.Morse
