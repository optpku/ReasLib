/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Topology.Morse.Attachment.ManifoldHandle.Embedding
import ReasLib.Geometry.DifferentialGeometry.Topology.Morse.Attachment.ModelHandle
import ReasLib.Geometry.DifferentialGeometry.Topology.Handle.Retraction

/-! # Gluing the handle and parametrizing the belt

The model gluing carries a smooth structure from the rounded sublevel. In a Morse chart,
explicit inverses identify the belt neighborhood and the whole adjunction space with their
images. The model handle also retracts onto its core. -/

namespace DifferentialGeometry.Topology.Morse

open DifferentialGeometry.Topology.Handle
open DifferentialGeometry.Topology.Homotopy
open scoped _root_.Topology _root_.Manifold ContDiff

noncomputable section

namespace ManifoldCellAttachment

open CellAttachment

theorem contMDiff_modelAttachedStretch_sublevel {m k : ℕ} (hk : k ≤ m + 1) (c ε r δ : ℝ)
    (hδ0 : 0 < δ) (hδr : δ < r ^ 2) (hr : r ≠ 0)
    (hcs₁ : ChartedSpace (MorseHalfSpace m)
        (SublevelSpace (CellAttachment.morseNormalForm hk c) (c + r ^ 2 / 2)) :=
      sublevelChartedSpace (m := m) (CellAttachment.morseNormalForm hk c)
        (c + r ^ 2 / 2) (CellAttachment.contDiff_morseNormalForm hk c)
        (fun y hy => CellAttachment.fderiv_morseNormalForm_ne_zero hk c (r ^ 2 / 2) (by positivity) y hy))
    (hcs₂ : ChartedSpace (MorseHalfSpace m)
        (SublevelSpace (CellAttachment.modelAttachedFunction hk c ε r δ) c) :=
      sublevelChartedSpace (m := m) (CellAttachment.modelAttachedFunction hk c ε r δ) c
        (CellAttachment.contDiff_modelAttachedFunction hk c ε r δ)
        (CellAttachment.fderiv_modelAttachedFunction_ne_zero hk c ε r δ hδ0 hδr))
    (hchart₁ : ∀ y : SublevelSpace (CellAttachment.morseNormalForm hk c) (c + r ^ 2 / 2),
      hcs₁.chartAt y =
        (if h : CellAttachment.morseNormalForm hk c y.1 = c + r ^ 2 / 2 then
          sublevelBoundaryChart (CellAttachment.morseNormalForm hk c) (c + r ^ 2 / 2) y h
            (CellAttachment.contDiff_morseNormalForm hk c)
            (CellAttachment.fderiv_morseNormalForm_ne_zero hk c (r ^ 2 / 2) (by positivity) y.1 h)
        else sublevelInteriorChart (CellAttachment.morseNormalForm hk c) (c + r ^ 2 / 2) y
          (lt_of_le_of_ne (show CellAttachment.morseNormalForm hk c y.1 ≤ c + r ^ 2 / 2 from y.2) h)
          (CellAttachment.contDiff_morseNormalForm hk c)) := by
      intro y
      rfl)
    (hchart₂ : ∀ y : SublevelSpace (CellAttachment.modelAttachedFunction hk c ε r δ) c,
      hcs₂.chartAt y =
        (if h : CellAttachment.modelAttachedFunction hk c ε r δ y.1 = c then
          sublevelBoundaryChart (CellAttachment.modelAttachedFunction hk c ε r δ) c y h
            (CellAttachment.contDiff_modelAttachedFunction hk c ε r δ)
            (CellAttachment.fderiv_modelAttachedFunction_ne_zero hk c ε r δ hδ0 hδr y.1 h)
        else sublevelInteriorChart (CellAttachment.modelAttachedFunction hk c ε r δ) c y
          (lt_of_le_of_ne (show CellAttachment.modelAttachedFunction hk c ε r δ y.1 ≤ c from y.2) h)
          (CellAttachment.contDiff_modelAttachedFunction hk c ε r δ)) := by
      intro y
      rfl) :
    ContMDiff (morseModelWithCornersHalfSpace m) (morseModelWithCornersHalfSpace m) (⊤ : ℕ∞)
      (fun y : SublevelSpace (CellAttachment.morseNormalForm hk c) (c + r ^ 2 / 2) =>
        (⟨CellAttachment.modelAttachedStretch hk ε r δ y.1,
          (by
            have hm : CellAttachment.modelAttachedStretch hk ε r δ y.1 ∈
                CellAttachment.modelAttachedRegion hk ε r δ :=
              (CellAttachment.modelAttachedStretch_equiv hk c ε r δ hδ0 hδr hr).1 y.1 y.2
            exact (by
              rw [← CellAttachment.modelAttachedRegion_eq_sublevel hk c ε r δ]
              exact hm))⟩ :
          SublevelSpace (CellAttachment.modelAttachedFunction hk c ε r δ) c)) := by
  exact contMDiff_sublevelMap (m := m) (CellAttachment.morseNormalForm hk c)
    (CellAttachment.modelAttachedFunction hk c ε r δ)
    (c + r ^ 2 / 2) c (CellAttachment.contDiff_morseNormalForm hk c)
    (CellAttachment.contDiff_modelAttachedFunction hk c ε r δ)
    (fun y hy => CellAttachment.fderiv_morseNormalForm_ne_zero hk c (r ^ 2 / 2) (by positivity) y hy)
    (CellAttachment.fderiv_modelAttachedFunction_ne_zero hk c ε r δ hδ0 hδr)
    (CellAttachment.modelAttachedStretch hk ε r δ)
    (CellAttachment.contDiff_modelAttachedStretch hk ε r δ hδ0 hδr hr)
    (fun y hy => by
      have hmem : CellAttachment.modelAttachedStretch hk ε r δ y ∈
          CellAttachment.modelAttachedRegion hk ε r δ :=
        (CellAttachment.modelAttachedStretch_equiv hk c ε r δ hδ0 hδr hr).1 y hy
      have hsub : CellAttachment.modelAttachedStretch hk ε r δ y ∈
          sublevel (CellAttachment.modelAttachedFunction hk c ε r δ) c := by
        rw [← CellAttachment.modelAttachedRegion_eq_sublevel hk c ε r δ]
        exact hmem
      change CellAttachment.modelAttachedFunction hk c ε r δ
        (CellAttachment.modelAttachedStretch hk ε r δ y) ≤ c
      simpa [sublevel] using hsub)
    (fun y hy => CellAttachment.modelAttachedFunction_stretch_boundary hk c ε r δ hδ0 hδr hr y hy)
    (fun y hy => CellAttachment.modelAttachedFunction_stretch_strict hk c ε r δ hδ0 hδr hr y hy)
    (hcs₁ := hcs₁)
    (hcs₂ := hcs₂)
    (hchart₁ := hchart₁)
    (hchart₂ := hchart₂)

theorem contMDiff_modelAttachedUnstretch_sublevel {m k : ℕ} (hk : k ≤ m + 1) (c ε r δ : ℝ)
    (hδ0 : 0 < δ) (hδr : δ < r ^ 2)
    (hcs₁ : ChartedSpace (MorseHalfSpace m)
        (SublevelSpace (CellAttachment.modelAttachedFunction hk c ε r δ) c) :=
      sublevelChartedSpace (m := m) (CellAttachment.modelAttachedFunction hk c ε r δ) c
        (CellAttachment.contDiff_modelAttachedFunction hk c ε r δ)
        (CellAttachment.fderiv_modelAttachedFunction_ne_zero hk c ε r δ hδ0 hδr))
    (hcs₂ : ChartedSpace (MorseHalfSpace m)
        (SublevelSpace (CellAttachment.morseNormalForm hk c) (c + r ^ 2 / 2)) :=
      sublevelChartedSpace (m := m) (CellAttachment.morseNormalForm hk c)
        (c + r ^ 2 / 2) (CellAttachment.contDiff_morseNormalForm hk c)
        (fun y hy => CellAttachment.fderiv_morseNormalForm_ne_zero hk c (r ^ 2 / 2)
          (by
            have hz : (0 : ℝ) < r ^ 2 := sq_pos_of_ne_zero (by
              intro hr0'
              exact (lt_irrefl (0 : ℝ)) (by
                have hlt : δ < 0 := by
                  rw [hr0', zero_pow two_ne_zero] at hδr
                  exact hδr
                linarith [hδ0, hlt]))
            exact div_pos hz (by norm_num)) y hy))
    (hchart₁ : ∀ y : SublevelSpace (CellAttachment.modelAttachedFunction hk c ε r δ) c,
      hcs₁.chartAt y =
        (if h : CellAttachment.modelAttachedFunction hk c ε r δ y.1 = c then
          sublevelBoundaryChart (CellAttachment.modelAttachedFunction hk c ε r δ) c y h
            (CellAttachment.contDiff_modelAttachedFunction hk c ε r δ)
            (CellAttachment.fderiv_modelAttachedFunction_ne_zero hk c ε r δ hδ0 hδr y.1 h)
        else sublevelInteriorChart (CellAttachment.modelAttachedFunction hk c ε r δ) c y
          (lt_of_le_of_ne (show CellAttachment.modelAttachedFunction hk c ε r δ y.1 ≤ c from y.2) h)
          (CellAttachment.contDiff_modelAttachedFunction hk c ε r δ)) := by
      intro y
      rfl)
    (hchart₂ : ∀ y : SublevelSpace (CellAttachment.morseNormalForm hk c) (c + r ^ 2 / 2),
      hcs₂.chartAt y =
        (if h : CellAttachment.morseNormalForm hk c y.1 = c + r ^ 2 / 2 then
          sublevelBoundaryChart (CellAttachment.morseNormalForm hk c) (c + r ^ 2 / 2) y h
            (CellAttachment.contDiff_morseNormalForm hk c)
            (CellAttachment.fderiv_morseNormalForm_ne_zero hk c (r ^ 2 / 2)
              (by
                have hz : (0 : ℝ) < r ^ 2 := sq_pos_of_ne_zero (by
                  intro hr0'
                  exact (lt_irrefl (0 : ℝ)) (by
                    have hlt : δ < 0 := by
                      rw [hr0', zero_pow two_ne_zero] at hδr
                      exact hδr
                    linarith [hδ0, hlt]))
                exact div_pos hz (by norm_num)) y.1 h)
        else sublevelInteriorChart (CellAttachment.morseNormalForm hk c) (c + r ^ 2 / 2) y
          (lt_of_le_of_ne (show CellAttachment.morseNormalForm hk c y.1 ≤ c + r ^ 2 / 2 from y.2) h)
          (CellAttachment.contDiff_morseNormalForm hk c)) := by
      intro y
      rfl) :
    ContMDiff (morseModelWithCornersHalfSpace m) (morseModelWithCornersHalfSpace m) (⊤ : ℕ∞)
      (fun y : SublevelSpace (CellAttachment.modelAttachedFunction hk c ε r δ) c =>
        (⟨CellAttachment.modelAttachedUnstretch hk ε r δ y.1,
          (by
            have hm : CellAttachment.morseNormalForm hk c
                (CellAttachment.modelAttachedUnstretch hk ε r δ y.1) ≤ c + r ^ 2 / 2 :=
              by
                have hz : (0 : ℝ) < r ^ 2 := sq_pos_of_ne_zero (by
                  intro hr0'
                  exact (lt_irrefl (0 : ℝ)) (by
                    have hlt : δ < 0 := by
                      rw [hr0', zero_pow two_ne_zero] at hδr
                      exact hδr
                    linarith [hδ0, hlt]))
                exact (CellAttachment.modelAttachedStretch_equiv hk c ε r δ hδ0 hδr
                  (by
                    intro hr0'
                    exact (ne_of_gt hz) (by
                      rw [hr0', zero_pow two_ne_zero]))).2.1 y.1
                  (by
                    exact (CellAttachment.modelAttachedRegion_iff_sublevel hk c ε r δ y.1).mpr y.2)
            exact hm)⟩ :
          SublevelSpace (CellAttachment.morseNormalForm hk c) (c + r ^ 2 / 2))) := by
  let _ := hcs₁
  let _ := hcs₂
  let hr : r ≠ 0 := by
    intro hr0
    have hz : (0 : ℝ) < r ^ 2 := sq_pos_of_ne_zero (by
      intro hr0'
      exact (lt_irrefl (0 : ℝ)) (by
        have hlt : δ < 0 := by
          rw [hr0', zero_pow two_ne_zero] at hδr
          exact hδr
        linarith [hδ0, hlt]))
    exact (ne_of_gt hz) (by
      rw [hr0, zero_pow two_ne_zero])
  exact contMDiff_sublevelMap (m := m) (CellAttachment.modelAttachedFunction hk c ε r δ)
    (CellAttachment.morseNormalForm hk c) c (c + r ^ 2 / 2)
    (CellAttachment.contDiff_modelAttachedFunction hk c ε r δ)
    (CellAttachment.contDiff_morseNormalForm hk c)
    (CellAttachment.fderiv_modelAttachedFunction_ne_zero hk c ε r δ hδ0 hδr)
    (fun y hy => CellAttachment.fderiv_morseNormalForm_ne_zero hk c (r ^ 2 / 2)
      (by
        have hz : (0 : ℝ) < r ^ 2 := sq_pos_of_ne_zero (by
          intro hr0'
          exact (lt_irrefl (0 : ℝ)) (by
            have hlt : δ < 0 := by
              rw [hr0', zero_pow two_ne_zero] at hδr
              exact hδr
            linarith [hδ0, hlt]))
        exact div_pos hz (by norm_num)) y hy)
    (CellAttachment.modelAttachedUnstretch hk ε r δ)
    (CellAttachment.contDiff_modelAttachedUnstretch hk ε r δ hδ0 hδr hr)
    (fun y hy => (CellAttachment.modelAttachedStretch_equiv hk c ε r δ hδ0 hδr hr).2.1 y
      ((CellAttachment.modelAttachedRegion_iff_sublevel hk c ε r δ y).mpr hy))
    (fun y hy => CellAttachment.modelAttachedFunction_unstretch_boundary hk c ε r δ hδ0 hδr y
      ((CellAttachment.modelAttachedRegion_iff_sublevel hk c ε r δ y).mpr (le_of_eq hy)) hy)
    (fun y hy => CellAttachment.modelAttachedFunction_unstretch_strict hk c ε r δ hδ0 hδr y
      ((CellAttachment.modelAttachedRegion_iff_sublevel hk c ε r δ y).mpr (le_of_lt hy)) hy)
    (hcs₁ := hcs₁)
    (hcs₂ := hcs₂)
    (hchart₁ := hchart₁)
    (hchart₂ := hchart₂)

noncomputable def modelAttachedSublevelDiffeomorph {m k : ℕ} (hk : k ≤ m + 1) (c ε r δ : ℝ)
    (hδ0 : 0 < δ) (hδr : δ < r ^ 2) (hr : r ≠ 0)
    (hcs₁ : ChartedSpace (MorseHalfSpace m)
        (SublevelSpace (CellAttachment.morseNormalForm hk c) (c + r ^ 2 / 2)) :=
      sublevelChartedSpace (m := m) (CellAttachment.morseNormalForm hk c)
        (c + r ^ 2 / 2) (CellAttachment.contDiff_morseNormalForm hk c)
        (fun y hy => CellAttachment.fderiv_morseNormalForm_ne_zero hk c (r ^ 2 / 2) (by positivity) y hy))
    (hcs₂ : ChartedSpace (MorseHalfSpace m)
        (SublevelSpace (CellAttachment.modelAttachedFunction hk c ε r δ) c) :=
      sublevelChartedSpace (m := m) (CellAttachment.modelAttachedFunction hk c ε r δ) c
        (CellAttachment.contDiff_modelAttachedFunction hk c ε r δ)
        (CellAttachment.fderiv_modelAttachedFunction_ne_zero hk c ε r δ hδ0 hδr))
    (hchart₁ : ∀ y : SublevelSpace (CellAttachment.morseNormalForm hk c) (c + r ^ 2 / 2),
      hcs₁.chartAt y =
        (if h : CellAttachment.morseNormalForm hk c y.1 = c + r ^ 2 / 2 then
          sublevelBoundaryChart (CellAttachment.morseNormalForm hk c) (c + r ^ 2 / 2) y h
            (CellAttachment.contDiff_morseNormalForm hk c)
            (CellAttachment.fderiv_morseNormalForm_ne_zero hk c (r ^ 2 / 2) (by positivity) y.1 h)
        else sublevelInteriorChart (CellAttachment.morseNormalForm hk c) (c + r ^ 2 / 2) y
          (lt_of_le_of_ne (show CellAttachment.morseNormalForm hk c y.1 ≤ c + r ^ 2 / 2 from y.2) h)
          (CellAttachment.contDiff_morseNormalForm hk c)) := by
      intro y
      rfl)
    (hchart₂ : ∀ y : SublevelSpace (CellAttachment.modelAttachedFunction hk c ε r δ) c,
      hcs₂.chartAt y =
        (if h : CellAttachment.modelAttachedFunction hk c ε r δ y.1 = c then
          sublevelBoundaryChart (CellAttachment.modelAttachedFunction hk c ε r δ) c y h
            (CellAttachment.contDiff_modelAttachedFunction hk c ε r δ)
            (CellAttachment.fderiv_modelAttachedFunction_ne_zero hk c ε r δ hδ0 hδr y.1 h)
        else sublevelInteriorChart (CellAttachment.modelAttachedFunction hk c ε r δ) c y
          (lt_of_le_of_ne (show CellAttachment.modelAttachedFunction hk c ε r δ y.1 ≤ c from y.2) h)
          (CellAttachment.contDiff_modelAttachedFunction hk c ε r δ)) := by
      intro y
      rfl) :
    SublevelSpace (CellAttachment.morseNormalForm hk c) (c + r ^ 2 / 2) ≃ₘ⟮
      morseModelWithCornersHalfSpace m, morseModelWithCornersHalfSpace m⟯
      SublevelSpace (CellAttachment.modelAttachedFunction hk c ε r δ) c where
  toEquiv :=
    { toFun := fun y => (⟨CellAttachment.modelAttachedStretch hk ε r δ y.1,
        (by
          have hm : CellAttachment.modelAttachedStretch hk ε r δ y.1 ∈
              CellAttachment.modelAttachedRegion hk ε r δ :=
            (CellAttachment.modelAttachedStretch_equiv hk c ε r δ hδ0 hδr hr).1 y.1 y.2
          have hsub : CellAttachment.modelAttachedStretch hk ε r δ y.1 ∈
              sublevel (CellAttachment.modelAttachedFunction hk c ε r δ) c := by
            rw [← CellAttachment.modelAttachedRegion_eq_sublevel hk c ε r δ]
            exact hm
          exact hsub)⟩ :
        SublevelSpace (CellAttachment.modelAttachedFunction hk c ε r δ) c)
      invFun := fun y => (⟨CellAttachment.modelAttachedUnstretch hk ε r δ y.1,
        (CellAttachment.modelAttachedStretch_equiv hk c ε r δ hδ0 hδr hr).2.1 y.1
          ((CellAttachment.modelAttachedRegion_iff_sublevel hk c ε r δ y.1).mpr y.2)⟩ :
        SublevelSpace (CellAttachment.morseNormalForm hk c) (c + r ^ 2 / 2))
      left_inv := by
        intro y
        apply Subtype.ext
        exact CellAttachment.modelAttachedUnstretch_stretch hk ε r δ hδ0 hδr hr y.1
      right_inv := by
        intro y
        apply Subtype.ext
        exact CellAttachment.modelAttachedStretch_unstretch hk ε r δ hδ0 hδr hr y.1 }
  contMDiff_toFun := by
    simpa using (contMDiff_modelAttachedStretch_sublevel (hk := hk) (c := c) (ε := ε) (r := r)
      (δ := δ) (hδ0 := hδ0) (hδr := hδr) (hr := hr) (hcs₁ := hcs₁) (hcs₂ := hcs₂)
      (hchart₁ := hchart₁) (hchart₂ := hchart₂))
  contMDiff_invFun := by
    simpa using (contMDiff_modelAttachedUnstretch_sublevel (hk := hk) (c := c) (ε := ε) (r := r)
      (δ := δ) (hδ0 := hδ0) (hδr := hδr) (hcs₁ := hcs₂) (hcs₂ := hcs₁)
      (hchart₁ := hchart₂) (hchart₂ := hchart₁))

theorem modelAttachedSublevelIsManifold {m k : ℕ} (hk : k ≤ m + 1) (c ε r δ : ℝ)
    (hδ0 : 0 < δ) (hδr : δ < r ^ 2) :
    @IsManifold ℝ _ (MorseModel (m + 1)) _ _ (MorseHalfSpace m) _
      (morseModelWithCornersHalfSpace m) (⊤ : ℕ∞)
      (SublevelSpace (CellAttachment.modelAttachedFunction hk c ε r δ) c) _
      (sublevelChartedSpace (m := m) (CellAttachment.modelAttachedFunction hk c ε r δ) c
        (CellAttachment.contDiff_modelAttachedFunction hk c ε r δ)
        (CellAttachment.fderiv_modelAttachedFunction_ne_zero hk c ε r δ hδ0 hδr)) :=
  sublevelIsManifold (m := m) (CellAttachment.modelAttachedFunction hk c ε r δ) c
    (CellAttachment.contDiff_modelAttachedFunction hk c ε r δ)
    (CellAttachment.fderiv_modelAttachedFunction_ne_zero hk c ε r δ hδ0 hδr)

abbrev morseLowerSublevel {m k : ℕ} (hk : k ≤ m + 1) (c ε : ℝ) : Type :=
  SublevelSpace (CellAttachment.morseNormalForm hk c) (c - ε)

abbrev morseUpperSublevel {m k : ℕ} (hk : k ≤ m + 1) (c r : ℝ) : Type :=
  SublevelSpace (CellAttachment.morseNormalForm hk c) (c + r ^ 2 / 2)

abbrev morseHandleSublevel {m k : ℕ} (hk : k ≤ m + 1) (c ε r δ : ℝ) : Type :=
  SublevelSpace (CellAttachment.modelAttachedFunction hk c ε r δ) c

theorem morseLowerSublevel_mem_upper {m k : ℕ} (hk : k ≤ m + 1) (c ε r : ℝ)
    (hε : 0 ≤ ε) (a : morseLowerSublevel hk c ε) :
    CellAttachment.morseNormalForm hk c a.1 ≤ c + r ^ 2 / 2 := by
  have hle : CellAttachment.morseNormalForm hk c a.1 ≤ c - ε := by
    change a.1 ∈ sublevel (CellAttachment.morseNormalForm hk c) (c - ε)
    exact a.2
  have hr2 : 0 ≤ r ^ 2 := sq_nonneg r
  nlinarith only [hle, hε, hr2]

theorem morseUpperSublevel_mem_stretch_handle {m k : ℕ} (hk : k ≤ m + 1) (c ε r δ : ℝ)
    (hδ0 : 0 < δ) (hδr : δ < r ^ 2) (hr : r ≠ 0) (u : morseUpperSublevel hk c r) :
    CellAttachment.modelAttachedStretch hk ε r δ u.1 ∈
      sublevel (CellAttachment.modelAttachedFunction hk c ε r δ) c := by
  change CellAttachment.modelAttachedFunction hk c ε r δ
    (CellAttachment.modelAttachedStretch hk ε r δ u.1) ≤ c
  exact (CellAttachment.modelAttachedRegion_iff_sublevel hk c ε r δ
    (CellAttachment.modelAttachedStretch hk ε r δ u.1)).mp
    ((CellAttachment.modelAttachedStretch_equiv hk c ε r δ hδ0 hδr hr).1 u.1 (by
      exact u.2))

noncomputable def morseHandleGlueMap {m k : ℕ} (hk : k ≤ m + 1) (c ε r δ : ℝ)
    (hε : 0 ≤ ε) (hδ0 : 0 < δ) (hδr : δ < r ^ 2) (hr : r ≠ 0) :
    morseLowerSublevel hk c ε → morseHandleSublevel hk c ε r δ :=
  fun a => ⟨CellAttachment.modelAttachedStretch hk ε r δ a.1, by
    change CellAttachment.modelAttachedFunction hk c ε r δ
      (CellAttachment.modelAttachedStretch hk ε r δ a.1) ≤ c
    exact (CellAttachment.modelAttachedRegion_iff_sublevel hk c ε r δ
      (CellAttachment.modelAttachedStretch hk ε r δ a.1)).mp
      ((CellAttachment.modelAttachedStretch_equiv hk c ε r δ hδ0 hδr hr).1 a.1
        (morseLowerSublevel_mem_upper hk c ε r hε a))⟩

abbrev morseAttachedSpace {m k : ℕ} (hk : k ≤ m + 1) (c ε r δ : ℝ)
    (hε : 0 ≤ ε) (hδ0 : 0 < δ) (hδr : δ < r ^ 2) (hr : r ≠ 0) : Type :=
  DifferentialGeometry.Topology.AdjunctionSpace
    (i := fun a : morseLowerSublevel hk c ε => a)
    (φ := morseHandleGlueMap hk c ε r δ hε hδ0 hδr hr)

theorem cocoreModelPoint_eq_modelHandleMap {n k : ℕ} (hk : k ≤ n) (ε r : ℝ)
    (u : CellBoundary k) (w : ClosedCell (n - k)) :
    cocoreModelPoint hk ε r (u, w) =
      modelHandleMap hk ε r (cellBoundaryInclusion k u, w) := by
  dsimp [cocoreModelPoint]
  rw [modelHandleMap_attachingRegion]

noncomputable def morseAttachingMap {m k : ℕ} (hk : k ≤ m + 1) (c ε r : ℝ)
    (hε : 0 < ε) : AttachingRegion k (m + 1 - k) → morseLowerSublevel hk c ε :=
  fun p => ⟨cocoreModelPoint hk ε r p, le_of_eq (morseNormalForm_cocoreModelPoint hk c ε r (le_of_lt hε) p)⟩

abbrev morseStandardHandleSpace {m k : ℕ} (hk : k ≤ m + 1) (c ε r : ℝ)
    (hε : 0 < ε) : Type :=
  Handle.AdjunctionSpace k (m + 1 - k) (morseAttachingMap hk c ε r hε)

theorem morseAttachingMap_eq_modelHandleMap {m k : ℕ} (hk : k ≤ m + 1) (c ε r : ℝ)
    (hε : 0 < ε) (a : AttachingRegion k (m + 1 - k)) :
    (morseAttachingMap hk c ε r hε a : MorseModel (m + 1)) =
      modelHandleMap hk ε r (attachingInclusion k (m + 1 - k) a) := by
  rcases a with ⟨u, w⟩
  dsimp [morseAttachingMap, attachingInclusion]
  exact cocoreModelPoint_eq_modelHandleMap hk ε r u w

theorem isClosed_morseLowerSublevel {m k : ℕ} (hk : k ≤ m + 1) (c ε : ℝ) :
    IsClosed (sublevel (morseNormalForm hk c) (c - ε) : Set (MorseModel (m + 1))) := by
  have hcont : Continuous (morseNormalForm hk c) :=
    (contDiff_morseNormalForm (m := ∞) hk c).continuous
  change IsClosed ((morseNormalForm hk c) ⁻¹' Set.Iic (c - ε))
  exact isClosed_Iic.preimage hcont

theorem disjoint_modelHandleMap_lower {m k : ℕ} (hk : k ≤ m + 1) (c ε r : ℝ) (hε : 0 < ε) :
    Disjoint (modelHandleMap hk ε r '' (Set.univ \ attachingRegion k (m + 1 - k)))
      (sublevel (morseNormalForm hk c) (c - ε) : Set (MorseModel (m + 1))) := by
  rw [Set.disjoint_left]
  intro y hys hyt
  rcases hys with ⟨p, hp, hpy⟩
  have hiff := (modelHandleMap_mem_lower_iff hk c ε r hε p).mp (by simpa [hpy] using hyt)
  have hreg : p ∈ attachingRegion k (m + 1 - k) := by
    dsimp [attachingRegion]
    exact hiff
  exact hp.2 hreg

theorem continuous_modelHandleMap {n k : ℕ} (hk : k ≤ n) (ε r : ℝ) :
    Continuous (modelHandleMap hk ε r) := by
  have hpair : Continuous (fun p : StandardHandle k (n - k) =>
      ((Real.sqrt (2 * ε + r ^ 2 * ‖(p.2 : EuclideanSpace ℝ (Fin (n - k)))‖ ^ 2)) •
        (p.1 : EuclideanSpace ℝ (Fin k)),
       r • (p.2 : EuclideanSpace ℝ (Fin (n - k))))) := by
    fun_prop
  have hrec : Continuous (fun p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (n - k)) =>
      recombine hk p.1 p.2) := continuous_recombine hk
  have hstep := hrec.comp hpair
  exact hstep.congr (fun p => by rfl)

noncomputable def morseStandardHandleHomeoUnion {m k : ℕ} (hk : k ≤ m + 1) (c ε r : ℝ)
    (hε : 0 < ε) (hr : r ≠ 0) :
    morseStandardHandleSpace hk c ε r hε ≃ₜ
      {y : MorseModel (m + 1) //
        y ∈ sublevel (morseNormalForm hk c) (c - ε) ∪ Set.range (modelHandleMap hk ε r)} :=
  Handle.adjunctionHomeomorphUnionImage (φ := morseAttachingMap hk c ε r hε)
    (c := modelHandleMap hk ε r)
    (morseAttachingMap_eq_modelHandleMap hk c ε r hε)
    (modelHandleMap_injective hk ε r hε hr)
    (continuous_modelHandleMap hk ε r)
    (disjoint_modelHandleMap_lower hk c ε r hε)
    (isClosed_morseLowerSublevel hk c ε)

noncomputable def morseStandardHandleHomeoBounded {m k : ℕ} (hk : k ≤ m + 1) (c ε r : ℝ)
    (hε : 0 < ε) (hr : 0 < r) :
    morseStandardHandleSpace hk c ε r hε ≃ₜ
      {y : MorseModel (m + 1) //
        y ∈ sublevel (morseNormalForm hk c) (c - ε) ∪
          {y : MorseModel (m + 1) | ‖posPart hk y‖ ≤ r}} :=
  (morseStandardHandleHomeoUnion hk c ε r hε (ne_of_gt hr)).trans (subtypeSetHomeomorph (by
    rw [modelHandleMap_range hk ε r hε hr]
    exact lowerUnion_modelHandle hk c ε r (le_of_lt hr)))

noncomputable def morseAttachedToUpperFun {m k : ℕ} (hk : k ≤ m + 1) (c ε r δ : ℝ)
    (hε : 0 ≤ ε) (hδ0 : 0 < δ) (hδr : δ < r ^ 2) (hr : r ≠ 0) :
    morseLowerSublevel hk c ε ⊕ morseHandleSublevel hk c ε r δ → morseUpperSublevel hk c r :=
  Sum.elim
    (fun a : morseLowerSublevel hk c ε =>
      (⟨a.1, morseLowerSublevel_mem_upper hk c ε r hε a⟩ : morseUpperSublevel hk c r))
    (fun b : morseHandleSublevel hk c ε r δ =>
      (⟨CellAttachment.modelAttachedUnstretch hk ε r δ b.1, by
        change CellAttachment.morseNormalForm hk c
          (CellAttachment.modelAttachedUnstretch hk ε r δ b.1) ≤ c + r ^ 2 / 2
        exact (CellAttachment.modelAttachedStretch_equiv hk c ε r δ hδ0 hδr hr).2.1 b.1
          ((CellAttachment.modelAttachedRegion_iff_sublevel hk c ε r δ b.1).mpr b.2)⟩ :
        morseUpperSublevel hk c r))

private theorem morseAttachedToUpperFun_rel {m k : ℕ} (hk : k ≤ m + 1) (c ε r δ : ℝ)
    (hε : 0 ≤ ε) (hδ0 : 0 < δ) (hδr : δ < r ^ 2) (hr : r ≠ 0) :
    ∀ a b : morseLowerSublevel hk c ε ⊕ morseHandleSublevel hk c ε r δ,
      DifferentialGeometry.Topology.adjunctionRel
        (i := fun a : morseLowerSublevel hk c ε => a)
        (φ := morseHandleGlueMap hk c ε r δ hε hδ0 hδr hr) a b →
      morseAttachedToUpperFun hk c ε r δ hε hδ0 hδr hr a =
        morseAttachedToUpperFun hk c ε r δ hε hδ0 hδr hr b := by
  intro a b hab
  rcases hab with ⟨x, hx | hx⟩
  · rcases hx with ⟨ha, hb⟩
    subst a
    subst b
    apply Subtype.ext
    dsimp
    exact (CellAttachment.modelAttachedUnstretch_stretch hk ε r δ hδ0 hδr hr x.1).symm
  · rcases hx with ⟨hb, ha⟩
    subst a
    subst b
    apply Subtype.ext
    dsimp
    exact CellAttachment.modelAttachedUnstretch_stretch hk ε r δ hδ0 hδr hr x.1

noncomputable def morseAttachedToUpper {m k : ℕ} (hk : k ≤ m + 1) (c ε r δ : ℝ)
    (hε : 0 ≤ ε) (hδ0 : 0 < δ) (hδr : δ < r ^ 2) (hr : r ≠ 0) :
    morseAttachedSpace hk c ε r δ hε hδ0 hδr hr → morseUpperSublevel hk c r :=
  Quot.lift (morseAttachedToUpperFun hk c ε r δ hε hδ0 hδr hr)
    (morseAttachedToUpperFun_rel hk c ε r δ hε hδ0 hδr hr)

theorem morseAttachedToUpper_lower {m k : ℕ} (hk : k ≤ m + 1) (c ε r δ : ℝ)
    (hε : 0 ≤ ε) (hδ0 : 0 < δ) (hδr : δ < r ^ 2) (hr : r ≠ 0)
    (a : morseLowerSublevel hk c ε) :
    morseAttachedToUpper hk c ε r δ hε hδ0 hδr hr
      (DifferentialGeometry.Topology.adjunctionCell
        (i := fun a : morseLowerSublevel hk c ε => a)
        (morseHandleGlueMap hk c ε r δ hε hδ0 hδr hr) a) =
      (⟨a.1, morseLowerSublevel_mem_upper hk c ε r hε a⟩ : morseUpperSublevel hk c r) := by
  exact Quot.lift_mk (morseAttachedToUpperFun hk c ε r δ hε hδ0 hδr hr)
    (morseAttachedToUpperFun_rel hk c ε r δ hε hδ0 hδr hr) (Sum.inl a)

theorem morseAttachedToUpper_handle {m k : ℕ} (hk : k ≤ m + 1) (c ε r δ : ℝ)
    (hε : 0 ≤ ε) (hδ0 : 0 < δ) (hδr : δ < r ^ 2) (hr : r ≠ 0)
    (b : morseHandleSublevel hk c ε r δ) :
    morseAttachedToUpper hk c ε r δ hε hδ0 hδr hr
      (DifferentialGeometry.Topology.adjunctionLower
        (morseHandleGlueMap hk c ε r δ hε hδ0 hδr hr) b) =
      (⟨CellAttachment.modelAttachedUnstretch hk ε r δ b.1, by
        change CellAttachment.morseNormalForm hk c
          (CellAttachment.modelAttachedUnstretch hk ε r δ b.1) ≤ c + r ^ 2 / 2
        exact (CellAttachment.modelAttachedStretch_equiv hk c ε r δ hδ0 hδr hr).2.1 b.1
          ((CellAttachment.modelAttachedRegion_iff_sublevel hk c ε r δ b.1).mpr b.2)⟩ :
        morseUpperSublevel hk c r) := by
  exact Quot.lift_mk (morseAttachedToUpperFun hk c ε r δ hε hδ0 hδr hr)
    (morseAttachedToUpperFun_rel hk c ε r δ hε hδ0 hδr hr) (Sum.inr b)

noncomputable def morseUpperToAttached {m k : ℕ} (hk : k ≤ m + 1) (c ε r δ : ℝ)
    (hε : 0 ≤ ε) (hδ0 : 0 < δ) (hδr : δ < r ^ 2) (hr : r ≠ 0) :
    morseUpperSublevel hk c r → morseAttachedSpace hk c ε r δ hε hδ0 hδr hr :=
  fun u => DifferentialGeometry.Topology.adjunctionLower
    (morseHandleGlueMap hk c ε r δ hε hδ0 hδr hr)
    ⟨CellAttachment.modelAttachedStretch hk ε r δ u.1,
      morseUpperSublevel_mem_stretch_handle hk c ε r δ hδ0 hδr hr u⟩

theorem morseUpperToAttached_left_inv {m k : ℕ} (hk : k ≤ m + 1) (c ε r δ : ℝ)
    (hε : 0 ≤ ε) (hδ0 : 0 < δ) (hδr : δ < r ^ 2) (hr : r ≠ 0) :
    Function.LeftInverse (morseUpperToAttached hk c ε r δ hε hδ0 hδr hr)
      (morseAttachedToUpper hk c ε r δ hε hδ0 hδr hr) := by
  intro x
  rcases Quot.exists_rep x with ⟨z, rfl⟩
  cases z with
  | inl a =>
      have hmem : CellAttachment.modelAttachedStretch hk ε r δ a.1 ∈
          sublevel (CellAttachment.modelAttachedFunction hk c ε r δ) c :=
        morseUpperSublevel_mem_stretch_handle hk c ε r δ hδ0 hδr hr
          (⟨a.1, morseLowerSublevel_mem_upper hk c ε r hε a⟩ : morseUpperSublevel hk c r)
      change morseUpperToAttached hk c ε r δ hε hδ0 hδr hr
        (morseAttachedToUpper hk c ε r δ hε hδ0 hδr hr
          (DifferentialGeometry.Topology.adjunctionCell
            (i := fun a : morseLowerSublevel hk c ε => a)
            (morseHandleGlueMap hk c ε r δ hε hδ0 hδr hr) a)) =
        DifferentialGeometry.Topology.adjunctionCell
          (i := fun a : morseLowerSublevel hk c ε => a)
          (morseHandleGlueMap hk c ε r δ hε hδ0 hδr hr) a
      rw [morseAttachedToUpper_lower hk c ε r δ hε hδ0 hδr hr a]
      dsimp [morseUpperToAttached]
      apply Quot.sound
      refine ⟨a, Or.inr ?_⟩
      constructor <;> rfl
  | inr b =>
      change morseUpperToAttached hk c ε r δ hε hδ0 hδr hr
        (morseAttachedToUpper hk c ε r δ hε hδ0 hδr hr
          (DifferentialGeometry.Topology.adjunctionLower
            (morseHandleGlueMap hk c ε r δ hε hδ0 hδr hr) b)) =
        DifferentialGeometry.Topology.adjunctionLower
          (morseHandleGlueMap hk c ε r δ hε hδ0 hδr hr) b
      rw [morseAttachedToUpper_handle hk c ε r δ hε hδ0 hδr hr b]
      apply congrArg (fun t : morseHandleSublevel hk c ε r δ =>
        DifferentialGeometry.Topology.adjunctionLower
          (morseHandleGlueMap hk c ε r δ hε hδ0 hδr hr) t)
      apply Subtype.ext
      exact CellAttachment.modelAttachedStretch_unstretch hk ε r δ hδ0 hδr hr b.1

theorem morseUpperToAttached_right_inv {m k : ℕ} (hk : k ≤ m + 1) (c ε r δ : ℝ)
    (hε : 0 ≤ ε) (hδ0 : 0 < δ) (hδr : δ < r ^ 2) (hr : r ≠ 0) :
    Function.RightInverse (morseUpperToAttached hk c ε r δ hε hδ0 hδr hr)
      (morseAttachedToUpper hk c ε r δ hε hδ0 hδr hr) := by
  intro u
  dsimp [morseUpperToAttached]
  rw [morseAttachedToUpper_handle hk c ε r δ hε hδ0 hδr hr]
  apply Subtype.ext
  exact CellAttachment.modelAttachedUnstretch_stretch hk ε r δ hδ0 hδr hr u.1

theorem continuous_morseAttachedToUpper {m k : ℕ} (hk : k ≤ m + 1) (c ε r δ : ℝ)
    (hε : 0 ≤ ε) (hδ0 : 0 < δ) (hδr : δ < r ^ 2) (hr : r ≠ 0) :
    Continuous (morseAttachedToUpper hk c ε r δ hε hδ0 hδr hr) := by
  dsimp [morseAttachedToUpper]
  refine continuous_quot_lift (morseAttachedToUpperFun_rel hk c ε r δ hε hδ0 hδr hr) ?_
  dsimp [morseAttachedToUpperFun]
  exact Continuous.sumElim
    (Continuous.subtype_mk continuous_subtype_val (by
      intro a
      change CellAttachment.morseNormalForm hk c a.1 ≤ c + r ^ 2 / 2
      exact morseLowerSublevel_mem_upper hk c ε r hε a))
    (Continuous.subtype_mk
      ((CellAttachment.contDiff_modelAttachedUnstretch hk ε r δ hδ0 hδr hr).continuous.comp
        continuous_subtype_val)
      (by
        intro b
        change CellAttachment.morseNormalForm hk c
          (CellAttachment.modelAttachedUnstretch hk ε r δ b.1) ≤ c + r ^ 2 / 2
        exact (CellAttachment.modelAttachedStretch_equiv hk c ε r δ hδ0 hδr hr).2.1 b.1
          ((CellAttachment.modelAttachedRegion_iff_sublevel hk c ε r δ b.1).mpr b.2)))

theorem continuous_morseUpperToAttached {m k : ℕ} (hk : k ≤ m + 1) (c ε r δ : ℝ)
    (hε : 0 ≤ ε) (hδ0 : 0 < δ) (hδr : δ < r ^ 2) (hr : r ≠ 0) :
    Continuous (morseUpperToAttached hk c ε r δ hε hδ0 hδr hr) := by
  exact Continuous.comp
    (continuous_adjunctionLower (i := fun a : morseLowerSublevel hk c ε => a)
      (φ := morseHandleGlueMap hk c ε r δ hε hδ0 hδr hr))
    (Continuous.subtype_mk
      ((CellAttachment.contDiff_modelAttachedStretch hk ε r δ hδ0 hδr hr).continuous.comp
        continuous_subtype_val)
      (fun u => morseUpperSublevel_mem_stretch_handle hk c ε r δ hδ0 hδr hr u))

noncomputable def morseAttachedHomeoUpper {m k : ℕ} (hk : k ≤ m + 1) (c ε r δ : ℝ)
    (hε : 0 ≤ ε) (hδ0 : 0 < δ) (hδr : δ < r ^ 2) (hr : r ≠ 0) :
    morseAttachedSpace hk c ε r δ hε hδ0 hδr hr ≃ₜ morseUpperSublevel hk c r where
  toFun := morseAttachedToUpper hk c ε r δ hε hδ0 hδr hr
  invFun := morseUpperToAttached hk c ε r δ hε hδ0 hδr hr
  left_inv := morseUpperToAttached_left_inv hk c ε r δ hε hδ0 hδr hr
  right_inv := morseUpperToAttached_right_inv hk c ε r δ hε hδ0 hδr hr
  continuous_toFun := continuous_morseAttachedToUpper hk c ε r δ hε hδ0 hδr hr
  continuous_invFun := continuous_morseUpperToAttached hk c ε r δ hε hδ0 hδr hr

@[reducible]
noncomputable def morseUpperChartedSpace {m k : ℕ} (hk : k ≤ m + 1) (c r : ℝ) (hr : r ≠ 0) :
    ChartedSpace (MorseHalfSpace m) (morseUpperSublevel hk c r) :=
  sublevelChartedSpace (m := m) (CellAttachment.morseNormalForm hk c) (c + r ^ 2 / 2)
    (CellAttachment.contDiff_morseNormalForm hk c)
    (fun y hy => CellAttachment.fderiv_morseNormalForm_ne_zero hk c (r ^ 2 / 2) (by positivity) y hy)

theorem morseUpperIsManifold {m k : ℕ} (hk : k ≤ m + 1) (c r : ℝ) (hr : r ≠ 0) :
    @IsManifold ℝ _ (MorseModel (m + 1)) _ _ (MorseHalfSpace m) _
      (morseModelWithCornersHalfSpace m) (⊤ : ℕ∞)
      (morseUpperSublevel hk c r) _ (morseUpperChartedSpace hk c r hr) :=
  sublevelIsManifold (m := m) (CellAttachment.morseNormalForm hk c) (c + r ^ 2 / 2)
    (CellAttachment.contDiff_morseNormalForm hk c)
    (fun y hy => CellAttachment.fderiv_morseNormalForm_ne_zero hk c (r ^ 2 / 2) (by positivity) y hy)

noncomputable def morseAttachedHomeoRounded {m k : ℕ} (hk : k ≤ m + 1) (c ε r δ : ℝ)
    (hε : 0 ≤ ε) (hδ0 : 0 < δ) (hδr : δ < r ^ 2) (hr : r ≠ 0) :
    morseAttachedSpace hk c ε r δ hε hδ0 hδr hr ≃ₜ
      SublevelSpace (CellAttachment.modelAttachedFunction hk c ε r δ) c := by
  classical
  let _ : ChartedSpace (MorseHalfSpace m) (morseUpperSublevel hk c r) :=
    morseUpperChartedSpace hk c r hr
  let _ : ChartedSpace (MorseHalfSpace m)
      (SublevelSpace (CellAttachment.modelAttachedFunction hk c ε r δ) c) :=
    sublevelChartedSpace (m := m) (CellAttachment.modelAttachedFunction hk c ε r δ) c
      (CellAttachment.contDiff_modelAttachedFunction hk c ε r δ)
      (CellAttachment.fderiv_modelAttachedFunction_ne_zero hk c ε r δ hδ0 hδr)
  exact (morseAttachedHomeoUpper hk c ε r δ hε hδ0 hδr hr).trans
    (modelAttachedSublevelDiffeomorph hk c ε r δ hδ0 hδr hr).toHomeomorph

@[reducible]
noncomputable def morseAttachedChartedSpace {m k : ℕ} (hk : k ≤ m + 1) (c ε r δ : ℝ)
    (hε : 0 ≤ ε) (hδ0 : 0 < δ) (hδr : δ < r ^ 2) (hr : r ≠ 0) :
    ChartedSpace (MorseHalfSpace m) (morseAttachedSpace hk c ε r δ hε hδ0 hδr hr) :=
  by
    let _ : ChartedSpace (MorseHalfSpace m)
        (SublevelSpace (CellAttachment.modelAttachedFunction hk c ε r δ) c) :=
      sublevelChartedSpace (m := m) (CellAttachment.modelAttachedFunction hk c ε r δ) c
        (CellAttachment.contDiff_modelAttachedFunction hk c ε r δ)
        (CellAttachment.fderiv_modelAttachedFunction_ne_zero hk c ε r δ hδ0 hδr)
    exact chartedSpaceOfHomeomorph (morseAttachedHomeoRounded hk c ε r δ hε hδ0 hδr hr)

theorem morseAttachedIsManifold {m k : ℕ} (hk : k ≤ m + 1) (c ε r δ : ℝ)
    (hε : 0 ≤ ε) (hδ0 : 0 < δ) (hδr : δ < r ^ 2) (hr : r ≠ 0) :
    @IsManifold ℝ _ (MorseModel (m + 1)) _ _ (MorseHalfSpace m) _
      (morseModelWithCornersHalfSpace m) (⊤ : ℕ∞)
      (morseAttachedSpace hk c ε r δ hε hδ0 hδr hr) _
      (morseAttachedChartedSpace hk c ε r δ hε hδ0 hδr hr) := by
  classical
  let _ : ChartedSpace (MorseHalfSpace m)
      (SublevelSpace (CellAttachment.modelAttachedFunction hk c ε r δ) c) :=
    sublevelChartedSpace (m := m) (CellAttachment.modelAttachedFunction hk c ε r δ) c
      (CellAttachment.contDiff_modelAttachedFunction hk c ε r δ)
      (CellAttachment.fderiv_modelAttachedFunction_ne_zero hk c ε r δ hδ0 hδr)
  have hmani : @IsManifold ℝ _ (MorseModel (m + 1)) _ _ (MorseHalfSpace m) _
      (morseModelWithCornersHalfSpace m) (⊤ : ℕ∞)
      (SublevelSpace (CellAttachment.modelAttachedFunction hk c ε r δ) c) _ _ :=
    sublevelIsManifold (m := m) (CellAttachment.modelAttachedFunction hk c ε r δ) c
      (CellAttachment.contDiff_modelAttachedFunction hk c ε r δ)
      (CellAttachment.fderiv_modelAttachedFunction_ne_zero hk c ε r δ hδ0 hδr)
  let _ := hmani
  exact isManifoldOfHomeomorph (morseModelWithCornersHalfSpace m)
    (morseAttachedHomeoRounded hk c ε r δ hε hδ0 hδr hr)

noncomputable def morseAttachedDiffeomorphUpperNatural {m k : ℕ} (hk : k ≤ m + 1) (c ε r δ : ℝ)
    (hε : 0 ≤ ε) (hδ0 : 0 < δ) (hδr : δ < r ^ 2) (hr : r ≠ 0) :
    @Diffeomorph ℝ _ (MorseModel (m + 1)) _ _ (MorseModel (m + 1)) _ _
      (MorseHalfSpace m) _ (MorseHalfSpace m) _ (morseModelWithCornersHalfSpace m)
      (morseModelWithCornersHalfSpace m)
      (morseAttachedSpace hk c ε r δ hε hδ0 hδr hr) _
      (morseAttachedChartedSpace hk c ε r δ hε hδ0 hδr hr)
      (morseUpperSublevel hk c r) _ (morseUpperChartedSpace hk c r hr)
      (⊤ : ℕ∞) := by
  classical
  let _ : ChartedSpace (MorseHalfSpace m) (morseAttachedSpace hk c ε r δ hε hδ0 hδr hr) :=
    morseAttachedChartedSpace hk c ε r δ hε hδ0 hδr hr
  let _ : ChartedSpace (MorseHalfSpace m) (morseUpperSublevel hk c r) :=
    morseUpperChartedSpace hk c r hr
  let _ : ChartedSpace (MorseHalfSpace m)
      (SublevelSpace (CellAttachment.modelAttachedFunction hk c ε r δ) c) :=
    sublevelChartedSpace (m := m) (CellAttachment.modelAttachedFunction hk c ε r δ) c
      (CellAttachment.contDiff_modelAttachedFunction hk c ε r δ)
      (CellAttachment.fderiv_modelAttachedFunction_ne_zero hk c ε r δ hδ0 hδr)
  have hmani : @IsManifold ℝ _ (MorseModel (m + 1)) _ _ (MorseHalfSpace m) _
      (morseModelWithCornersHalfSpace m) (⊤ : ℕ∞)
      (SublevelSpace (CellAttachment.modelAttachedFunction hk c ε r δ) c) _ _ :=
    sublevelIsManifold (m := m) (CellAttachment.modelAttachedFunction hk c ε r δ) c
      (CellAttachment.contDiff_modelAttachedFunction hk c ε r δ)
      (CellAttachment.fderiv_modelAttachedFunction_ne_zero hk c ε r δ hδ0 hδr)
  let _ := hmani
  let H : morseAttachedSpace hk c ε r δ hε hδ0 hδr hr ≃ₜ
      SublevelSpace (CellAttachment.modelAttachedFunction hk c ε r δ) c :=
    morseAttachedHomeoRounded hk c ε r δ hε hδ0 hδr hr
  have hH : ContMDiff (morseModelWithCornersHalfSpace m) (morseModelWithCornersHalfSpace m) (⊤ : ℕ∞)
      (fun z : morseAttachedSpace hk c ε r δ hε hδ0 hδr hr => H z) :=
    contMDiff_homeomorph_of_chartedSpaceOfHomeomorph H (morseModelWithCornersHalfSpace m) (⊤ : ℕ∞)
  have hHs : ContMDiff (morseModelWithCornersHalfSpace m) (morseModelWithCornersHalfSpace m) (⊤ : ℕ∞)
      (fun r : SublevelSpace (CellAttachment.modelAttachedFunction hk c ε r δ) c => H.symm r) :=
    contMDiff_homeomorph_symm_of_chartedSpaceOfHomeomorph H (morseModelWithCornersHalfSpace m) (⊤ : ℕ∞)
  let D0 : SublevelSpace (CellAttachment.morseNormalForm hk c) (c + r ^ 2 / 2) ≃ₘ⟮
      morseModelWithCornersHalfSpace m, morseModelWithCornersHalfSpace m⟯
      SublevelSpace (CellAttachment.modelAttachedFunction hk c ε r δ) c :=
    modelAttachedSublevelDiffeomorph hk c ε r δ hδ0 hδr hr
  have hD0 : ContMDiff (morseModelWithCornersHalfSpace m) (morseModelWithCornersHalfSpace m) (⊤ : ℕ∞)
      (fun y : morseUpperSublevel hk c r => D0 y) :=
    D0.contMDiff_toFun
  have hD0s : ContMDiff (morseModelWithCornersHalfSpace m) (morseModelWithCornersHalfSpace m) (⊤ : ℕ∞)
      (fun r : SublevelSpace (CellAttachment.modelAttachedFunction hk c ε r δ) c => D0.symm r) :=
    D0.contMDiff_invFun
  refine
    { toEquiv := (morseAttachedHomeoUpper hk c ε r δ hε hδ0 hδr hr).toEquiv
      contMDiff_toFun := ?_
      contMDiff_invFun := ?_ }
  · have hcomp : ContMDiff (morseModelWithCornersHalfSpace m)
        (morseModelWithCornersHalfSpace m) (⊤ : ℕ∞)
        (fun z : morseAttachedSpace hk c ε r δ hε hδ0 hδr hr => D0.symm (H z)) :=
      hD0s.comp hH
    refine hcomp.congr ?_
    intro z
    apply Subtype.ext
    have hrel : D0.symm (H z) = morseAttachedHomeoUpper hk c ε r δ hε hδ0 hδr hr z := by
      dsimp [H]
      change D0.toEquiv.symm (D0.toEquiv (morseAttachedHomeoUpper hk c ε r δ hε hδ0 hδr hr z)) =
        morseAttachedHomeoUpper hk c ε r δ hε hδ0 hδr hr z
      exact D0.toEquiv.symm_apply_apply (morseAttachedHomeoUpper hk c ε r δ hε hδ0 hδr hr z)
    exact congrArg Subtype.val hrel.symm
  · have hcomp : ContMDiff (morseModelWithCornersHalfSpace m)
        (morseModelWithCornersHalfSpace m) (⊤ : ℕ∞)
        (fun y : morseUpperSublevel hk c r => H.symm (D0 y)) :=
      hHs.comp hD0
    refine hcomp.congr ?_
    intro y
    have hrel : H.symm (D0 y) = (morseAttachedHomeoUpper hk c ε r δ hε hδ0 hδr hr).symm y := by
      dsimp [H]
      have hz : D0.toHomeomorph.symm (D0 y) = y := by
        change D0.toEquiv.symm (D0.toEquiv y) = y
        exact D0.toEquiv.symm_apply_apply y
      change (morseAttachedHomeoUpper hk c ε r δ hε hδ0 hδr hr).symm
        (D0.toHomeomorph.symm (D0 y)) = (morseAttachedHomeoUpper hk c ε r δ hε hδ0 hδr hr).symm y
      rw [hz]
    exact hrel.symm

@[reducible]
noncomputable def morseLowerChartedSpace {m k : ℕ} (hk : k ≤ m + 1) (c ε : ℝ) (hε : 0 < ε) :
    ChartedSpace (MorseHalfSpace m) (morseLowerSublevel hk c ε) :=
  sublevelChartedSpace (m := m) (CellAttachment.morseNormalForm hk c) (c - ε)
    (CellAttachment.contDiff_morseNormalForm hk c)
    (fun y hy => CellAttachment.fderiv_morseNormalForm_ne_zero_lower hk c ε hε y hy)

noncomputable def morseAttachedLowerHomeo {m k : ℕ} (hk : k ≤ m + 1) (c ε r δ : ℝ)
    (hε : 0 ≤ ε) (hδ0 : 0 < δ) (hδr : δ < r ^ 2) (hr : r ≠ 0) :
    morseHandleSublevel hk c ε r δ ≃ₜ morseAttachedSpace hk c ε r δ hε hδ0 hδr hr where
  toFun := DifferentialGeometry.Topology.adjunctionLower
    (i := fun a : morseLowerSublevel hk c ε => a)
    (morseHandleGlueMap hk c ε r δ hε hδ0 hδr hr)
  invFun := fun z => ⟨CellAttachment.modelAttachedStretch hk ε r δ
    (morseAttachedToUpper hk c ε r δ hε hδ0 hδr hr z).1,
    morseUpperSublevel_mem_stretch_handle hk c ε r δ hδ0 hδr hr
      (morseAttachedToUpper hk c ε r δ hε hδ0 hδr hr z)⟩
  left_inv := by
    intro b
    apply Subtype.ext
    change CellAttachment.modelAttachedStretch hk ε r δ
      (morseAttachedToUpper hk c ε r δ hε hδ0 hδr hr
        (DifferentialGeometry.Topology.adjunctionLower
          (i := fun a : morseLowerSublevel hk c ε => a)
          (morseHandleGlueMap hk c ε r δ hε hδ0 hδr hr) b)).1 = b.1
    rw [morseAttachedToUpper_handle hk c ε r δ hε hδ0 hδr hr b]
    exact CellAttachment.modelAttachedStretch_unstretch hk ε r δ hδ0 hδr hr b.1
  right_inv := by
    intro z
    change DifferentialGeometry.Topology.adjunctionLower
      (i := fun a : morseLowerSublevel hk c ε => a)
      (morseHandleGlueMap hk c ε r δ hε hδ0 hδr hr)
      ⟨CellAttachment.modelAttachedStretch hk ε r δ
        (morseAttachedToUpper hk c ε r δ hε hδ0 hδr hr z).1,
        morseUpperSublevel_mem_stretch_handle hk c ε r δ hδ0 hδr hr
          (morseAttachedToUpper hk c ε r δ hε hδ0 hδr hr z)⟩ = z
    exact (morseAttachedHomeoUpper hk c ε r δ hε hδ0 hδr hr).left_inv z
  continuous_toFun := continuous_adjunctionLower
    (i := fun a : morseLowerSublevel hk c ε => a)
    (morseHandleGlueMap hk c ε r δ hε hδ0 hδr hr)
  continuous_invFun := Continuous.subtype_mk
    ((CellAttachment.contDiff_modelAttachedStretch hk ε r δ hδ0 hδr hr).continuous.comp
      (continuous_subtype_val.comp (continuous_morseAttachedToUpper hk c ε r δ hε hδ0 hδr hr))) (by
        intro z
        exact morseUpperSublevel_mem_stretch_handle hk c ε r δ hδ0 hδr hr
          (morseAttachedToUpper hk c ε r δ hε hδ0 hδr hr z))

theorem morseAttachedLowerHomeo_cell {m k : ℕ} (hk : k ≤ m + 1) (c ε r δ : ℝ)
    (hε : 0 ≤ ε) (hδ0 : 0 < δ) (hδr : δ < r ^ 2) (hr : r ≠ 0) (a : morseLowerSublevel hk c ε) :
    (morseAttachedLowerHomeo hk c ε r δ hε hδ0 hδr hr).symm
      (DifferentialGeometry.Topology.adjunctionCell
        (i := fun a : morseLowerSublevel hk c ε => a)
        (morseHandleGlueMap hk c ε r δ hε hδ0 hδr hr) a) =
      morseHandleGlueMap hk c ε r δ hε hδ0 hδr hr a := by
  rw [DifferentialGeometry.Topology.adjunction_coherence
    (i := fun a : morseLowerSublevel hk c ε => a)
    (morseHandleGlueMap hk c ε r δ hε hδ0 hδr hr) a]
  exact (morseAttachedLowerHomeo hk c ε r δ hε hδ0 hδr hr).left_inv
    (morseHandleGlueMap hk c ε r δ hε hδ0 hδr hr a)

noncomputable def morseAttachedNaturalHomeo {m k : ℕ} (hk : k ≤ m + 1) (c ε r δ : ℝ)
    (hε : 0 ≤ ε) (hδ0 : 0 < δ) (hδr : δ < r ^ 2) (hr : r ≠ 0) :
    morseAttachedSpace hk c ε r δ hε hδ0 hδr hr ≃ₜ morseHandleSublevel hk c ε r δ :=
  (morseAttachedLowerHomeo hk c ε r δ hε hδ0 hδr hr).symm

@[reducible]
noncomputable def morseHandleSublevelChartedSpace {m k : ℕ} (hk : k ≤ m + 1) (c ε r δ : ℝ)
    (hδ0 : 0 < δ) (hδr : δ < r ^ 2) :
    ChartedSpace (MorseHalfSpace m) (morseHandleSublevel hk c ε r δ) :=
  sublevelChartedSpace (m := m) (CellAttachment.modelAttachedFunction hk c ε r δ) c
    (CellAttachment.contDiff_modelAttachedFunction hk c ε r δ)
    (CellAttachment.fderiv_modelAttachedFunction_ne_zero hk c ε r δ hδ0 hδr)

@[reducible]
noncomputable def morseAttachedNaturalChartedSpace {m k : ℕ} (hk : k ≤ m + 1) (c ε r δ : ℝ)
    (hε : 0 ≤ ε) (hδ0 : 0 < δ) (hδr : δ < r ^ 2) (hr : r ≠ 0) :
    ChartedSpace (MorseHalfSpace m) (morseAttachedSpace hk c ε r δ hε hδ0 hδr hr) := by
  let _ : ChartedSpace (MorseHalfSpace m) (morseHandleSublevel hk c ε r δ) :=
    morseHandleSublevelChartedSpace hk c ε r δ hδ0 hδr
  exact chartedSpaceOfHomeomorph (morseAttachedNaturalHomeo hk c ε r δ hε hδ0 hδr hr)

theorem morseAttachedNaturalIsManifold {m k : ℕ} (hk : k ≤ m + 1) (c ε r δ : ℝ)
    (hε : 0 ≤ ε) (hδ0 : 0 < δ) (hδr : δ < r ^ 2) (hr : r ≠ 0) :
    @IsManifold ℝ _ (MorseModel (m + 1)) _ _ (MorseHalfSpace m) _
      (morseModelWithCornersHalfSpace m) (⊤ : ℕ∞)
      (morseAttachedSpace hk c ε r δ hε hδ0 hδr hr) _
      (morseAttachedNaturalChartedSpace hk c ε r δ hε hδ0 hδr hr) := by
  classical
  let _ : ChartedSpace (MorseHalfSpace m) (morseAttachedSpace hk c ε r δ hε hδ0 hδr hr) :=
    morseAttachedNaturalChartedSpace hk c ε r δ hε hδ0 hδr hr
  let _ : ChartedSpace (MorseHalfSpace m) (morseHandleSublevel hk c ε r δ) :=
    morseHandleSublevelChartedSpace hk c ε r δ hδ0 hδr
  have hmani : @IsManifold ℝ _ (MorseModel (m + 1)) _ _ (MorseHalfSpace m) _
      (morseModelWithCornersHalfSpace m) (⊤ : ℕ∞)
      (morseHandleSublevel hk c ε r δ) _ _ :=
    sublevelIsManifold (m := m) (CellAttachment.modelAttachedFunction hk c ε r δ) c
      (CellAttachment.contDiff_modelAttachedFunction hk c ε r δ)
      (CellAttachment.fderiv_modelAttachedFunction_ne_zero hk c ε r δ hδ0 hδr)
  let _ := hmani
  exact isManifoldOfHomeomorph (morseModelWithCornersHalfSpace m)
    (morseAttachedNaturalHomeo hk c ε r δ hε hδ0 hδr hr)

noncomputable def morseAttachedNaturalDiffeomorphRounded {m k : ℕ} (hk : k ≤ m + 1) (c ε r δ : ℝ)
    (hε : 0 ≤ ε) (hδ0 : 0 < δ) (hδr : δ < r ^ 2) (hr : r ≠ 0) :
    @Diffeomorph ℝ _ (MorseModel (m + 1)) _ _ (MorseModel (m + 1)) _ _
      (MorseHalfSpace m) _ (MorseHalfSpace m) _ (morseModelWithCornersHalfSpace m)
      (morseModelWithCornersHalfSpace m)
      (morseAttachedSpace hk c ε r δ hε hδ0 hδr hr) _ (morseAttachedNaturalChartedSpace hk c ε r δ hε hδ0 hδr hr)
      (morseHandleSublevel hk c ε r δ) _ (morseHandleSublevelChartedSpace hk c ε r δ hδ0 hδr)
      (⊤ : ℕ∞) := by
  classical
  let _ : ChartedSpace (MorseHalfSpace m) (morseAttachedSpace hk c ε r δ hε hδ0 hδr hr) :=
    morseAttachedNaturalChartedSpace hk c ε r δ hε hδ0 hδr hr
  let _ : ChartedSpace (MorseHalfSpace m) (morseHandleSublevel hk c ε r δ) :=
    morseHandleSublevelChartedSpace hk c ε r δ hδ0 hδr
  have hmani : @IsManifold ℝ _ (MorseModel (m + 1)) _ _ (MorseHalfSpace m) _
      (morseModelWithCornersHalfSpace m) (⊤ : ℕ∞)
      (morseHandleSublevel hk c ε r δ) _ _ :=
    sublevelIsManifold (m := m) (CellAttachment.modelAttachedFunction hk c ε r δ) c
      (CellAttachment.contDiff_modelAttachedFunction hk c ε r δ)
      (CellAttachment.fderiv_modelAttachedFunction_ne_zero hk c ε r δ hδ0 hδr)
  let _ := hmani
  let H : morseAttachedSpace hk c ε r δ hε hδ0 hδr hr ≃ₜ morseHandleSublevel hk c ε r δ :=
    morseAttachedNaturalHomeo hk c ε r δ hε hδ0 hδr hr
  have hH : ContMDiff (morseModelWithCornersHalfSpace m) (morseModelWithCornersHalfSpace m) (⊤ : ℕ∞)
      (fun z : morseAttachedSpace hk c ε r δ hε hδ0 hδr hr => H z) :=
    contMDiff_homeomorph_of_chartedSpaceOfHomeomorph H (morseModelWithCornersHalfSpace m) (⊤ : ℕ∞)
  have hHs : ContMDiff (morseModelWithCornersHalfSpace m) (morseModelWithCornersHalfSpace m) (⊤ : ℕ∞)
      (fun r : morseHandleSublevel hk c ε r δ => H.symm r) :=
    contMDiff_homeomorph_symm_of_chartedSpaceOfHomeomorph H (morseModelWithCornersHalfSpace m) (⊤ : ℕ∞)
  exact
    { toEquiv := H.toEquiv
      contMDiff_toFun := hH
      contMDiff_invFun := hHs }

theorem contMDiff_morseAttachedLower {m k : ℕ} (hk : k ≤ m + 1) (c ε r δ : ℝ)
    (hε : 0 ≤ ε) (hδ0 : 0 < δ) (hδr : δ < r ^ 2) (hr : r ≠ 0) :
    @ContMDiff ℝ _ (MorseModel (m + 1)) _ _ (MorseHalfSpace m) _
      (morseModelWithCornersHalfSpace m) (morseHandleSublevel hk c ε r δ) _
      (morseHandleSublevelChartedSpace hk c ε r δ hδ0 hδr)
      (MorseModel (m + 1)) _ _ (MorseHalfSpace m) _
      (morseModelWithCornersHalfSpace m)
      (morseAttachedSpace hk c ε r δ hε hδ0 hδr hr) _
      (morseAttachedNaturalChartedSpace hk c ε r δ hε hδ0 hδr hr)
      (⊤ : ℕ∞)
      (DifferentialGeometry.Topology.adjunctionLower
        (i := fun a : morseLowerSublevel hk c ε => a)
        (morseHandleGlueMap hk c ε r δ hε hδ0 hδr hr)) := by
  classical
  let _ : ChartedSpace (MorseHalfSpace m) (morseHandleSublevel hk c ε r δ) :=
    morseHandleSublevelChartedSpace hk c ε r δ hδ0 hδr
  let _ : ChartedSpace (MorseHalfSpace m) (morseAttachedSpace hk c ε r δ hε hδ0 hδr hr) :=
    morseAttachedNaturalChartedSpace hk c ε r δ hε hδ0 hδr hr
  have hmani : @IsManifold ℝ _ (MorseModel (m + 1)) _ _ (MorseHalfSpace m) _
      (morseModelWithCornersHalfSpace m) (⊤ : ℕ∞)
      (morseHandleSublevel hk c ε r δ) _ _ :=
    sublevelIsManifold (m := m) (CellAttachment.modelAttachedFunction hk c ε r δ) c
      (CellAttachment.contDiff_modelAttachedFunction hk c ε r δ)
      (CellAttachment.fderiv_modelAttachedFunction_ne_zero hk c ε r δ hδ0 hδr)
  let _ := hmani
  exact (morseAttachedNaturalDiffeomorphRounded hk c ε r δ hε hδ0 hδr hr).contMDiff_invFun

theorem contMDiff_morseHandleGlueMap {m k : ℕ} (hk : k ≤ m + 1) (c ε r δ : ℝ)
    (hε : 0 < ε) (hδ0 : 0 < δ) (hδr : δ < r ^ 2) (hr : r ≠ 0) :
    @ContMDiff ℝ _ (MorseModel (m + 1)) _ _ (MorseHalfSpace m) _
      (morseModelWithCornersHalfSpace m) (morseLowerSublevel hk c ε) _
      (morseLowerChartedSpace hk c ε hε)
      (MorseModel (m + 1)) _ _ (MorseHalfSpace m) _
      (morseModelWithCornersHalfSpace m)
      (morseHandleSublevel hk c ε r δ) _ (morseHandleSublevelChartedSpace hk c ε r δ hδ0 hδr)
      (⊤ : ℕ∞)
      (morseHandleGlueMap hk c ε r δ (le_of_lt hε) hδ0 hδr hr) := by
  classical
  let _ : ChartedSpace (MorseHalfSpace m) (morseLowerSublevel hk c ε) :=
    morseLowerChartedSpace hk c ε hε
  let _ : ChartedSpace (MorseHalfSpace m) (morseUpperSublevel hk c r) :=
    morseUpperChartedSpace hk c r hr
  let _ : ChartedSpace (MorseHalfSpace m) (morseHandleSublevel hk c ε r δ) :=
    morseHandleSublevelChartedSpace hk c ε r δ hδ0 hδr
  have hinc : ContMDiff (morseModelWithCornersHalfSpace m)
      (morseModelWithCornersHalfSpace m) (⊤ : ℕ∞)
      (fun a : morseLowerSublevel hk c ε =>
        (⟨a.1, morseLowerSublevel_mem_upper hk c ε r (le_of_lt hε) a⟩ : morseUpperSublevel hk c r)) :=
    contMDiff_sublevelInclusion (m := m) (CellAttachment.morseNormalForm hk c)
      (c - ε) (c + r ^ 2 / 2)
      (by
        have hr2 : 0 ≤ r ^ 2 := sq_nonneg r
        nlinarith only [hε, hr2])
      (CellAttachment.contDiff_morseNormalForm hk c)
      (fun y hy => CellAttachment.fderiv_morseNormalForm_ne_zero_lower hk c ε hε y hy)
      (fun y hy => CellAttachment.fderiv_morseNormalForm_ne_zero hk c (r ^ 2 / 2) (by positivity) y hy)
      (hcs₁ := morseLowerChartedSpace hk c ε hε) (hcs₂ := morseUpperChartedSpace hk c r hr)
  have hstretch : ContMDiff (morseModelWithCornersHalfSpace m)
      (morseModelWithCornersHalfSpace m) (⊤ : ℕ∞)
      (fun y : morseUpperSublevel hk c r =>
        (⟨CellAttachment.modelAttachedStretch hk ε r δ y.1, by
          change CellAttachment.modelAttachedFunction hk c ε r δ
            (CellAttachment.modelAttachedStretch hk ε r δ y.1) ≤ c
          exact (CellAttachment.modelAttachedRegion_iff_sublevel hk c ε r δ
            (CellAttachment.modelAttachedStretch hk ε r δ y.1)).mp
            ((CellAttachment.modelAttachedStretch_equiv hk c ε r δ hδ0 hδr hr).1 y.1 y.2)⟩ :
          morseHandleSublevel hk c ε r δ)) :=
    contMDiff_modelAttachedStretch_sublevel (hk := hk) (c := c) (ε := ε) (r := r) (δ := δ)
      (hδ0 := hδ0) (hδr := hδr) (hr := hr)
  refine (hstretch.comp hinc).congr ?_
  intro a
  apply Subtype.ext
  rfl

theorem contMDiff_morseAttachedCell {m k : ℕ} (hk : k ≤ m + 1) (c ε r δ : ℝ)
    (hε : 0 < ε) (hδ0 : 0 < δ) (hδr : δ < r ^ 2) (hr : r ≠ 0) :
    @ContMDiff ℝ _ (MorseModel (m + 1)) _ _ (MorseHalfSpace m) _
      (morseModelWithCornersHalfSpace m) (morseLowerSublevel hk c ε) _
      (morseLowerChartedSpace hk c ε hε)
      (MorseModel (m + 1)) _ _ (MorseHalfSpace m) _
      (morseModelWithCornersHalfSpace m)
      (morseAttachedSpace hk c ε r δ (le_of_lt hε) hδ0 hδr hr) _
      (morseAttachedNaturalChartedSpace hk c ε r δ (le_of_lt hε) hδ0 hδr hr)
      (⊤ : ℕ∞)
      (fun a => DifferentialGeometry.Topology.adjunctionCell
        (i := fun a : morseLowerSublevel hk c ε => a)
        (morseHandleGlueMap hk c ε r δ (le_of_lt hε) hδ0 hδr hr) a) := by
  classical
  let _ : ChartedSpace (MorseHalfSpace m) (morseLowerSublevel hk c ε) :=
    morseLowerChartedSpace hk c ε hε
  let _ : ChartedSpace (MorseHalfSpace m) (morseHandleSublevel hk c ε r δ) :=
    morseHandleSublevelChartedSpace hk c ε r δ hδ0 hδr
  let _ : ChartedSpace (MorseHalfSpace m) (morseAttachedSpace hk c ε r δ (le_of_lt hε) hδ0 hδr hr) :=
    morseAttachedNaturalChartedSpace hk c ε r δ (le_of_lt hε) hδ0 hδr hr
  have hglue : ContMDiff (morseModelWithCornersHalfSpace m)
      (morseModelWithCornersHalfSpace m) (⊤ : ℕ∞)
      (fun a : morseLowerSublevel hk c ε =>
        morseHandleGlueMap hk c ε r δ (le_of_lt hε) hδ0 hδr hr a) :=
    contMDiff_morseHandleGlueMap hk c ε r δ hε hδ0 hδr hr
  have hlower : ContMDiff (morseModelWithCornersHalfSpace m)
      (morseModelWithCornersHalfSpace m) (⊤ : ℕ∞)
      (fun b : morseHandleSublevel hk c ε r δ =>
        DifferentialGeometry.Topology.adjunctionLower
          (i := fun a : morseLowerSublevel hk c ε => a)
          (morseHandleGlueMap hk c ε r δ (le_of_lt hε) hδ0 hδr hr) b) :=
    contMDiff_morseAttachedLower hk c ε r δ (le_of_lt hε) hδ0 hδr hr
  refine (hlower.comp hglue).congr ?_
  intro a
  exact (DifferentialGeometry.Topology.adjunction_coherence
    (i := fun a : morseLowerSublevel hk c ε => a)
    (morseHandleGlueMap hk c ε r δ (le_of_lt hε) hδ0 hδr hr) a)

theorem contMDiff_morseLowerInclusion {m k : ℕ} (hk : k ≤ m + 1) (c ε r δ : ℝ)
    (hε : 0 < ε) (hδ0 : 0 < δ) (hδr : δ < r ^ 2) (hr : r ≠ 0) :
    @ContMDiff ℝ _ (MorseModel (m + 1)) _ _ (MorseHalfSpace m) _
      (morseModelWithCornersHalfSpace m) (morseLowerSublevel hk c ε) _
      (morseLowerChartedSpace hk c ε hε)
      (MorseModel (m + 1)) _ _ (MorseHalfSpace m) _
      (morseModelWithCornersHalfSpace m)
      (morseAttachedSpace hk c ε r δ (le_of_lt hε) hδ0 hδr hr) _
      (morseAttachedChartedSpace hk c ε r δ (le_of_lt hε) hδ0 hδr hr)
      (⊤ : ℕ∞)
      (fun a => DifferentialGeometry.Topology.adjunctionCell
        (i := fun a : morseLowerSublevel hk c ε => a)
        (morseHandleGlueMap hk c ε r δ (le_of_lt hε) hδ0 hδr hr) a) := by
  classical
  let _ : ChartedSpace (MorseHalfSpace m) (morseLowerSublevel hk c ε) :=
    morseLowerChartedSpace hk c ε hε
  let _ : ChartedSpace (MorseHalfSpace m) (morseUpperSublevel hk c r) :=
    morseUpperChartedSpace hk c r hr
  let _ : ChartedSpace (MorseHalfSpace m)
      (morseAttachedSpace hk c ε r δ (le_of_lt hε) hδ0 hδr hr) :=
    morseAttachedChartedSpace hk c ε r δ (le_of_lt hε) hδ0 hδr hr
  let _ : IsManifold (morseModelWithCornersHalfSpace m) (⊤ : ℕ∞) (morseUpperSublevel hk c r) :=
    morseUpperIsManifold hk c r hr
  have hinc : ContMDiff (morseModelWithCornersHalfSpace m)
      (morseModelWithCornersHalfSpace m) (⊤ : ℕ∞)
      (fun a : morseLowerSublevel hk c ε =>
        (⟨a.1, morseLowerSublevel_mem_upper hk c ε r (le_of_lt hε) a⟩ :
          morseUpperSublevel hk c r)) :=
    contMDiff_sublevelInclusion (m := m) (CellAttachment.morseNormalForm hk c)
      (c - ε) (c + r ^ 2 / 2)
      (by
        have hr2 : 0 ≤ r ^ 2 := sq_nonneg r
        nlinarith only [hε, hr2])
      (CellAttachment.contDiff_morseNormalForm hk c)
      (fun y hy => CellAttachment.fderiv_morseNormalForm_ne_zero_lower hk c ε hε y hy)
      (fun y hy => CellAttachment.fderiv_morseNormalForm_ne_zero hk c (r ^ 2 / 2) (by positivity) y hy)
      (hcs₁ := morseLowerChartedSpace hk c ε hε) (hcs₂ := morseUpperChartedSpace hk c r hr)
  have hsymm : ContMDiff (morseModelWithCornersHalfSpace m)
      (morseModelWithCornersHalfSpace m) (⊤ : ℕ∞)
      ((morseAttachedHomeoUpper hk c ε r δ (le_of_lt hε) hδ0 hδr hr).symm) :=
    by
      let _ : ChartedSpace (MorseHalfSpace m)
          (SublevelSpace (CellAttachment.modelAttachedFunction hk c ε r δ) c) :=
        sublevelChartedSpace (m := m) (CellAttachment.modelAttachedFunction hk c ε r δ) c
          (CellAttachment.contDiff_modelAttachedFunction hk c ε r δ)
          (CellAttachment.fderiv_modelAttachedFunction_ne_zero hk c ε r δ hδ0 hδr)
      have hmani : @IsManifold ℝ _ (MorseModel (m + 1)) _ _ (MorseHalfSpace m) _
          (morseModelWithCornersHalfSpace m) (⊤ : ℕ∞)
          (SublevelSpace (CellAttachment.modelAttachedFunction hk c ε r δ) c) _ _ :=
        sublevelIsManifold (m := m) (CellAttachment.modelAttachedFunction hk c ε r δ) c
          (CellAttachment.contDiff_modelAttachedFunction hk c ε r δ)
          (CellAttachment.fderiv_modelAttachedFunction_ne_zero hk c ε r δ hδ0 hδr)
      let _ := hmani
      let H : morseAttachedSpace hk c ε r δ (le_of_lt hε) hδ0 hδr hr ≃ₜ
          SublevelSpace (CellAttachment.modelAttachedFunction hk c ε r δ) c :=
        morseAttachedHomeoRounded hk c ε r δ (le_of_lt hε) hδ0 hδr hr
      have hHs : ContMDiff (morseModelWithCornersHalfSpace m)
          (morseModelWithCornersHalfSpace m) (⊤ : ℕ∞)
          (fun r : SublevelSpace (CellAttachment.modelAttachedFunction hk c ε r δ) c => H.symm r) :=
        contMDiff_homeomorph_symm_of_chartedSpaceOfHomeomorph H
          (morseModelWithCornersHalfSpace m) (⊤ : ℕ∞)
      let D0 : SublevelSpace (CellAttachment.morseNormalForm hk c) (c + r ^ 2 / 2) ≃ₘ⟮
          morseModelWithCornersHalfSpace m, morseModelWithCornersHalfSpace m⟯
          SublevelSpace (CellAttachment.modelAttachedFunction hk c ε r δ) c :=
        modelAttachedSublevelDiffeomorph hk c ε r δ hδ0 hδr hr
      have hD0 : ContMDiff (morseModelWithCornersHalfSpace m)
          (morseModelWithCornersHalfSpace m) (⊤ : ℕ∞)
          (fun y : morseUpperSublevel hk c r => D0 y) :=
        D0.contMDiff_toFun
      have hcomp' : ContMDiff (morseModelWithCornersHalfSpace m)
          (morseModelWithCornersHalfSpace m) (⊤ : ℕ∞)
          (fun y : morseUpperSublevel hk c r => H.symm (D0 y)) :=
        hHs.comp hD0
      refine hcomp'.congr ?_
      intro y
      have hrel : H.symm (D0 y) = (morseAttachedHomeoUpper hk c ε r δ (le_of_lt hε) hδ0 hδr hr).symm y := by
        dsimp [H]
        have hz : D0.toHomeomorph.symm (D0 y) = y := by
          change D0.toEquiv.symm (D0.toEquiv y) = y
          exact D0.toEquiv.symm_apply_apply y
        change (morseAttachedHomeoUpper hk c ε r δ (le_of_lt hε) hδ0 hδr hr).symm
          (D0.toHomeomorph.symm (D0 y)) = (morseAttachedHomeoUpper hk c ε r δ (le_of_lt hε) hδ0 hδr hr).symm y
        rw [hz]
      exact hrel.symm
  have hcomp : ContMDiff (morseModelWithCornersHalfSpace m)
      (morseModelWithCornersHalfSpace m) (⊤ : ℕ∞)
      (fun a : morseLowerSublevel hk c ε =>
        (morseAttachedHomeoUpper hk c ε r δ (le_of_lt hε) hδ0 hδr hr).symm
          (⟨a.1, morseLowerSublevel_mem_upper hk c ε r (le_of_lt hε) a⟩ :
            morseUpperSublevel hk c r)) :=
    hsymm.comp hinc
  refine hcomp.congr ?_
  intro a
  apply Quot.sound
  refine ⟨a, Or.inl ?_⟩
  constructor <;> rfl

noncomputable def morseAttachedDiffeomorphUpper {m k : ℕ} (hk : k ≤ m + 1) (c ε r δ : ℝ)
    (hε : 0 ≤ ε) (hδ0 : 0 < δ) (hδr : δ < r ^ 2) (hr : r ≠ 0) :
    @Diffeomorph ℝ _ (MorseModel (m + 1)) _ _ (MorseModel (m + 1)) _ _
      (MorseHalfSpace m) _ (MorseHalfSpace m) _ (morseModelWithCornersHalfSpace m)
      (morseModelWithCornersHalfSpace m)
      (morseAttachedSpace hk c ε r δ hε hδ0 hδr hr) _
      (morseAttachedChartedSpace hk c ε r δ hε hδ0 hδr hr)
      (morseUpperSublevel hk c r) _ (morseUpperChartedSpace hk c r hr)
      (⊤ : ℕ∞) :=
  morseAttachedDiffeomorphUpperNatural hk c ε r δ hε hδ0 hδr hr

noncomputable def morseAttachedDiffeomorphModifiedSublevel {m k : ℕ} (hk : k ≤ m + 1)
    (c ε r δ : ℝ) (hε : 0 < ε) (hδ : 0 < δ) (hδr : δ < r ^ 2) (hr : r ≠ 0) :
    @Diffeomorph ℝ _ (MorseModel (m + 1)) _ _ (MorseModel (m + 1)) _ _
      (MorseHalfSpace m) _ (MorseHalfSpace m) _ (morseModelWithCornersHalfSpace m)
      (morseModelWithCornersHalfSpace m)
      (morseAttachedSpace hk c ε r δ (le_of_lt hε) hδ hδr hr) _
      (morseAttachedChartedSpace hk c ε r δ (le_of_lt hε) hδ hδr hr)
      (SublevelSpace (CellAttachment.modifiedNormalForm hk c ε δ) (c - ε)) _
      (sublevelChartedSpace (m := m) (CellAttachment.modifiedNormalForm hk c ε δ) (c - ε)
        (CellAttachment.contDiff_modifiedNormalForm hk c ε δ hδ)
        (fun y hy => CellAttachment.modifiedNormalForm_no_critical_point_in_strip hk c ε δ hε hδ
          ⟨le_of_eq hy.symm, by linarith⟩))
      (⊤ : ℕ∞) := by
  classical
  let _ : ChartedSpace (MorseHalfSpace m) (morseAttachedSpace hk c ε r δ (le_of_lt hε) hδ hδr hr) :=
    morseAttachedChartedSpace hk c ε r δ (le_of_lt hε) hδ hδr hr
  let _ : ChartedSpace (MorseHalfSpace m) (morseUpperSublevel hk c r) :=
    morseUpperChartedSpace hk c r hr
  let _ : ChartedSpace (MorseHalfSpace m)
      (SublevelSpace (CellAttachment.modifiedNormalForm hk c ε δ) (c - ε)) :=
    sublevelChartedSpace (m := m) (CellAttachment.modifiedNormalForm hk c ε δ) (c - ε)
      (CellAttachment.contDiff_modifiedNormalForm hk c ε δ hδ)
      (fun y hy => CellAttachment.modifiedNormalForm_no_critical_point_in_strip hk c ε δ hε hδ
        ⟨le_of_eq hy.symm, by linarith⟩)
  exact Diffeomorph.trans
    (morseAttachedDiffeomorphUpper hk c ε r δ (le_of_lt hε) hδ hδr hr)
    (CellAttachment.modelModifiedSublevelDiffeomorph hk c ε r δ hε hδ hr).symm

noncomputable def morseHandleEmbeddingAttached {m k : ℕ} (hk : k ≤ m + 1) (c ε r δ : ℝ)
    (hε : 0 ≤ ε) (hδ0 : 0 < δ) (hδr : δ < r ^ 2) (hr : r ≠ 0) :
    StandardHandle k (m + 1 - k) → morseAttachedSpace hk c ε r δ hε hδ0 hδr hr :=
  fun p => DifferentialGeometry.Topology.adjunctionLower
    (morseHandleGlueMap hk c ε r δ hε hδ0 hδr hr)
    ⟨CellAttachment.modelAttachedStretch hk ε r δ (CellAttachment.modelHandleMap hk ε r p),
      morseUpperSublevel_mem_stretch_handle hk c ε r δ hδ0 hδr hr
        ⟨CellAttachment.modelHandleMap hk ε r p,
          CellAttachment.modelHandleMap_mem_upper hk c ε r hε p⟩⟩

theorem morseAttachedToUpper_handleEmbedding {m k : ℕ} (hk : k ≤ m + 1) (c ε r δ : ℝ)
    (hε : 0 ≤ ε) (hδ0 : 0 < δ) (hδr : δ < r ^ 2) (hr : r ≠ 0)
    (p : StandardHandle k (m + 1 - k)) :
    morseAttachedToUpper hk c ε r δ hε hδ0 hδr hr
      (morseHandleEmbeddingAttached hk c ε r δ hε hδ0 hδr hr p) =
      (⟨CellAttachment.modelHandleMap hk ε r p,
        CellAttachment.modelHandleMap_mem_upper hk c ε r hε p⟩ : morseUpperSublevel hk c r) := by
  dsimp [morseHandleEmbeddingAttached]
  rw [morseAttachedToUpper_handle hk c ε r δ hε hδ0 hδr hr]
  apply Subtype.ext
  exact CellAttachment.modelAttachedUnstretch_stretch hk ε r δ hδ0 hδr hr
    (CellAttachment.modelHandleMap hk ε r p)

theorem sq_sqrt_two_mul (ε : ℝ) (hε : 0 ≤ ε) : (Real.sqrt (2 * ε)) ^ 2 = 2 * ε := by
  rw [Real.sq_sqrt (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hε)]

theorem morseAttachedHomotopyEquivCellAdjunction {m k : ℕ} (hk : k ≤ m + 1) (c ε δ : ℝ)
    (hε : 0 < ε) (hδ0 : 0 < δ) (hδr : δ < 2 * ε) :
    Nonempty (ContinuousMap.HomotopyEquiv
      (morseAttachedSpace hk c ε (Real.sqrt (2 * ε)) δ (le_of_lt hε) hδ0
        ((sq_sqrt_two_mul ε (le_of_lt hε)).symm ▸ hδr)
        (ne_of_gt (Real.sqrt_pos.2 (mul_pos zero_lt_two hε))))
      (CellAdjunctionSpace k (CellAttachment.attachMap hk c ε (le_of_lt hε)))) := by
  let r : ℝ := Real.sqrt (2 * ε)
  let hr : r ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (mul_pos zero_lt_two hε))
  have hr₀sq : r ^ 2 = 2 * ε := by
    dsimp [r]
    rw [Real.sq_sqrt (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (le_of_lt hε))]
  have hδr' : δ < r ^ 2 := by
    rw [hr₀sq]
    exact hδr
  let hUpper : morseUpperSublevel hk c r ≃ₜ upperSublevel hk c ε :=
    subtypeSetHomeomorph (by
      have hlevel : c + r ^ 2 / 2 = c + ε := by
        rw [hr₀sq]
        ring
      exact congrArg (sublevel (CellAttachment.morseNormalForm hk c)) hlevel)
  refine ⟨(morseAttachedHomeoUpper hk c ε r δ (le_of_lt hε) hδ0 hδr' hr).toHomotopyEquiv.trans ?_⟩
  exact (hUpper.toHomotopyEquiv.trans (CellAttachment.cellAttachmentModel hk c ε hε))

noncomputable def morseAttachedNaturalDiffeomorphUpper {m k : ℕ} (hk : k ≤ m + 1) (c ε r δ : ℝ)
    (hε : 0 ≤ ε) (hδ0 : 0 < δ) (hδr : δ < r ^ 2) (hr : r ≠ 0) :
    @Diffeomorph ℝ _ (MorseModel (m + 1)) _ _ (MorseModel (m + 1)) _ _
      (MorseHalfSpace m) _ (MorseHalfSpace m) _ (morseModelWithCornersHalfSpace m)
      (morseModelWithCornersHalfSpace m)
      (morseAttachedSpace hk c ε r δ hε hδ0 hδr hr) _ (morseAttachedNaturalChartedSpace hk c ε r δ hε hδ0 hδr hr)
      (morseUpperSublevel hk c r) _ (morseUpperChartedSpace hk c r hr)
      (⊤ : ℕ∞) := by
  classical
  let _ : ChartedSpace (MorseHalfSpace m) (morseAttachedSpace hk c ε r δ hε hδ0 hδr hr) :=
    morseAttachedNaturalChartedSpace hk c ε r δ hε hδ0 hδr hr
  let _ : ChartedSpace (MorseHalfSpace m) (morseHandleSublevel hk c ε r δ) :=
    morseHandleSublevelChartedSpace hk c ε r δ hδ0 hδr
  let _ : ChartedSpace (MorseHalfSpace m) (morseUpperSublevel hk c r) :=
    morseUpperChartedSpace hk c r hr
  exact (morseAttachedNaturalDiffeomorphRounded hk c ε r δ hε hδ0 hδr hr).trans
    (modelAttachedSublevelDiffeomorph hk c ε r δ hδ0 hδr hr).symm

theorem morseAttachedNaturalDiffeomorphUpper_lower {m k : ℕ} (hk : k ≤ m + 1) (c ε r δ : ℝ)
    (hε : 0 ≤ ε) (hδ0 : 0 < δ) (hδr : δ < r ^ 2) (hr : r ≠ 0) (a : morseLowerSublevel hk c ε) :
    CellAttachment.modelAttachedUnstretch hk ε r δ
      (morseAttachedNaturalDiffeomorphRounded hk c ε r δ hε hδ0 hδr hr
        (DifferentialGeometry.Topology.adjunctionCell
          (i := fun a : morseLowerSublevel hk c ε => a)
          (morseHandleGlueMap hk c ε r δ hε hδ0 hδr hr) a)).1 = a.1 := by
  classical
  let _ : ChartedSpace (MorseHalfSpace m) (morseAttachedSpace hk c ε r δ hε hδ0 hδr hr) :=
    morseAttachedNaturalChartedSpace hk c ε r δ hε hδ0 hδr hr
  let _ : ChartedSpace (MorseHalfSpace m) (morseHandleSublevel hk c ε r δ) :=
    morseHandleSublevelChartedSpace hk c ε r δ hδ0 hδr
  let _ : ChartedSpace (MorseHalfSpace m) (morseUpperSublevel hk c r) :=
    morseUpperChartedSpace hk c r hr
  have hmaniH : @IsManifold ℝ _ (MorseModel (m + 1)) _ _ (MorseHalfSpace m) _
      (morseModelWithCornersHalfSpace m) (⊤ : ℕ∞)
      (morseHandleSublevel hk c ε r δ) _ _ :=
    sublevelIsManifold (m := m) (CellAttachment.modelAttachedFunction hk c ε r δ) c
      (CellAttachment.contDiff_modelAttachedFunction hk c ε r δ)
      (CellAttachment.fderiv_modelAttachedFunction_ne_zero hk c ε r δ hδ0 hδr)
  let _ := hmaniH
  dsimp [morseAttachedNaturalDiffeomorphRounded, morseAttachedNaturalHomeo]
  change CellAttachment.modelAttachedUnstretch hk ε r δ
    ((morseAttachedLowerHomeo hk c ε r δ hε hδ0 hδr hr).symm
      (DifferentialGeometry.Topology.adjunctionCell
        (i := fun a : morseLowerSublevel hk c ε => a)
        (morseHandleGlueMap hk c ε r δ hε hδ0 hδr hr) a)).1 = a.1
  rw [morseAttachedLowerHomeo_cell hk c ε r δ hε hδ0 hδr hr a]
  exact CellAttachment.modelAttachedUnstretch_stretch hk ε r δ hδ0 hδr hr a.1

theorem morseAttachedNaturalDiffeomorphUpper_handle {m k : ℕ} (hk : k ≤ m + 1) (c ε r δ : ℝ)
    (hε : 0 ≤ ε) (hδ0 : 0 < δ) (hδr : δ < r ^ 2) (hr : r ≠ 0) (p : StandardHandle k (m + 1 - k)) :
    CellAttachment.modelAttachedUnstretch hk ε r δ
      (morseAttachedNaturalDiffeomorphRounded hk c ε r δ hε hδ0 hδr hr
        (morseHandleEmbeddingAttached hk c ε r δ hε hδ0 hδr hr p)).1 =
    CellAttachment.modelHandleMap hk ε r p := by
  classical
  let _ : ChartedSpace (MorseHalfSpace m) (morseAttachedSpace hk c ε r δ hε hδ0 hδr hr) :=
    morseAttachedNaturalChartedSpace hk c ε r δ hε hδ0 hδr hr
  let _ : ChartedSpace (MorseHalfSpace m) (morseHandleSublevel hk c ε r δ) :=
    morseHandleSublevelChartedSpace hk c ε r δ hδ0 hδr
  let _ : ChartedSpace (MorseHalfSpace m) (morseUpperSublevel hk c r) :=
    morseUpperChartedSpace hk c r hr
  have hmaniH : @IsManifold ℝ _ (MorseModel (m + 1)) _ _ (MorseHalfSpace m) _
      (morseModelWithCornersHalfSpace m) (⊤ : ℕ∞)
      (morseHandleSublevel hk c ε r δ) _ _ :=
    sublevelIsManifold (m := m) (CellAttachment.modelAttachedFunction hk c ε r δ) c
      (CellAttachment.contDiff_modelAttachedFunction hk c ε r δ)
      (CellAttachment.fderiv_modelAttachedFunction_ne_zero hk c ε r δ hδ0 hδr)
  let _ := hmaniH
  let b : morseHandleSublevel hk c ε r δ :=
    ⟨CellAttachment.modelAttachedStretch hk ε r δ (CellAttachment.modelHandleMap hk ε r p),
      morseUpperSublevel_mem_stretch_handle hk c ε r δ hδ0 hδr hr
        ⟨CellAttachment.modelHandleMap hk ε r p,
          CellAttachment.modelHandleMap_mem_upper hk c ε r hε p⟩⟩
  dsimp [morseHandleEmbeddingAttached, morseAttachedNaturalDiffeomorphRounded, morseAttachedNaturalHomeo, b]
  change CellAttachment.modelAttachedUnstretch hk ε r δ
    ((morseAttachedLowerHomeo hk c ε r δ hε hδ0 hδr hr).symm
      (morseAttachedLowerHomeo hk c ε r δ hε hδ0 hδr hr b)).1 =
    CellAttachment.modelHandleMap hk ε r p
  have hleft : (morseAttachedLowerHomeo hk c ε r δ hε hδ0 hδr hr).symm
      ((morseAttachedLowerHomeo hk c ε r δ hε hδ0 hδr hr) b) = b :=
    (morseAttachedLowerHomeo hk c ε r δ hε hδ0 hδr hr).left_inv b
  simpa [hleft] using (CellAttachment.modelAttachedUnstretch_stretch hk ε r δ hδ0 hδr hr
    (CellAttachment.modelHandleMap hk ε r p))

def morseAttachedDiffeomorphRelative {m k : ℕ} (hk : k ≤ m + 1) (c ε r δ : ℝ)
    (hε : 0 ≤ ε) (hδ0 : 0 < δ) (hδr : δ < r ^ 2) (hr : r ≠ 0)
    (hcs₁ : ChartedSpace (MorseHalfSpace m) (morseAttachedSpace hk c ε r δ hε hδ0 hδr hr) :=
      morseAttachedChartedSpace hk c ε r δ hε hδ0 hδr hr)
    (hcs₂ : ChartedSpace (MorseHalfSpace m) (morseUpperSublevel hk c r) :=
      morseUpperChartedSpace hk c r hr)
    (Ψ : @Diffeomorph ℝ _ (MorseModel (m + 1)) _ _ (MorseModel (m + 1)) _ _
      (MorseHalfSpace m) _ (MorseHalfSpace m) _ (morseModelWithCornersHalfSpace m)
      (morseModelWithCornersHalfSpace m)
      (morseAttachedSpace hk c ε r δ hε hδ0 hδr hr) _ hcs₁
      (morseUpperSublevel hk c r) _ hcs₂ (⊤ : ℕ∞)) : Prop := by
  let _ : ChartedSpace (MorseHalfSpace m) (morseAttachedSpace hk c ε r δ hε hδ0 hδr hr) := hcs₁
  let _ : ChartedSpace (MorseHalfSpace m) (morseUpperSublevel hk c r) := hcs₂
  exact
    (∀ a : morseLowerSublevel hk c ε,
      Ψ.toEquiv (DifferentialGeometry.Topology.adjunctionCell
        (i := fun a : morseLowerSublevel hk c ε => a)
        (morseHandleGlueMap hk c ε r δ hε hδ0 hδr hr) a) =
      (⟨a.1, morseLowerSublevel_mem_upper hk c ε r hε a⟩ : morseUpperSublevel hk c r)) ∧
    (∀ p : StandardHandle k (m + 1 - k),
      Ψ.toEquiv (morseHandleEmbeddingAttached hk c ε r δ hε hδ0 hδr hr p) =
      (⟨CellAttachment.modelHandleMap hk ε r p,
        CellAttachment.modelHandleMap_mem_upper hk c ε r hε p⟩ :
        morseUpperSublevel hk c r))

theorem morseAttachedNaturalDiffeomorphRelative {m k : ℕ} (hk : k ≤ m + 1) (c ε r δ : ℝ)
    (hε : 0 ≤ ε) (hδ0 : 0 < δ) (hδr : δ < r ^ 2) (hr : r ≠ 0) :
    morseAttachedDiffeomorphRelative hk c ε r δ hε hδ0 hδr hr
      (hcs₁ := morseAttachedNaturalChartedSpace hk c ε r δ hε hδ0 hδr hr)
      (hcs₂ := morseUpperChartedSpace hk c r hr)
      (Ψ := morseAttachedNaturalDiffeomorphUpper hk c ε r δ hε hδ0 hδr hr) := by
  dsimp [morseAttachedDiffeomorphRelative]
  constructor
  · intro a
    apply Subtype.ext
    dsimp [morseAttachedNaturalDiffeomorphUpper]
    exact morseAttachedNaturalDiffeomorphUpper_lower hk c ε r δ hε hδ0 hδr hr a
  · intro p
    apply Subtype.ext
    dsimp [morseAttachedNaturalDiffeomorphUpper]
    exact morseAttachedNaturalDiffeomorphUpper_handle hk c ε r δ hε hδ0 hδr hr p

theorem morseHandleEmbeddingAttached_attaching {m k : ℕ} (hk : k ≤ m + 1) (c ε r δ : ℝ)
    (hε : 0 ≤ ε) (hδ0 : 0 < δ) (hδr : δ < r ^ 2) (hr : r ≠ 0)
    (p : AttachingRegion k (m + 1 - k)) :
    morseHandleEmbeddingAttached hk c ε r δ hε hδ0 hδr hr
        (attachingInclusion k (m + 1 - k) p) =
      DifferentialGeometry.Topology.adjunctionCell
        (i := fun a : morseLowerSublevel hk c ε => a)
        (morseHandleGlueMap hk c ε r δ hε hδ0 hδr hr)
        ⟨CellAttachment.modelHandleMap hk ε r (attachingInclusion k (m + 1 - k) p),
          by
            change CellAttachment.morseNormalForm hk c
              (CellAttachment.modelHandleMap hk ε r (cellBoundaryInclusion k p.1, p.2)) ≤ c - ε
            rw [CellAttachment.modelHandleMap_f_boundary hk c ε r hε p.1 p.2]⟩ := by
  dsimp [morseHandleEmbeddingAttached]
  apply Quot.sound
  refine ⟨(⟨CellAttachment.modelHandleMap hk ε r (attachingInclusion k (m + 1 - k) p), by
    change CellAttachment.morseNormalForm hk c
      (CellAttachment.modelHandleMap hk ε r (cellBoundaryInclusion k p.1, p.2)) ≤ c - ε
    rw [CellAttachment.modelHandleMap_f_boundary hk c ε r hε p.1 p.2]⟩ :
      morseLowerSublevel hk c ε), Or.inr ?_⟩
  constructor <;> rfl

theorem morse_smooth_handle_attachment_cell {m k : ℕ} (hk : k ≤ m + 1) (c ε r : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
    (I : ModelWithCorners ℝ (MorseModel (m + 1)) H) [I.Boundaryless]
    [IsManifold I (↑(⊤ : ℕ∞) : WithTop ℕ∞) M] (f : M → ℝ)
    (data : MorseChart (m + 1) k hk c I f)
    (hε : 0 < ε) (hr : r ≠ 0) (hεr : Real.sqrt (2 * ε + 2 * r ^ 2) ≤ data.R)
    (hεr' : Real.sqrt (2 * ε + 2 * r ^ 2) < data.smoothRadius)
    (hf : ContMDiff I 𝓘(ℝ, ℝ) (↑(⊤ : ℕ∞) : WithTop ℕ∞) f)
    (hreg : ∀ x : M, f x = c - ε → ¬ IsCriticalPointAt I f x)
    [NeZero k] [NeZero (m + 1 - k)] :
    ∃ φ : AttachingRegion k (m + 1 - k) → LevelSetSpace f (c - ε),
      @ContMDiff ℝ _
        (EuclideanSpace ℝ (Fin (k - 1)) × EuclideanSpace ℝ (Fin ((m + 1 - k - 1) + 1))) _ _
        (ModelProd (EuclideanSpace ℝ (Fin (k - 1))) (EuclideanHalfSpace ((m + 1 - k - 1) + 1))) _
        ((𝓡 (k - 1)).prod (modelWithCornersEuclideanHalfSpace ((m + 1 - k - 1) + 1)))
        (AttachingRegion k (m + 1 - k)) _ (attachingRegionChartedSpace k (m + 1 - k))
        (MorseModel m) _ _ (MorseModel m) _
        (𝓘(ℝ, MorseModel m)) (LevelSetSpace f (c - ε)) _
        (manifoldLevelSetChartedSpace I f (c - ε) hf hreg)
        (⊤ : ℕ∞)
        φ ∧
      Topology.IsClosedEmbedding φ ∧
      ∀ p : AttachingRegion k (m + 1 - k),
        (φ p).1 = (cocoreAttachingEmbedding hk c ε r data hε hεr p).1 := by
  refine ⟨cocoreAttachingEmbedding hk c ε r data hε hεr, ?_, ?_, ?_⟩
  · exact contMDiff_cocoreAttachingEmbedding hk c ε r data hε hεr hεr' hf hreg
  · exact isClosedEmbedding_cocoreAttachingEmbedding hk c ε r data hε hr hεr hεr' hf hreg
  · intro p
    rfl

/-! ## The belt neighborhood -/

noncomputable def morseBeltLowerSet {m k : ℕ} (hk : k ≤ m + 1) (c ε : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f) : Set (SublevelSpace f (c - ε)) :=
  {x | x.1 ∈ data.χ '' {y : MorseModel (m + 1) | morseNorm (m + 1) y < data.R}}

noncomputable def morseBeltSumSet {m k : ℕ} (hk : k ≤ m + 1) (c ε : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f) :
    Set (StandardHandle k (m + 1 - k) ⊕ SublevelSpace f (c - ε)) :=
  (Sum.inl '' Set.univ : Set (StandardHandle k (m + 1 - k) ⊕ SublevelSpace f (c - ε))) ∪
    Sum.inr '' morseBeltLowerSet hk c ε data

noncomputable def morseBeltSet {m k : ℕ} (hk : k ≤ m + 1) (c ε r : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hε : 0 < ε) (hεr : Real.sqrt (2 * ε + 2 * r ^ 2) ≤ data.R) :
    Set (Handle.AdjunctionSpace k (m + 1 - k) (morseAttachingEmbedding hk c ε r data hε hεr)) :=
  (Handle.lower (morseAttachingEmbedding hk c ε r data hε hεr)) '' morseBeltLowerSet hk c ε data ∪
    (Handle.cell (morseAttachingEmbedding hk c ε r data hε hεr)) '' Set.univ

private theorem morseAttachingEmbedding_mem_lowerBelt {m k : ℕ} (hk : k ≤ m + 1) (c ε r : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hε : 0 < ε) (hεr' : Real.sqrt (2 * ε + 2 * r ^ 2) < data.R)
    (p : AttachingRegion k (m + 1 - k)) :
    morseAttachingEmbedding hk c ε r data hε (le_of_lt hεr') p ∈ morseBeltLowerSet hk c ε data := by
  dsimp [morseBeltLowerSet]
  refine ⟨cocoreModelPoint hk ε r p, ?_, ?_⟩
  · exact lt_of_le_of_lt (cocoreModelPoint_norm_le hk ε r (le_of_lt hε) p) hεr'
  · rfl

private theorem morseBeltLowerMap_mem {m k : ℕ} (hk : k ≤ m + 1) (c ε r : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hε : 0 < ε)
    (x : SublevelSpace f (c - ε)) (hx : x ∈ morseBeltLowerSet hk c ε data) :
    morseNormalForm hk c (data.χ.symm x.1) ≤ c + r ^ 2 / 2 := by
  rcases hx with ⟨y, hy, hxy⟩
  have hsrc : y ∈ data.χ.source := data.closedBall_subset_source y (le_of_lt hy)
  have hsymm : data.χ.symm x.1 = y := by
    rw [← hxy]
    exact data.χ.left_inv hsrc
  rw [hsymm]
  have hf : f (data.χ y) = morseNormalForm hk c y := data.normalForm_on y (le_of_lt hy)
  have hle : morseNormalForm hk c y ≤ c - ε := by
    rw [← hf]
    rw [hxy]
    exact x.2
  have hr2 : 0 ≤ r ^ 2 := sq_nonneg r
  nlinarith

theorem isOpen_morseBeltLowerSet {m k : ℕ} (hk : k ≤ m + 1) (c ε : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f) :
    IsOpen (morseBeltLowerSet hk c ε data) := by
  have hUopen : IsOpen (data.χ '' {y : MorseModel (m + 1) | morseNorm (m + 1) y < data.R}) :=
    isOpen_chiBallImage data.χ data.R (fun y hy => data.closedBall_subset_source y (le_of_lt hy))
  change IsOpen {x : SublevelSpace f (c - ε) | x.1 ∈
    data.χ '' {y : MorseModel (m + 1) | morseNorm (m + 1) y < data.R}}
  exact continuous_subtype_val.isOpen_preimage
    (data.χ '' {y : MorseModel (m + 1) | morseNorm (m + 1) y < data.R}) hUopen

theorem isOpen_morseBeltCellSet {m k : ℕ} (hk : k ≤ m + 1) (c ε r : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f) :
    IsOpen {d : StandardHandle k (m + 1 - k) |
      morseNorm (m + 1) (modelHandleMap hk ε r d) < data.R} := by
  have hnorm : Continuous (fun y : MorseModel (m + 1) => morseNorm (m + 1) y) := by
    dsimp [morseNorm]
    exact continuous_norm.comp (PiLp.continuous_toLp (p := (2 : ENNReal)) (β := fun _ : Fin (m + 1) => ℝ))
  have hpre : IsOpen {d : StandardHandle k (m + 1 - k) |
      morseNorm (m + 1) (modelHandleMap hk ε r d) < data.R} :=
    (isOpen_lt hnorm continuous_const).preimage (continuous_modelHandleMap hk ε r)
  exact hpre

noncomputable def morseBeltOpenSet {m k : ℕ} (hk : k ≤ m + 1) (c ε r : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hε : 0 < ε) (hεr : Real.sqrt (2 * ε + 2 * r ^ 2) ≤ data.R) :
    Set (Handle.AdjunctionSpace k (m + 1 - k) (morseAttachingEmbedding hk c ε r data hε hεr)) :=
  (Handle.lower (morseAttachingEmbedding hk c ε r data hε hεr)) '' morseBeltLowerSet hk c ε data ∪
    (Handle.cell (morseAttachingEmbedding hk c ε r data hε hεr)) ''
      {d : StandardHandle k (m + 1 - k) | morseNorm (m + 1) (modelHandleMap hk ε r d) < data.R}

private theorem morseBeltAtt_in_cell {m k : ℕ} (hk : k ≤ m + 1) (c ε r : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hε : 0 < ε) (hεr : Real.sqrt (2 * ε + 2 * r ^ 2) ≤ data.R)
    (a : AttachingRegion k (m + 1 - k))
    (ha : morseAttachingEmbedding hk c ε r data hε hεr a ∈ morseBeltLowerSet hk c ε data) :
    morseNorm (m + 1) (modelHandleMap hk ε r (attachingInclusion k (m + 1 - k) a)) < data.R := by
  dsimp [morseBeltLowerSet] at ha
  rcases ha with ⟨y, hy, hxy⟩
  have hφ : (morseAttachingEmbedding hk c ε r data hε hεr a).1 =
      data.χ (modelHandleMap hk ε r (attachingInclusion k (m + 1 - k) a)) := by
    exact morseAttachingEmbedding_eq_handleEmbedding hk c ε r data hε hεr a
  have hχ : data.χ y = data.χ (modelHandleMap hk ε r (attachingInclusion k (m + 1 - k) a)) := by
    rw [hxy, hφ]
  have hy' : y = modelHandleMap hk ε r (attachingInclusion k (m + 1 - k) a) := by
    apply data.χ.injOn
    · exact data.closedBall_subset_source y (le_of_lt hy)
    · exact data.closedBall_subset_source (modelHandleMap hk ε r (attachingInclusion k (m + 1 - k) a))
        (le_trans (modelHandleMap_norm_le hk ε r (le_of_lt hε) (attachingInclusion k (m + 1 - k) a)) hεr)
    · exact hχ
  rw [← hy']
  exact hy

private theorem morseBeltCell_in_lower {m k : ℕ} (hk : k ≤ m + 1) (c ε r : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hε : 0 < ε) (hεr : Real.sqrt (2 * ε + 2 * r ^ 2) ≤ data.R)
    (a : AttachingRegion k (m + 1 - k))
    (ha : morseNorm (m + 1) (modelHandleMap hk ε r (attachingInclusion k (m + 1 - k) a)) < data.R) :
    morseAttachingEmbedding hk c ε r data hε hεr a ∈ morseBeltLowerSet hk c ε data := by
  dsimp [morseBeltLowerSet]
  refine ⟨modelHandleMap hk ε r (attachingInclusion k (m + 1 - k) a), ha, ?_⟩
  exact (morseAttachingEmbedding_eq_handleEmbedding hk c ε r data hε hεr a).symm

private theorem morseBeltEqvGen_mem {m k : ℕ} (hk : k ≤ m + 1) (c ε r : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hε : 0 < ε) (hεr : Real.sqrt (2 * ε + 2 * r ^ 2) ≤ data.R)
    (s z : StandardHandle k (m + 1 - k) ⊕ SublevelSpace f (c - ε))
    (h : Relation.EqvGen (DifferentialGeometry.Topology.adjunctionRel (attachingInclusion k (m + 1 - k))
      (morseAttachingEmbedding hk c ε r data hε hεr)) s z) :
    (s ∈ (Sum.inr '' morseBeltLowerSet hk c ε data : Set
      (StandardHandle k (m + 1 - k) ⊕ SublevelSpace f (c - ε))) ∪
        Sum.inl '' {d : StandardHandle k (m + 1 - k) |
          morseNorm (m + 1) (modelHandleMap hk ε r d) < data.R}) ↔
      (z ∈ (Sum.inr '' morseBeltLowerSet hk c ε data : Set
        (StandardHandle k (m + 1 - k) ⊕ SublevelSpace f (c - ε))) ∪
          Sum.inl '' {d : StandardHandle k (m + 1 - k) |
            morseNorm (m + 1) (modelHandleMap hk ε r d) < data.R}) := by
  let A : Set (StandardHandle k (m + 1 - k) ⊕ SublevelSpace f (c - ε)) :=
    (Sum.inr '' morseBeltLowerSet hk c ε data : Set
      (StandardHandle k (m + 1 - k) ⊕ SublevelSpace f (c - ε))) ∪
      Sum.inl '' {d : StandardHandle k (m + 1 - k) |
        morseNorm (m + 1) (modelHandleMap hk ε r d) < data.R}
  change s ∈ A ↔ z ∈ A
  have hrel : ∀ x y : StandardHandle k (m + 1 - k) ⊕ SublevelSpace f (c - ε),
      DifferentialGeometry.Topology.adjunctionRel (attachingInclusion k (m + 1 - k))
        (morseAttachingEmbedding hk c ε r data hε hεr) x y → (x ∈ A ↔ y ∈ A) := by
    intro x y hxy
    rcases hxy with ⟨a, ha | ha⟩
    · rcases ha with ⟨hx, hy⟩
      have hxAmem : x ∈ A ↔
          morseNorm (m + 1) (modelHandleMap hk ε r (attachingInclusion k (m + 1 - k) a)) < data.R := by
        rw [hx]
        simp [A]
      have hyAmem : y ∈ A ↔
          morseAttachingEmbedding hk c ε r data hε hεr a ∈ morseBeltLowerSet hk c ε data := by
        rw [hy]
        simp [A]
      have hiffVW : (morseNorm (m + 1) (modelHandleMap hk ε r (attachingInclusion k (m + 1 - k) a)) < data.R) ↔
          morseAttachingEmbedding hk c ε r data hε hεr a ∈ morseBeltLowerSet hk c ε data := by
        constructor
        · intro hV
          exact morseBeltCell_in_lower hk c ε r data hε hεr a hV
        · intro hW
          exact morseBeltAtt_in_cell hk c ε r data hε hεr a hW
      exact hxAmem.trans (hiffVW.trans hyAmem.symm)
    · rcases ha with ⟨hy, hx⟩
      have hxAmem : x ∈ A ↔
          morseAttachingEmbedding hk c ε r data hε hεr a ∈ morseBeltLowerSet hk c ε data := by
        rw [hx]
        simp [A]
      have hyAmem : y ∈ A ↔
          morseNorm (m + 1) (modelHandleMap hk ε r (attachingInclusion k (m + 1 - k) a)) < data.R := by
        rw [hy]
        simp [A]
      have hiffVW : (morseNorm (m + 1) (modelHandleMap hk ε r (attachingInclusion k (m + 1 - k) a)) < data.R) ↔
          morseAttachingEmbedding hk c ε r data hε hεr a ∈ morseBeltLowerSet hk c ε data := by
        constructor
        · intro hV
          exact morseBeltCell_in_lower hk c ε r data hε hεr a hV
        · intro hW
          exact morseBeltAtt_in_cell hk c ε r data hε hεr a hW
      exact hxAmem.trans (hiffVW.symm.trans hyAmem.symm)
  exact Relation.EqvGen.recOn (motive := fun a b _ => a ∈ A ↔ b ∈ A) h
    (rel := fun x y hxy => hrel x y hxy)
    (refl := fun x => Iff.rfl)
    (symm := fun x y hxy h => h.symm)
    (trans := fun x y z hxy hyz h1 h2 => h1.trans h2)

theorem isOpen_morseBeltOpenSet {m k : ℕ} (hk : k ≤ m + 1) (c ε r : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hε : 0 < ε) (hεr : Real.sqrt (2 * ε + 2 * r ^ 2) ≤ data.R) :
    IsOpen (morseBeltOpenSet hk c ε r data hε hεr) := by
  let A : Set (StandardHandle k (m + 1 - k) ⊕ SublevelSpace f (c - ε)) :=
    (Sum.inr '' morseBeltLowerSet hk c ε data : Set
      (StandardHandle k (m + 1 - k) ⊕ SublevelSpace f (c - ε))) ∪
      Sum.inl '' {d : StandardHandle k (m + 1 - k) |
        morseNorm (m + 1) (modelHandleMap hk ε r d) < data.R}
  have hS : morseBeltOpenSet hk c ε r data hε hεr =
      (fun z : StandardHandle k (m + 1 - k) ⊕ SublevelSpace f (c - ε) =>
        DifferentialGeometry.Topology.adjunctionMk (attachingInclusion k (m + 1 - k))
          (morseAttachingEmbedding hk c ε r data hε hεr) z) '' A := by
    dsimp [morseBeltOpenSet, A, Handle.lower, adjunctionLower, Handle.cell, adjunctionCell]
    rw [Set.image_union, Set.image_image, Set.image_image]
    rfl
  have hpre : (fun s : StandardHandle k (m + 1 - k) ⊕ SublevelSpace f (c - ε) =>
      DifferentialGeometry.Topology.adjunctionMk (attachingInclusion k (m + 1 - k))
        (morseAttachingEmbedding hk c ε r data hε hεr) s) ⁻¹'
      morseBeltOpenSet hk c ε r data hε hεr = A := by
    ext s
    constructor
    · intro hs
      rcases (by simpa [hS] using hs : ∃ z ∈ A,
        DifferentialGeometry.Topology.adjunctionMk (attachingInclusion k (m + 1 - k))
          (morseAttachingEmbedding hk c ε r data hε hεr) z =
          DifferentialGeometry.Topology.adjunctionMk (attachingInclusion k (m + 1 - k))
            (morseAttachingEmbedding hk c ε r data hε hεr) s) with ⟨z, hz, hsz⟩
      have hgen : Relation.EqvGen (DifferentialGeometry.Topology.adjunctionRel
          (attachingInclusion k (m + 1 - k))
          (morseAttachingEmbedding hk c ε r data hε hεr)) s z := Quot.eq.mp hsz.symm
      exact (morseBeltEqvGen_mem hk c ε r data hε hεr s z hgen).mpr hz
    · intro hs
      rcases hs with hs | hs
      · rcases hs with ⟨x, hx, rfl⟩
        change DifferentialGeometry.Topology.adjunctionMk (attachingInclusion k (m + 1 - k))
          (morseAttachingEmbedding hk c ε r data hε hεr) (Sum.inr x) ∈
          morseBeltOpenSet hk c ε r data hε hεr
        dsimp [morseBeltOpenSet]
        exact Or.inl ⟨x, hx, rfl⟩
      · rcases hs with ⟨d, hd, rfl⟩
        change DifferentialGeometry.Topology.adjunctionMk (attachingInclusion k (m + 1 - k))
          (morseAttachingEmbedding hk c ε r data hε hεr) (Sum.inl d) ∈
          morseBeltOpenSet hk c ε r data hε hεr
        dsimp [morseBeltOpenSet]
        exact Or.inr ⟨d, hd, rfl⟩
  have hq : Topology.IsQuotientMap (fun s : StandardHandle k (m + 1 - k) ⊕ SublevelSpace f (c - ε) =>
      DifferentialGeometry.Topology.adjunctionMk (attachingInclusion k (m + 1 - k))
        (morseAttachingEmbedding hk c ε r data hε hεr) s) :=
    isQuotientMap_adjunctionMk (attachingInclusion k (m + 1 - k))
      (morseAttachingEmbedding hk c ε r data hε hεr)
  rw [← hq.isOpen_preimage]
  rw [hpre]
  have hW : IsOpen (Sum.inr '' morseBeltLowerSet hk c ε data : Set
      (StandardHandle k (m + 1 - k) ⊕ SublevelSpace f (c - ε))) := by
    rw [isOpen_sum_iff]
    constructor
    · have heq : Sum.inl ⁻¹' (Sum.inr '' morseBeltLowerSet hk c ε data : Set
          (StandardHandle k (m + 1 - k) ⊕ SublevelSpace f (c - ε))) = ∅ := by
        ext x
        constructor
        · intro hx
          rcases hx with ⟨y, hy, hxy⟩
          cases hxy
        · intro hx
          exact False.elim hx
      rw [heq]
      exact isOpen_empty
    · have heq : Sum.inr ⁻¹' (Sum.inr '' morseBeltLowerSet hk c ε data : Set
          (StandardHandle k (m + 1 - k) ⊕ SublevelSpace f (c - ε))) =
          morseBeltLowerSet hk c ε data := by
        ext x
        constructor
        · intro hx
          rcases hx with ⟨y, hy, hxy⟩
          have hy' : y = x := Sum.inr.inj hxy
          simpa [hy'] using hy
        · intro hx
          exact ⟨x, hx, rfl⟩
      rw [heq]
      exact isOpen_morseBeltLowerSet hk c ε data
  have hV : IsOpen (Sum.inl '' {d : StandardHandle k (m + 1 - k) |
      morseNorm (m + 1) (modelHandleMap hk ε r d) < data.R} : Set
      (StandardHandle k (m + 1 - k) ⊕ SublevelSpace f (c - ε))) := by
    rw [isOpen_sum_iff]
    constructor
    · have heq : Sum.inl ⁻¹' (Sum.inl '' {d : StandardHandle k (m + 1 - k) |
          morseNorm (m + 1) (modelHandleMap hk ε r d) < data.R} : Set
          (StandardHandle k (m + 1 - k) ⊕ SublevelSpace f (c - ε))) =
          {d : StandardHandle k (m + 1 - k) |
            morseNorm (m + 1) (modelHandleMap hk ε r d) < data.R} := by
        ext x
        constructor
        · intro hx
          rcases hx with ⟨y, hy, hxy⟩
          have hy' : y = x := Sum.inl.inj hxy
          simpa [hy'] using hy
        · intro hx
          exact ⟨x, hx, rfl⟩
      rw [heq]
      exact isOpen_morseBeltCellSet hk c ε r data
    · have heq : Sum.inr ⁻¹' (Sum.inl '' {d : StandardHandle k (m + 1 - k) |
          morseNorm (m + 1) (modelHandleMap hk ε r d) < data.R} : Set
          (StandardHandle k (m + 1 - k) ⊕ SublevelSpace f (c - ε))) = ∅ := by
        ext x
        constructor
        · intro hx
          rcases hx with ⟨y, hy, hxy⟩
          cases hxy
        · intro hx
          exact False.elim hx
      rw [heq]
      exact isOpen_empty
  exact IsOpen.union hW hV

theorem morseBeltOpenSet_subset_beltSet {m k : ℕ} (hk : k ≤ m + 1) (c ε r : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hε : 0 < ε) (hεr : Real.sqrt (2 * ε + 2 * r ^ 2) ≤ data.R) :
    morseBeltOpenSet hk c ε r data hε hεr ⊆ morseBeltSet hk c ε r data hε hεr := by
  intro z hz
  rcases hz with hz | hz
  · rcases hz with ⟨x, hx, rfl⟩
    exact Or.inl ⟨x, hx, rfl⟩
  · rcases hz with ⟨d, hd, rfl⟩
    exact Or.inr ⟨d, trivial, rfl⟩

noncomputable def morseBeltMap {m k : ℕ} (hk : k ≤ m + 1) (c ε r : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hε : 0 < ε) (hεr' : Real.sqrt (2 * ε + 2 * r ^ 2) < data.R)
    (z : {z' : Handle.AdjunctionSpace k (m + 1 - k)
      (morseAttachingEmbedding hk c ε r data hε (le_of_lt hεr')) // z' ∈ morseBeltSet hk c ε r data hε (le_of_lt hεr')}) :
    morseUpperSublevel hk c r :=
  by
  classical
  exact Quot.liftOn z.1
    (fun s : StandardHandle k (m + 1 - k) ⊕ SublevelSpace f (c - ε) =>
      match s with
      | Sum.inl d =>
          (⟨modelHandleMap hk ε r d, modelHandleMap_mem_upper hk c ε r (le_of_lt hε) d⟩ :
            morseUpperSublevel hk c r)
      | Sum.inr x =>
          if hx : x ∈ morseBeltLowerSet hk c ε data then
            (⟨data.χ.symm x.1, morseBeltLowerMap_mem hk c ε r data hε x hx⟩ :
              morseUpperSublevel hk c r)
          else
            (⟨0, by
              change morseNormalForm hk c 0 ≤ c + r ^ 2 / 2
              have h0 : morseNormalForm hk c 0 = c := by
                dsimp [morseNormalForm]
                simp
              rw [h0]
              have hr2 : 0 ≤ r ^ 2 := sq_nonneg r
              nlinarith⟩ : morseUpperSublevel hk c r))
    (by
      intro a b hab
      rcases hab with ⟨p, hp | hp⟩
      · rcases hp with ⟨ha, hb⟩
        subst a
        subst b
        have hsymm : data.χ.symm (morseAttachingEmbedding hk c ε r data hε (le_of_lt hεr') p).1 =
            modelHandleMap hk ε r (attachingInclusion k (m + 1 - k) p) := by
          have hb' : (morseAttachingEmbedding hk c ε r data hε (le_of_lt hεr') p).1 ∈
              data.χ '' {y : MorseModel (m + 1) | morseNorm (m + 1) y ≤ data.R} := by
            refine ⟨cocoreModelPoint hk ε r p, ?_, ?_⟩
            · exact le_trans (cocoreModelPoint_norm_le hk ε r (le_of_lt hε) p) (le_of_lt hεr')
            · rfl
          rcases hb' with ⟨y, hy, hxy⟩
          have hsrc : y ∈ data.χ.source := data.closedBall_subset_source y hy
          have hsymm' : data.χ.symm (morseAttachingEmbedding hk c ε r data hε (le_of_lt hεr') p).1 = y := by
            calc
              data.χ.symm (morseAttachingEmbedding hk c ε r data hε (le_of_lt hεr') p).1 =
                  data.χ.symm (data.χ y) := by
                congr 1
                exact hxy.symm
              _ = y := data.χ.left_inv hsrc
          have hmain : y = modelHandleMap hk ε r (attachingInclusion k (m + 1 - k) p) := by
            apply data.χ.injOn hsrc
            · exact data.closedBall_subset_source (modelHandleMap hk ε r (attachingInclusion k (m + 1 - k) p))
                (le_trans (modelHandleMap_norm_le hk ε r (le_of_lt hε)
                  (attachingInclusion k (m + 1 - k) p)) (le_of_lt hεr'))
            · calc
                data.χ y = (morseAttachingEmbedding hk c ε r data hε (le_of_lt hεr') p).1 := by
                  exact hxy
                _ = data.χ (modelHandleMap hk ε r (attachingInclusion k (m + 1 - k) p)) := by
                  exact morseAttachingEmbedding_eq_handleEmbedding hk c ε r data hε (le_of_lt hεr') p
          rw [hsymm', hmain]
        apply Subtype.ext
        dsimp
        have hpφ : morseAttachingEmbedding hk c ε r data hε (le_of_lt hεr') p ∈
            morseBeltLowerSet hk c ε data :=
          morseAttachingEmbedding_mem_lowerBelt hk c ε r data hε hεr' p
        simp [hpφ]
        simpa using hsymm.symm
      · rcases hp with ⟨hb, ha⟩
        subst a
        subst b
        have hsymm : data.χ.symm (morseAttachingEmbedding hk c ε r data hε (le_of_lt hεr') p).1 =
            modelHandleMap hk ε r (attachingInclusion k (m + 1 - k) p) := by
          have hb' : (morseAttachingEmbedding hk c ε r data hε (le_of_lt hεr') p).1 ∈
              data.χ '' {y : MorseModel (m + 1) | morseNorm (m + 1) y ≤ data.R} := by
            refine ⟨cocoreModelPoint hk ε r p, ?_, ?_⟩
            · exact le_trans (cocoreModelPoint_norm_le hk ε r (le_of_lt hε) p) (le_of_lt hεr')
            · rfl
          rcases hb' with ⟨y, hy, hxy⟩
          have hsrc : y ∈ data.χ.source := data.closedBall_subset_source y hy
          have hsymm' : data.χ.symm (morseAttachingEmbedding hk c ε r data hε (le_of_lt hεr') p).1 = y := by
            calc
              data.χ.symm (morseAttachingEmbedding hk c ε r data hε (le_of_lt hεr') p).1 =
                  data.χ.symm (data.χ y) := by
                congr 1
                exact hxy.symm
              _ = y := data.χ.left_inv hsrc
          have hmain : y = modelHandleMap hk ε r (attachingInclusion k (m + 1 - k) p) := by
            apply data.χ.injOn hsrc
            · exact data.closedBall_subset_source (modelHandleMap hk ε r (attachingInclusion k (m + 1 - k) p))
                (le_trans (modelHandleMap_norm_le hk ε r (le_of_lt hε)
                  (attachingInclusion k (m + 1 - k) p)) (le_of_lt hεr'))
            · calc
                data.χ y = (morseAttachingEmbedding hk c ε r data hε (le_of_lt hεr') p).1 := by
                  exact hxy
                _ = data.χ (modelHandleMap hk ε r (attachingInclusion k (m + 1 - k) p)) := by
                  exact morseAttachingEmbedding_eq_handleEmbedding hk c ε r data hε (le_of_lt hεr') p
          rw [hsymm', hmain]
        apply Subtype.ext
        dsimp
        have hpφ : morseAttachingEmbedding hk c ε r data hε (le_of_lt hεr') p ∈
            morseBeltLowerSet hk c ε data :=
          morseAttachingEmbedding_mem_lowerBelt hk c ε r data hε hεr' p
        simp [hpφ]
        simpa using hsymm)

theorem morseBeltMap_cell {m k : ℕ} (hk : k ≤ m + 1) (c ε r : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hε : 0 < ε) (hεr' : Real.sqrt (2 * ε + 2 * r ^ 2) < data.R)
    (d : StandardHandle k (m + 1 - k)) :
    (morseBeltMap hk c ε r data hε hεr'
      ⟨Handle.cell (morseAttachingEmbedding hk c ε r data hε (le_of_lt hεr')) d,
        Or.inr ⟨d, trivial, rfl⟩⟩ : MorseModel (m + 1)) =
      modelHandleMap hk ε r d := by
  dsimp [morseBeltMap]
  rfl

theorem morseBeltMap_lower {m k : ℕ} (hk : k ≤ m + 1) (c ε r : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hε : 0 < ε) (hεr' : Real.sqrt (2 * ε + 2 * r ^ 2) < data.R)
    (x : SublevelSpace f (c - ε)) (hx : x ∈ morseBeltLowerSet hk c ε data) :
    (morseBeltMap hk c ε r data hε hεr'
      ⟨Handle.lower (morseAttachingEmbedding hk c ε r data hε (le_of_lt hεr')) x,
        Or.inl ⟨x, hx, rfl⟩⟩ : MorseModel (m + 1)) =
      data.χ.symm x.1 := by
  dsimp [morseBeltMap, Handle.lower, adjunctionLower, adjunctionMk, Quot.liftOn]
  simp [hx]

noncomputable def morseBeltMapOnOpen {m k : ℕ} (hk : k ≤ m + 1) (c ε r : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hε : 0 < ε) (hεr' : Real.sqrt (2 * ε + 2 * r ^ 2) < data.R)
    (z : {z' : Handle.AdjunctionSpace k (m + 1 - k)
      (morseAttachingEmbedding hk c ε r data hε (le_of_lt hεr')) //
        z' ∈ morseBeltOpenSet hk c ε r data hε (le_of_lt hεr')}) :
    morseUpperSublevel hk c r :=
  morseBeltMap hk c ε r data hε hεr' ⟨z.1,
    morseBeltOpenSet_subset_beltSet hk c ε r data hε (le_of_lt hεr') z.2⟩

theorem morseBeltMapOnOpen_cell {m k : ℕ} (hk : k ≤ m + 1) (c ε r : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hε : 0 < ε) (hεr' : Real.sqrt (2 * ε + 2 * r ^ 2) < data.R)
    (d : StandardHandle k (m + 1 - k))
    (hd : morseNorm (m + 1) (modelHandleMap hk ε r d) < data.R) :
    (morseBeltMapOnOpen hk c ε r data hε hεr'
      ⟨Handle.cell (morseAttachingEmbedding hk c ε r data hε (le_of_lt hεr')) d,
        Or.inr ⟨d, hd, rfl⟩⟩ : MorseModel (m + 1)) =
      modelHandleMap hk ε r d := by
  dsimp [morseBeltMapOnOpen]
  exact morseBeltMap_cell hk c ε r data hε hεr' d

theorem morseBeltMapOnOpen_lower {m k : ℕ} (hk : k ≤ m + 1) (c ε r : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hε : 0 < ε) (hεr' : Real.sqrt (2 * ε + 2 * r ^ 2) < data.R)
    (x : SublevelSpace f (c - ε)) (hx : x ∈ morseBeltLowerSet hk c ε data) :
    (morseBeltMapOnOpen hk c ε r data hε hεr'
      ⟨Handle.lower (morseAttachingEmbedding hk c ε r data hε (le_of_lt hεr')) x,
        Or.inl ⟨x, hx, rfl⟩⟩ : MorseModel (m + 1)) =
      data.χ.symm x.1 := by
  dsimp [morseBeltMapOnOpen]
  exact morseBeltMap_lower hk c ε r data hε hεr' x hx

noncomputable def morseBeltMapExt {m k : ℕ} (hk : k ≤ m + 1) (c ε r : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hε : 0 < ε) (hεr' : Real.sqrt (2 * ε + 2 * r ^ 2) < data.R)
    (z : Handle.AdjunctionSpace k (m + 1 - k)
      (morseAttachingEmbedding hk c ε r data hε (le_of_lt hεr'))) :
    morseUpperSublevel hk c r :=
  by
  classical
  exact if hz : z ∈ morseBeltOpenSet hk c ε r data hε (le_of_lt hεr') then
    morseBeltMapOnOpen hk c ε r data hε hεr' ⟨z, hz⟩
  else
    (⟨0, by
      change morseNormalForm hk c 0 ≤ c + r ^ 2 / 2
      have h0 : morseNormalForm hk c 0 = c := by
        dsimp [morseNormalForm]
        simp
      rw [h0]
      have hr2 : 0 ≤ r ^ 2 := sq_nonneg r
      nlinarith⟩ : morseUpperSublevel hk c r)

theorem morseBeltMapExt_on_open {m k : ℕ} (hk : k ≤ m + 1) (c ε r : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hε : 0 < ε) (hεr' : Real.sqrt (2 * ε + 2 * r ^ 2) < data.R)
    (z : {z' : Handle.AdjunctionSpace k (m + 1 - k)
      (morseAttachingEmbedding hk c ε r data hε (le_of_lt hεr')) //
        z' ∈ morseBeltOpenSet hk c ε r data hε (le_of_lt hεr')}) :
    morseBeltMapExt hk c ε r data hε hεr' z.1 = morseBeltMapOnOpen hk c ε r data hε hεr' z := by
  dsimp [morseBeltMapExt]
  rw [dite_eq_left z.2]

theorem morseBeltOpenSet_preimage {m k : ℕ} (hk : k ≤ m + 1) (c ε r : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hε : 0 < ε) (hεr' : Real.sqrt (2 * ε + 2 * r ^ 2) < data.R) :
    (fun s : StandardHandle k (m + 1 - k) ⊕ SublevelSpace f (c - ε) =>
      DifferentialGeometry.Topology.adjunctionMk (attachingInclusion k (m + 1 - k))
        (morseAttachingEmbedding hk c ε r data hε (le_of_lt hεr')) s) ⁻¹'
      morseBeltOpenSet hk c ε r data hε (le_of_lt hεr') =
    (Sum.inr '' morseBeltLowerSet hk c ε data : Set
      (StandardHandle k (m + 1 - k) ⊕ SublevelSpace f (c - ε))) ∪
      Sum.inl '' {d : StandardHandle k (m + 1 - k) |
        morseNorm (m + 1) (modelHandleMap hk ε r d) < data.R} := by
  let A : Set (StandardHandle k (m + 1 - k) ⊕ SublevelSpace f (c - ε)) :=
    (Sum.inr '' morseBeltLowerSet hk c ε data : Set
      (StandardHandle k (m + 1 - k) ⊕ SublevelSpace f (c - ε))) ∪
      Sum.inl '' {d : StandardHandle k (m + 1 - k) |
        morseNorm (m + 1) (modelHandleMap hk ε r d) < data.R}
  change (fun s : StandardHandle k (m + 1 - k) ⊕ SublevelSpace f (c - ε) =>
      DifferentialGeometry.Topology.adjunctionMk (attachingInclusion k (m + 1 - k))
        (morseAttachingEmbedding hk c ε r data hε (le_of_lt hεr')) s) ⁻¹'
      morseBeltOpenSet hk c ε r data hε (le_of_lt hεr') = A
  have hS : morseBeltOpenSet hk c ε r data hε (le_of_lt hεr') =
      (fun z : StandardHandle k (m + 1 - k) ⊕ SublevelSpace f (c - ε) =>
        DifferentialGeometry.Topology.adjunctionMk (attachingInclusion k (m + 1 - k))
          (morseAttachingEmbedding hk c ε r data hε (le_of_lt hεr')) z) '' A := by
    dsimp [A, morseBeltOpenSet, Handle.lower, adjunctionLower, Handle.cell, adjunctionCell]
    rw [Set.image_union, Set.image_image, Set.image_image]
    rfl
  ext s
  constructor
  · intro hs
    rcases (by simpa [hS] using hs : ∃ z ∈ A,
      DifferentialGeometry.Topology.adjunctionMk (attachingInclusion k (m + 1 - k))
        (morseAttachingEmbedding hk c ε r data hε (le_of_lt hεr')) z =
        DifferentialGeometry.Topology.adjunctionMk (attachingInclusion k (m + 1 - k))
          (morseAttachingEmbedding hk c ε r data hε (le_of_lt hεr')) s) with ⟨z, hz, hsz⟩
    have hgen : Relation.EqvGen (DifferentialGeometry.Topology.adjunctionRel
        (attachingInclusion k (m + 1 - k))
        (morseAttachingEmbedding hk c ε r data hε (le_of_lt hεr'))) s z := Quot.eq.mp hsz.symm
    exact (morseBeltEqvGen_mem hk c ε r data hε (le_of_lt hεr') s z hgen).mpr hz
  · intro hs
    rcases hs with hs | hs
    · rcases hs with ⟨x, hx, rfl⟩
      dsimp [morseBeltOpenSet]
      exact Or.inl ⟨x, hx, rfl⟩
    · rcases hs with ⟨d, hd, rfl⟩
      dsimp [morseBeltOpenSet]
      exact Or.inr ⟨d, hd, rfl⟩

private lemma continuous_codRestrict_iff {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {p : Y → Prop} (f : X → Y) (h : ∀ x, p (f x)) :
    Continuous (fun x : X => (⟨f x, h x⟩ : Subtype p)) ↔ Continuous f := by
  constructor
  · intro hc
    exact continuous_subtype_val.comp hc
  · intro hf
    rw [continuous_iff_continuousAt]
    intro x
    rw [ContinuousAt, tendsto_subtype_rng]
    change Filter.Tendsto f (nhds x) (nhds (f x))
    exact hf.continuousAt

private lemma continuousOn_quotient_lift_open {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {q : X → Y} (hq : Topology.IsQuotientMap q) {f : X → Z} {g : Y → Z}
    (hfg : ∀ x, g (q x) = f x) {A : Set X} {B : Set Y} (hA : A = q ⁻¹' B)
    (hf : ContinuousOn f A) (hB : IsOpen B) : ContinuousOn g B := by
  have hqcont : Continuous q := hq.continuous
  have hAopen : IsOpen A := by
    rw [hA]
    exact IsOpen.preimage hqcont hB
  rw [continuousOn_iff_continuous_domRestrict]
  rw [continuous_def]
  intro V hV
  have hpre : IsOpen (g ⁻¹' V ∩ B) := by
    have hqpre : IsOpen (q ⁻¹' (g ⁻¹' V ∩ B)) := by
      have hset : q ⁻¹' (g ⁻¹' V ∩ B) = f ⁻¹' V ∩ A := by
        ext x
        constructor
        · intro hx
          change q x ∈ g ⁻¹' V ∩ B at hx
          rcases hx with ⟨hxg, hxB⟩
          constructor
          · change f x ∈ V
            rw [← hfg x]
            exact hxg
          · rw [hA]
            change q x ∈ B
            exact hxB
        · intro hx
          rcases hx with ⟨hxf, hxA⟩
          constructor
          · change g (q x) ∈ V
            rw [hfg x]
            exact hxf
          · rwa [hA] at hxA
      rw [hset]
      have hpreV : IsOpen (f ⁻¹' V ∩ A) := by
        rw [isOpen_iff_mem_nhds]
        intro x hx
        rcases hx with ⟨hxf, hxA⟩
        have hcontAt : ContinuousAt f x :=
          (hf x hxA).continuousAt (IsOpen.mem_nhds hAopen hxA)
        have hpreV' : f ⁻¹' V ∈ nhds x :=
          hcontAt.preimage_mem_nhds (IsOpen.mem_nhds hV hxf)
        exact Filter.inter_mem hpreV' (IsOpen.mem_nhds hAopen hxA)
      exact hpreV
    exact (hq.isOpen_preimage).mp hqpre
  have hsub : IsOpen {z : {y : Y // y ∈ B} | g z.1 ∈ V} := by
    have heq : {z : {y : Y // y ∈ B} | g z.1 ∈ V} = (Subtype.val : {y : Y // y ∈ B} → Y) ⁻¹' (g ⁻¹' V ∩ B) := by
      ext z
      constructor
      · intro hz
        exact ⟨hz, z.2⟩
      · intro hz
        rcases hz with ⟨hzg, hzB⟩
        exact hzg
    rw [heq]
    exact IsOpen.preimage continuous_subtype_val hpre
  exact hsub

theorem continuous_morseBeltMapOnOpen {m k : ℕ} (hk : k ≤ m + 1) (c ε r : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hε : 0 < ε) (hεr' : Real.sqrt (2 * ε + 2 * r ^ 2) < data.R) :
    Continuous (morseBeltMapOnOpen hk c ε r data hε hεr') := by
  let q : StandardHandle k (m + 1 - k) ⊕ SublevelSpace f (c - ε) →
      Handle.AdjunctionSpace k (m + 1 - k)
        (morseAttachingEmbedding hk c ε r data hε (le_of_lt hεr')) :=
    fun s => DifferentialGeometry.Topology.adjunctionMk (attachingInclusion k (m + 1 - k))
      (morseAttachingEmbedding hk c ε r data hε (le_of_lt hεr')) s
  let A : Set (StandardHandle k (m + 1 - k) ⊕ SublevelSpace f (c - ε)) :=
    (Sum.inr '' morseBeltLowerSet hk c ε data : Set
      (StandardHandle k (m + 1 - k) ⊕ SublevelSpace f (c - ε))) ∪
      Sum.inl '' {d : StandardHandle k (m + 1 - k) |
        morseNorm (m + 1) (modelHandleMap hk ε r d) < data.R}
  let B : Set (Handle.AdjunctionSpace k (m + 1 - k)
      (morseAttachingEmbedding hk c ε r data hε (le_of_lt hεr'))) :=
    morseBeltOpenSet hk c ε r data hε (le_of_lt hεr')
  let g := morseBeltMapExt hk c ε r data hε hεr'
  have hB : IsOpen B := isOpen_morseBeltOpenSet hk c ε r data hε (le_of_lt hεr')
  have hq : Topology.IsQuotientMap q := by
    dsimp [q]
    exact isQuotientMap_adjunctionMk (attachingInclusion k (m + 1 - k))
      (morseAttachingEmbedding hk c ε r data hε (le_of_lt hεr'))
  have hpre : q ⁻¹' B = A := by
    dsimp [q, B, A]
    exact morseBeltOpenSet_preimage hk c ε r data hε hεr'
  have hcoord₁ : Continuous (fun s : StandardHandle k (m + 1 - k) ⊕ SublevelSpace f (c - ε) =>
      Sum.elim (fun _ : StandardHandle k (m + 1 - k) => (data.χ 0 : M))
        (fun x : SublevelSpace f (c - ε) => (x.1 : M)) s) := by
    exact Continuous.sumElim continuous_const continuous_subtype_val
  have hmain₁ : ContinuousOn (fun s : StandardHandle k (m + 1 - k) ⊕ SublevelSpace f (c - ε) =>
      data.χ.symm (Sum.elim (fun _ : StandardHandle k (m + 1 - k) => (data.χ 0 : M))
        (fun x : SublevelSpace f (c - ε) => (x.1 : M)) s))
      (Sum.inr '' morseBeltLowerSet hk c ε data) := by
    refine ContinuousOn.comp data.χ.continuousOn_invFun hcoord₁.continuousOn ?_
    intro s hs
    rcases hs with ⟨x, hx, hxy⟩
    rw [← hxy]
    rcases hx with ⟨y, hy, hxy'⟩
    simpa [hxy'] using data.χ.map_source (data.closedBall_subset_source y (le_of_lt hy))
  have hf₁ : ContinuousOn (fun s => (g (q s) : MorseModel (m + 1)))
      (Sum.inr '' morseBeltLowerSet hk c ε data : Set
        (StandardHandle k (m + 1 - k) ⊕ SublevelSpace f (c - ε))) := by
    refine (continuousOn_congr (s := (Sum.inr '' morseBeltLowerSet hk c ε data : Set
        (StandardHandle k (m + 1 - k) ⊕ SublevelSpace f (c - ε))))
      (g := fun s => (g (q s) : MorseModel (m + 1)))
      (f := fun s : StandardHandle k (m + 1 - k) ⊕ SublevelSpace f (c - ε) =>
        data.χ.symm (Sum.elim (fun _ : StandardHandle k (m + 1 - k) => (data.χ 0 : M))
          (fun x : SublevelSpace f (c - ε) => (x.1 : M)) s)) ?_).mpr hmain₁
    intro s hs
    rcases hs with ⟨x, hx, hxy⟩
    rw [← hxy]
    change (morseBeltMapExt hk c ε r data hε hεr'
      (DifferentialGeometry.Topology.adjunctionMk (attachingInclusion k (m + 1 - k))
        (morseAttachingEmbedding hk c ε r data hε (le_of_lt hεr')) (Sum.inr x)) :
        MorseModel (m + 1)) = data.χ.symm x.1
    rw [morseBeltMapExt_on_open hk c ε r data hε hεr' ⟨_, by
      exact Or.inl ⟨x, hx, rfl⟩⟩]
    exact morseBeltMapOnOpen_lower hk c ε r data hε hεr' x hx
  have hcoord₂ : Continuous (fun s : StandardHandle k (m + 1 - k) ⊕ SublevelSpace f (c - ε) =>
      Sum.elim (fun d : StandardHandle k (m + 1 - k) => modelHandleMap hk ε r d)
        (fun _ : SublevelSpace f (c - ε) => (0 : MorseModel (m + 1))) s) := by
    exact Continuous.sumElim (continuous_modelHandleMap hk ε r) continuous_const
  have hf₂ : ContinuousOn (fun s => (g (q s) : MorseModel (m + 1)))
      (Sum.inl '' {d : StandardHandle k (m + 1 - k) |
        morseNorm (m + 1) (modelHandleMap hk ε r d) < data.R} : Set
        (StandardHandle k (m + 1 - k) ⊕ SublevelSpace f (c - ε))) := by
    refine (continuousOn_congr (s := (Sum.inl '' {d : StandardHandle k (m + 1 - k) |
        morseNorm (m + 1) (modelHandleMap hk ε r d) < data.R} : Set
        (StandardHandle k (m + 1 - k) ⊕ SublevelSpace f (c - ε))))
      (g := fun s => (g (q s) : MorseModel (m + 1)))
      (f := fun s : StandardHandle k (m + 1 - k) ⊕ SublevelSpace f (c - ε) =>
        Sum.elim (fun d : StandardHandle k (m + 1 - k) => modelHandleMap hk ε r d)
          (fun _ : SublevelSpace f (c - ε) => (0 : MorseModel (m + 1))) s) ?_).mpr
        hcoord₂.continuousOn
    intro s hs
    rcases hs with ⟨d, hd, hxy⟩
    rw [← hxy]
    change (morseBeltMapExt hk c ε r data hε hεr'
      (DifferentialGeometry.Topology.adjunctionMk (attachingInclusion k (m + 1 - k))
        (morseAttachingEmbedding hk c ε r data hε (le_of_lt hεr')) (Sum.inl d)) :
        MorseModel (m + 1)) = modelHandleMap hk ε r d
    rw [morseBeltMapExt_on_open hk c ε r data hε hεr' ⟨_, by
      exact Or.inr ⟨d, hd, rfl⟩⟩]
    exact morseBeltMapOnOpen_cell hk c ε r data hε hεr' d hd
  have hW : IsOpen (Sum.inr '' morseBeltLowerSet hk c ε data : Set
      (StandardHandle k (m + 1 - k) ⊕ SublevelSpace f (c - ε))) := by
    rw [isOpen_sum_iff]
    constructor
    · have heq : Sum.inl ⁻¹' (Sum.inr '' morseBeltLowerSet hk c ε data : Set
          (StandardHandle k (m + 1 - k) ⊕ SublevelSpace f (c - ε))) = ∅ := by
        ext x
        constructor
        · intro hx
          rcases hx with ⟨y, hy, hxy⟩
          cases hxy
        · intro hx
          exact False.elim hx
      rw [heq]
      exact isOpen_empty
    · have heq : Sum.inr ⁻¹' (Sum.inr '' morseBeltLowerSet hk c ε data : Set
          (StandardHandle k (m + 1 - k) ⊕ SublevelSpace f (c - ε))) =
          morseBeltLowerSet hk c ε data := by
        ext x
        constructor
        · intro hx
          rcases hx with ⟨y, hy, hxy⟩
          have hy' : y = x := Sum.inr.inj hxy
          simpa [hy'] using hy
        · intro hx
          exact ⟨x, hx, rfl⟩
      rw [heq]
      exact isOpen_morseBeltLowerSet hk c ε data
  have hV : IsOpen (Sum.inl '' {d : StandardHandle k (m + 1 - k) |
      morseNorm (m + 1) (modelHandleMap hk ε r d) < data.R} : Set
      (StandardHandle k (m + 1 - k) ⊕ SublevelSpace f (c - ε))) := by
    rw [isOpen_sum_iff]
    constructor
    · have heq : Sum.inl ⁻¹' (Sum.inl '' {d : StandardHandle k (m + 1 - k) |
          morseNorm (m + 1) (modelHandleMap hk ε r d) < data.R} : Set
          (StandardHandle k (m + 1 - k) ⊕ SublevelSpace f (c - ε))) =
          {d : StandardHandle k (m + 1 - k) |
            morseNorm (m + 1) (modelHandleMap hk ε r d) < data.R} := by
        ext x
        constructor
        · intro hx
          rcases hx with ⟨y, hy, hxy⟩
          have hy' : y = x := Sum.inl.inj hxy
          simpa [hy'] using hy
        · intro hx
          exact ⟨x, hx, rfl⟩
      rw [heq]
      exact isOpen_morseBeltCellSet hk c ε r data
    · have heq : Sum.inr ⁻¹' (Sum.inl '' {d : StandardHandle k (m + 1 - k) |
          morseNorm (m + 1) (modelHandleMap hk ε r d) < data.R} : Set
          (StandardHandle k (m + 1 - k) ⊕ SublevelSpace f (c - ε))) = ∅ := by
        ext x
        constructor
        · intro hx
          rcases hx with ⟨y, hy, hxy⟩
          cases hxy
        · intro hx
          exact False.elim hx
      rw [heq]
      exact isOpen_empty
  have hf : ContinuousOn (fun s => (g (q s) : MorseModel (m + 1))) A := by
    dsimp [A]
    exact hf₁.union_of_isOpen hf₂ hW hV
  have hcontExt : ContinuousOn (fun z => (g z : MorseModel (m + 1))) B :=
    continuousOn_quotient_lift_open hq (fun x => rfl) hpre.symm hf hB
  have hres : Continuous (fun z : {z' : Handle.AdjunctionSpace k (m + 1 - k)
      (morseAttachingEmbedding hk c ε r data hε (le_of_lt hεr')) // z' ∈ B} =>
      (g z.1 : MorseModel (m + 1))) := by
    rw [continuousOn_iff_continuous_domRestrict] at hcontExt
    exact hcontExt.congr (fun z => by rfl)
  have hcont : Continuous (fun z : {z' : Handle.AdjunctionSpace k (m + 1 - k)
      (morseAttachingEmbedding hk c ε r data hε (le_of_lt hεr')) // z' ∈ B} =>
      (morseBeltMapOnOpen hk c ε r data hε hεr' z : MorseModel (m + 1))) := by
    refine hres.congr ?_
    intro z
    exact congrArg (fun y : morseUpperSublevel hk c r => (y : MorseModel (m + 1)))
      (morseBeltMapExt_on_open hk c ε r data hε hεr' z)
  exact (continuous_codRestrict_iff
    (fun z : {z' : Handle.AdjunctionSpace k (m + 1 - k)
      (morseAttachingEmbedding hk c ε r data hε (le_of_lt hεr')) // z' ∈ B} =>
      (morseBeltMapOnOpen hk c ε r data hε hεr' z : MorseModel (m + 1)))
    (fun z => (morseBeltMapOnOpen hk c ε r data hε hεr' z).2)).mpr hcont

theorem morseBeltMapOnOpen_inr {m k : ℕ} (hk : k ≤ m + 1) (c ε r : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hε : 0 < ε) (hεr' : Real.sqrt (2 * ε + 2 * r ^ 2) < data.R)
    (x : SublevelSpace f (c - ε))
    (hz : DifferentialGeometry.Topology.adjunctionMk (attachingInclusion k (m + 1 - k))
      (morseAttachingEmbedding hk c ε r data hε (le_of_lt hεr')) (Sum.inr x) ∈
      morseBeltOpenSet hk c ε r data hε (le_of_lt hεr')) :
    (morseBeltMapOnOpen hk c ε r data hε hεr'
      ⟨DifferentialGeometry.Topology.adjunctionMk (attachingInclusion k (m + 1 - k))
        (morseAttachingEmbedding hk c ε r data hε (le_of_lt hεr')) (Sum.inr x), hz⟩ :
        MorseModel (m + 1)) = data.χ.symm x.1 := by
  have hx : x ∈ morseBeltLowerSet hk c ε data := by
    have hmem : Sum.inr x ∈ (fun s : StandardHandle k (m + 1 - k) ⊕ SublevelSpace f (c - ε) =>
        DifferentialGeometry.Topology.adjunctionMk (attachingInclusion k (m + 1 - k))
          (morseAttachingEmbedding hk c ε r data hε (le_of_lt hεr')) s) ⁻¹'
        morseBeltOpenSet hk c ε r data hε (le_of_lt hεr') := by
      exact hz
    rw [morseBeltOpenSet_preimage hk c ε r data hε hεr'] at hmem
    rcases hmem with hmem | hmem
    · rcases hmem with ⟨x', hx', hxx'⟩
      have hx'eq : x' = x := Sum.inr.inj hxx'
      simpa [hx'eq] using hx'
    · rcases hmem with ⟨d, hd, hdi⟩
      cases hdi
  have heq : (⟨DifferentialGeometry.Topology.adjunctionMk (attachingInclusion k (m + 1 - k))
        (morseAttachingEmbedding hk c ε r data hε (le_of_lt hεr')) (Sum.inr x), hz⟩ :
        {z' : Handle.AdjunctionSpace k (m + 1 - k)
          (morseAttachingEmbedding hk c ε r data hε (le_of_lt hεr')) //
            z' ∈ morseBeltOpenSet hk c ε r data hε (le_of_lt hεr')}) =
      ⟨Handle.lower (morseAttachingEmbedding hk c ε r data hε (le_of_lt hεr')) x,
        Or.inl ⟨x, hx, rfl⟩⟩ := by
    apply Subtype.ext
    rfl
  simpa [heq] using (morseBeltMapOnOpen_lower hk c ε r data hε hεr' x hx)

theorem morseBeltMapOnOpen_inl {m k : ℕ} (hk : k ≤ m + 1) (c ε r : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hε : 0 < ε) (hεr' : Real.sqrt (2 * ε + 2 * r ^ 2) < data.R)
    (d : StandardHandle k (m + 1 - k))
    (hz : DifferentialGeometry.Topology.adjunctionMk (attachingInclusion k (m + 1 - k))
      (morseAttachingEmbedding hk c ε r data hε (le_of_lt hεr')) (Sum.inl d) ∈
      morseBeltOpenSet hk c ε r data hε (le_of_lt hεr')) :
    (morseBeltMapOnOpen hk c ε r data hε hεr'
      ⟨DifferentialGeometry.Topology.adjunctionMk (attachingInclusion k (m + 1 - k))
        (morseAttachingEmbedding hk c ε r data hε (le_of_lt hεr')) (Sum.inl d), hz⟩ :
        MorseModel (m + 1)) = modelHandleMap hk ε r d := by
  have hd : morseNorm (m + 1) (modelHandleMap hk ε r d) < data.R := by
    have hmem : Sum.inl d ∈ (fun s : StandardHandle k (m + 1 - k) ⊕ SublevelSpace f (c - ε) =>
        DifferentialGeometry.Topology.adjunctionMk (attachingInclusion k (m + 1 - k))
          (morseAttachingEmbedding hk c ε r data hε (le_of_lt hεr')) s) ⁻¹'
        morseBeltOpenSet hk c ε r data hε (le_of_lt hεr') := by
      exact hz
    rw [morseBeltOpenSet_preimage hk c ε r data hε hεr'] at hmem
    rcases hmem with hmem | hmem
    · rcases hmem with ⟨x, hx, hxi⟩
      cases hxi
    · rcases hmem with ⟨d', hd', hdd'⟩
      have hd'eq : d' = d := Sum.inl.inj hdd'
      simpa [hd'eq] using hd'
  have heq : (⟨DifferentialGeometry.Topology.adjunctionMk (attachingInclusion k (m + 1 - k))
        (morseAttachingEmbedding hk c ε r data hε (le_of_lt hεr')) (Sum.inl d), hz⟩ :
        {z' : Handle.AdjunctionSpace k (m + 1 - k)
          (morseAttachingEmbedding hk c ε r data hε (le_of_lt hεr')) //
            z' ∈ morseBeltOpenSet hk c ε r data hε (le_of_lt hεr')}) =
      ⟨Handle.cell (morseAttachingEmbedding hk c ε r data hε (le_of_lt hεr')) d,
        Or.inr ⟨d, hd, rfl⟩⟩ := by
    apply Subtype.ext
    rfl
  simpa [heq] using (morseBeltMapOnOpen_cell hk c ε r data hε hεr' d hd)

theorem morseHandleAdjunctionHomeoUnion_beltMap {m k : ℕ} (hk : k ≤ m + 1) (c ε r : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hε : 0 < ε) (hr : r ≠ 0) (hεr' : Real.sqrt (2 * ε + 2 * r ^ 2) < data.R)
    (hcont : Continuous f)
    (z : {z' : Handle.AdjunctionSpace k (m + 1 - k)
      (morseAttachingEmbedding hk c ε r data hε (le_of_lt hεr')) //
        z' ∈ morseBeltOpenSet hk c ε r data hε (le_of_lt hεr')}) :
    (morseHandleAdjunctionHomeoUnion hk c ε r data hε hr (le_of_lt hεr') hcont z.1).1 =
      data.χ (morseBeltMapOnOpen hk c ε r data hε hεr' z) := by
  rcases Quot.exists_rep z.1 with ⟨s, hs⟩
  cases s with
  | inl d =>
      have hz' : DifferentialGeometry.Topology.adjunctionMk (attachingInclusion k (m + 1 - k))
          (morseAttachingEmbedding hk c ε r data hε (le_of_lt hεr')) (Sum.inl d) ∈
          morseBeltOpenSet hk c ε r data hε (le_of_lt hεr') := by
        simpa [DifferentialGeometry.Topology.adjunctionMk, ← hs] using z.2
      have hzeq : z = ⟨DifferentialGeometry.Topology.adjunctionMk
          (attachingInclusion k (m + 1 - k))
          (morseAttachingEmbedding hk c ε r data hε (le_of_lt hεr')) (Sum.inl d), hz'⟩ := by
        apply Subtype.ext
        simpa [DifferentialGeometry.Topology.adjunctionMk] using hs.symm
      rw [hzeq]
      change (morseHandleAdjunctionHomeoUnion hk c ε r data hε hr (le_of_lt hεr') hcont
          (Handle.cell (morseAttachingEmbedding hk c ε r data hε (le_of_lt hεr')) d)).1 =
        data.χ (morseBeltMapOnOpen hk c ε r data hε hεr'
          ⟨DifferentialGeometry.Topology.adjunctionMk (attachingInclusion k (m + 1 - k))
            (morseAttachingEmbedding hk c ε r data hε (le_of_lt hεr')) (Sum.inl d), hz'⟩)
      rw [morseHandleAdjunctionHomeoUnion_cell hk c ε r data hε hr (le_of_lt hεr') hcont d]
      change handleEmbedding hk c ε r data d =
        data.χ (morseBeltMapOnOpen hk c ε r data hε hεr'
          ⟨DifferentialGeometry.Topology.adjunctionMk (attachingInclusion k (m + 1 - k))
            (morseAttachingEmbedding hk c ε r data hε (le_of_lt hεr')) (Sum.inl d), hz'⟩)
      rw [morseBeltMapOnOpen_inl hk c ε r data hε hεr' d hz']
      rfl
  | inr x =>
      have hz' : DifferentialGeometry.Topology.adjunctionMk (attachingInclusion k (m + 1 - k))
          (morseAttachingEmbedding hk c ε r data hε (le_of_lt hεr')) (Sum.inr x) ∈
          morseBeltOpenSet hk c ε r data hε (le_of_lt hεr') := by
        simpa [DifferentialGeometry.Topology.adjunctionMk, ← hs] using z.2
      have hzeq : z = ⟨DifferentialGeometry.Topology.adjunctionMk
          (attachingInclusion k (m + 1 - k))
          (morseAttachingEmbedding hk c ε r data hε (le_of_lt hεr')) (Sum.inr x), hz'⟩ := by
        apply Subtype.ext
        simpa [DifferentialGeometry.Topology.adjunctionMk] using hs.symm
      rw [hzeq]
      change (morseHandleAdjunctionHomeoUnion hk c ε r data hε hr (le_of_lt hεr') hcont
          (Handle.lower (morseAttachingEmbedding hk c ε r data hε (le_of_lt hεr')) x)).1 =
        data.χ (morseBeltMapOnOpen hk c ε r data hε hεr'
          ⟨DifferentialGeometry.Topology.adjunctionMk (attachingInclusion k (m + 1 - k))
            (morseAttachingEmbedding hk c ε r data hε (le_of_lt hεr')) (Sum.inr x), hz'⟩)
      rw [morseHandleAdjunctionHomeoUnion_lower hk c ε r data hε hr (le_of_lt hεr') hcont x]
      change x.1 =
        data.χ (morseBeltMapOnOpen hk c ε r data hε hεr'
          ⟨DifferentialGeometry.Topology.adjunctionMk (attachingInclusion k (m + 1 - k))
            (morseAttachingEmbedding hk c ε r data hε (le_of_lt hεr')) (Sum.inr x), hz'⟩)
      rw [morseBeltMapOnOpen_inr hk c ε r data hε hεr' x hz']
      have hx : x ∈ morseBeltLowerSet hk c ε data := by
        have hmem : Sum.inr x ∈ (fun s : StandardHandle k (m + 1 - k) ⊕ SublevelSpace f (c - ε) =>
            DifferentialGeometry.Topology.adjunctionMk (attachingInclusion k (m + 1 - k))
              (morseAttachingEmbedding hk c ε r data hε (le_of_lt hεr')) s) ⁻¹'
            morseBeltOpenSet hk c ε r data hε (le_of_lt hεr') := by
          exact hz'
        rw [morseBeltOpenSet_preimage hk c ε r data hε hεr'] at hmem
        rcases hmem with hmem | hmem
        · rcases hmem with ⟨x', hx', hxx'⟩
          have hx'eq : x' = x := Sum.inr.inj hxx'
          simpa [hx'eq] using hx'
        · rcases hmem with ⟨d, hd, hdi⟩
          cases hdi
      have hxtgt : x.1 ∈ data.χ.target := by
        rcases hx with ⟨y, hy, hxy⟩
        simpa [hxy] using data.χ.map_source (data.closedBall_subset_source y (le_of_lt hy))
      exact (data.χ.right_inv hxtgt).symm

theorem morseBeltMapOnOpen_injective {m k : ℕ} (hk : k ≤ m + 1) (c ε r : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hε : 0 < ε) (hr : r ≠ 0) (hεr' : Real.sqrt (2 * ε + 2 * r ^ 2) < data.R)
    (hcont : Continuous f) :
    Function.Injective (morseBeltMapOnOpen hk c ε r data hε hεr') := by
  intro z w h
  let H : Handle.AdjunctionSpace k (m + 1 - k)
      (morseAttachingEmbedding hk c ε r data hε (le_of_lt hεr')) ≃ₜ
      {x : M // x ∈ sublevel f (c - ε) ∪ Set.range (handleEmbedding hk c ε r data)} :=
    morseHandleAdjunctionHomeoUnion hk c ε r data hε hr (le_of_lt hεr') hcont
  have hval : (morseBeltMapOnOpen hk c ε r data hε hεr' z : MorseModel (m + 1)) =
      (morseBeltMapOnOpen hk c ε r data hε hεr' w : MorseModel (m + 1)) := by
    exact congrArg Subtype.val h
  have hχ : data.χ (morseBeltMapOnOpen hk c ε r data hε hεr' z) =
      data.χ (morseBeltMapOnOpen hk c ε r data hε hεr' w) := by
    exact congrArg data.χ hval
  have hu : (H z.1).1 = (H w.1).1 := by
    dsimp [H]
    rw [morseHandleAdjunctionHomeoUnion_beltMap hk c ε r data hε hr hεr' hcont z,
      morseHandleAdjunctionHomeoUnion_beltMap hk c ε r data hε hr hεr' hcont w]
    exact hχ
  have hH : H z.1 = H w.1 := by
    apply Subtype.ext
    exact hu
  have hzw : z.1 = w.1 := H.injective hH
  exact Subtype.ext hzw

noncomputable def morseBeltImage {m k : ℕ} (hk : k ≤ m + 1) (c ε r : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f) :
    Set (morseUpperSublevel hk c r) :=
  {y : morseUpperSublevel hk c r |
    morseNorm (m + 1) y.1 < data.R ∧
      (morseNormalForm hk c y.1 ≤ c - ε ∨ y.1 ∈ modelHandle hk ε r)}

theorem morseBeltMapOnOpen_mem_image {m k : ℕ} (hk : k ≤ m + 1) (c ε r : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hε : 0 < ε) (hεr' : Real.sqrt (2 * ε + 2 * r ^ 2) < data.R)
    (z : {z' : Handle.AdjunctionSpace k (m + 1 - k)
      (morseAttachingEmbedding hk c ε r data hε (le_of_lt hεr')) //
        z' ∈ morseBeltOpenSet hk c ε r data hε (le_of_lt hεr')}) :
    morseBeltMapOnOpen hk c ε r data hε hεr' z ∈ morseBeltImage hk c ε r data := by
  rcases Quot.exists_rep z.1 with ⟨s, hs⟩
  cases s with
  | inl d =>
      have hz' : DifferentialGeometry.Topology.adjunctionMk (attachingInclusion k (m + 1 - k))
          (morseAttachingEmbedding hk c ε r data hε (le_of_lt hεr')) (Sum.inl d) ∈
          morseBeltOpenSet hk c ε r data hε (le_of_lt hεr') := by
        simpa [DifferentialGeometry.Topology.adjunctionMk, ← hs] using z.2
      have hd : morseNorm (m + 1) (modelHandleMap hk ε r d) < data.R := by
        have hmem : Sum.inl d ∈ (fun s : StandardHandle k (m + 1 - k) ⊕ SublevelSpace f (c - ε) =>
            DifferentialGeometry.Topology.adjunctionMk (attachingInclusion k (m + 1 - k))
              (morseAttachingEmbedding hk c ε r data hε (le_of_lt hεr')) s) ⁻¹'
            morseBeltOpenSet hk c ε r data hε (le_of_lt hεr') := by
          exact hz'
        rw [morseBeltOpenSet_preimage hk c ε r data hε hεr'] at hmem
        rcases hmem with hmem | hmem
        · rcases hmem with ⟨x, hx, hxi⟩
          cases hxi
        · rcases hmem with ⟨d', hd', hdd'⟩
          have hd'eq : d' = d := Sum.inl.inj hdd'
          simpa [hd'eq] using hd'
      have hzeq : z = ⟨DifferentialGeometry.Topology.adjunctionMk
          (attachingInclusion k (m + 1 - k))
          (morseAttachingEmbedding hk c ε r data hε (le_of_lt hεr')) (Sum.inl d), hz'⟩ := by
        apply Subtype.ext
        simpa [DifferentialGeometry.Topology.adjunctionMk] using hs.symm
      rw [hzeq]
      change morseNorm (m + 1) (morseBeltMapOnOpen hk c ε r data hε hεr'
          ⟨DifferentialGeometry.Topology.adjunctionMk (attachingInclusion k (m + 1 - k))
            (morseAttachingEmbedding hk c ε r data hε (le_of_lt hεr')) (Sum.inl d), hz'⟩ :
            MorseModel (m + 1)) < data.R ∧
        (morseNormalForm hk c (morseBeltMapOnOpen hk c ε r data hε hεr'
          ⟨DifferentialGeometry.Topology.adjunctionMk (attachingInclusion k (m + 1 - k))
            (morseAttachingEmbedding hk c ε r data hε (le_of_lt hεr')) (Sum.inl d), hz'⟩ :
              MorseModel (m + 1)) ≤ c - ε ∨
          (morseBeltMapOnOpen hk c ε r data hε hεr'
            ⟨DifferentialGeometry.Topology.adjunctionMk (attachingInclusion k (m + 1 - k))
              (morseAttachingEmbedding hk c ε r data hε (le_of_lt hεr')) (Sum.inl d), hz'⟩ :
              MorseModel (m + 1)) ∈ modelHandle hk ε r)
      rw [morseBeltMapOnOpen_inl hk c ε r data hε hεr' d hz']
      exact ⟨hd, Or.inr (modelHandleMap_mem hk ε r (le_of_lt hε) d)⟩
  | inr x =>
      have hz' : DifferentialGeometry.Topology.adjunctionMk (attachingInclusion k (m + 1 - k))
          (morseAttachingEmbedding hk c ε r data hε (le_of_lt hεr')) (Sum.inr x) ∈
          morseBeltOpenSet hk c ε r data hε (le_of_lt hεr') := by
        simpa [DifferentialGeometry.Topology.adjunctionMk, ← hs] using z.2
      have hx : x ∈ morseBeltLowerSet hk c ε data := by
        have hmem : Sum.inr x ∈ (fun s : StandardHandle k (m + 1 - k) ⊕ SublevelSpace f (c - ε) =>
            DifferentialGeometry.Topology.adjunctionMk (attachingInclusion k (m + 1 - k))
              (morseAttachingEmbedding hk c ε r data hε (le_of_lt hεr')) s) ⁻¹'
            morseBeltOpenSet hk c ε r data hε (le_of_lt hεr') := by
          exact hz'
        rw [morseBeltOpenSet_preimage hk c ε r data hε hεr'] at hmem
        rcases hmem with hmem | hmem
        · rcases hmem with ⟨x', hx', hxx'⟩
          have hx'eq : x' = x := Sum.inr.inj hxx'
          simpa [hx'eq] using hx'
        · rcases hmem with ⟨d, hd, hdi⟩
          cases hdi
      have hzeq : z = ⟨DifferentialGeometry.Topology.adjunctionMk
          (attachingInclusion k (m + 1 - k))
          (morseAttachingEmbedding hk c ε r data hε (le_of_lt hεr')) (Sum.inr x), hz'⟩ := by
        apply Subtype.ext
        simpa [DifferentialGeometry.Topology.adjunctionMk] using hs.symm
      rw [hzeq]
      change morseNorm (m + 1) (morseBeltMapOnOpen hk c ε r data hε hεr'
          ⟨DifferentialGeometry.Topology.adjunctionMk (attachingInclusion k (m + 1 - k))
            (morseAttachingEmbedding hk c ε r data hε (le_of_lt hεr')) (Sum.inr x), hz'⟩ :
            MorseModel (m + 1)) < data.R ∧
        (morseNormalForm hk c (morseBeltMapOnOpen hk c ε r data hε hεr'
          ⟨DifferentialGeometry.Topology.adjunctionMk (attachingInclusion k (m + 1 - k))
            (morseAttachingEmbedding hk c ε r data hε (le_of_lt hεr')) (Sum.inr x), hz'⟩ :
              MorseModel (m + 1)) ≤ c - ε ∨
          (morseBeltMapOnOpen hk c ε r data hε hεr'
            ⟨DifferentialGeometry.Topology.adjunctionMk (attachingInclusion k (m + 1 - k))
              (morseAttachingEmbedding hk c ε r data hε (le_of_lt hεr')) (Sum.inr x), hz'⟩ :
              MorseModel (m + 1)) ∈ modelHandle hk ε r)
      rcases hx with ⟨y, hy, hxy⟩
      have hsymm : data.χ.symm x.1 = y := by
        rw [← hxy]
        exact data.χ.left_inv (data.closedBall_subset_source y (le_of_lt hy))
      have hmNF : morseNormalForm hk c (data.χ.symm x.1) ≤ c - ε := by
        rw [hsymm]
        rw [← data.normalForm_on y (le_of_lt hy), hxy]
        exact x.2
      rw [morseBeltMapOnOpen_inr hk c ε r data hε hεr' x hz']
      exact ⟨by rw [hsymm]; exact hy, Or.inl hmNF⟩

theorem morseBeltMapOnOpen_image_subset {m k : ℕ} (hk : k ≤ m + 1) (c ε r : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hε : 0 < ε) (hεr' : Real.sqrt (2 * ε + 2 * r ^ 2) < data.R) (hr : 0 < r)
    (y : morseUpperSublevel hk c r) (hy : y ∈ morseBeltImage hk c ε r data) :
    ∃ z : {z' : Handle.AdjunctionSpace k (m + 1 - k)
      (morseAttachingEmbedding hk c ε r data hε (le_of_lt hεr')) //
        z' ∈ morseBeltOpenSet hk c ε r data hε (le_of_lt hεr')},
      morseBeltMapOnOpen hk c ε r data hε hεr' z = y := by
  rcases hy with ⟨hnorm, hy'⟩
  rcases hy' with hy' | hy'
  · have hsrc : y.1 ∈ data.χ.source := data.closedBall_subset_source y.1 (le_of_lt hnorm)
    have hsub : f (data.χ y.1) ≤ c - ε := by
      rw [data.normalForm_on y.1 (le_of_lt hnorm)]
      exact hy'
    let x : SublevelSpace f (c - ε) := ⟨data.χ y.1, hsub⟩
    have hx : x ∈ morseBeltLowerSet hk c ε data := by
      dsimp [morseBeltLowerSet, x]
      exact ⟨y.1, hnorm, rfl⟩
    refine ⟨⟨Handle.lower (morseAttachingEmbedding hk c ε r data hε (le_of_lt hεr')) x,
      Or.inl ⟨x, hx, rfl⟩⟩, ?_⟩
    apply Subtype.ext
    rw [morseBeltMapOnOpen_lower hk c ε r data hε hεr' x hx]
    dsimp [x]
    exact data.χ.left_inv hsrc
  · rw [← modelHandleMap_range hk ε r hε hr] at hy'
    rcases hy' with ⟨d, hd⟩
    have hd' : morseNorm (m + 1) (modelHandleMap hk ε r d) < data.R := by
      rw [hd]
      exact hnorm
    refine ⟨⟨Handle.cell (morseAttachingEmbedding hk c ε r data hε (le_of_lt hεr')) d,
      Or.inr ⟨d, hd', rfl⟩⟩, ?_⟩
    apply Subtype.ext
    rw [morseBeltMapOnOpen_cell hk c ε r data hε hεr' d hd']
    exact hd

theorem morseBeltMapOnOpen_range {m k : ℕ} (hk : k ≤ m + 1) (c ε r : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hε : 0 < ε) (hεr' : Real.sqrt (2 * ε + 2 * r ^ 2) < data.R) (hr : 0 < r) :
    Set.range (morseBeltMapOnOpen hk c ε r data hε hεr') =
      morseBeltImage hk c ε r data := by
  ext y
  constructor
  · intro hy
    rcases hy with ⟨z, rfl⟩
    exact morseBeltMapOnOpen_mem_image hk c ε r data hε hεr' z
  · intro hy
    exact morseBeltMapOnOpen_image_subset hk c ε r data hε hεr' hr y hy

/-! ## Inverting the handle map and retracting to the core -/

noncomputable def morseModelHandleMapHomeo {m k : ℕ} (hk : k ≤ m + 1) (ε r : ℝ)
    (hε : 0 < ε) (hr : 0 < r) :
    StandardHandle k (m + 1 - k) ≃ₜ {y : MorseModel (m + 1) // y ∈ modelHandle hk ε r} := by
  let f : StandardHandle k (m + 1 - k) ≃ {y : MorseModel (m + 1) // y ∈ modelHandle hk ε r} :=
    Equiv.ofBijective (fun p : StandardHandle k (m + 1 - k) =>
      ⟨modelHandleMap hk ε r p, modelHandleMap_mem hk ε r (le_of_lt hε) p⟩)
      (by
        constructor
        · intro p q h
          apply modelHandleMap_injective hk ε r hε (ne_of_gt hr)
          exact congrArg Subtype.val h
        · intro y
          have hy : y.1 ∈ Set.range (modelHandleMap hk ε r) := by
            simpa [← modelHandleMap_range hk ε r hε hr] using y.2
          rcases hy with ⟨p, hp⟩
          exact ⟨p, Subtype.ext hp⟩)
  have hfcont : Continuous f := by
    dsimp [f]
    exact Continuous.subtype_mk (continuous_modelHandleMap hk ε r) (fun p =>
      modelHandleMap_mem hk ε r (le_of_lt hε) p)
  exact Continuous.homeoOfEquivCompactToT2 (f := f) hfcont

theorem morseModelHandleMapHomeo_apply {m k : ℕ} (hk : k ≤ m + 1) (ε r : ℝ)
    (hε : 0 < ε) (hr : 0 < r) (p : StandardHandle k (m + 1 - k)) :
    (morseModelHandleMapHomeo hk ε r hε hr p : MorseModel (m + 1)) =
      modelHandleMap hk ε r p := by
  rfl

theorem morseModelHandleMapHomeo_symm_apply {m k : ℕ} (hk : k ≤ m + 1) (ε r : ℝ)
    (hε : 0 < ε) (hr : 0 < r) (y : {y : MorseModel (m + 1) // y ∈ modelHandle hk ε r}) :
    modelHandleMap hk ε r ((morseModelHandleMapHomeo hk ε r hε hr).symm y) = y.1 := by
  exact congrArg Subtype.val ((morseModelHandleMapHomeo hk ε r hε hr).apply_symm_apply y)

noncomputable def modelHandleMapRawSymm {n k : ℕ} (hk : k ≤ n) (ε r : ℝ)
    (y : MorseModel n) : StandardHandle k (n - k) :=
  (closedCellClamp k ((Real.sqrt (2 * ε + ‖posPart hk y‖ ^ 2))⁻¹ • negPart hk y),
    closedCellClamp (n - k) (r⁻¹ • posPart hk y))

theorem continuous_modelHandleMapRawSymm {n k : ℕ} (hk : k ≤ n) (ε r : ℝ) (hε : 0 < ε) :
    Continuous (modelHandleMapRawSymm hk ε r) := by
  change Continuous (fun y : MorseModel n =>
    (closedCellClamp k ((Real.sqrt (2 * ε + ‖posPart hk y‖ ^ 2))⁻¹ • negPart hk y),
      closedCellClamp (n - k) (r⁻¹ • posPart hk y)))
  refine Continuous.prodMk ?_ ?_
  · exact (continuous_closedCellClamp k).comp (by
      have hsqrt : Continuous (fun y : MorseModel n =>
          (Real.sqrt (2 * ε + ‖posPart hk y‖ ^ 2))⁻¹) := by
        refine Continuous.inv₀ ?_ (fun y => ?_)
        · exact Real.continuous_sqrt.comp (by
            have hnorm : Continuous (fun y : MorseModel n => ‖posPart hk y‖) :=
              continuous_norm.comp (continuous_posPart hk)
            have hpow : Continuous (fun y : MorseModel n => ‖posPart hk y‖ ^ 2) := hnorm.pow 2
            exact (continuous_const.add hpow : Continuous (fun y : MorseModel n =>
              2 * ε + ‖posPart hk y‖ ^ 2)))
        · exact ne_of_gt (by positivity : 0 < Real.sqrt (2 * ε + ‖posPart hk y‖ ^ 2))
      exact hsqrt.smul (continuous_negPart hk))
  · exact (continuous_closedCellClamp (n - k)).comp (by
      have hscalar : Continuous (fun _ : MorseModel n => (r⁻¹ : ℝ)) := continuous_const
      exact hscalar.smul (continuous_posPart hk))

theorem modelHandleMapRawSymm_map {n k : ℕ} (hk : k ≤ n) (ε r : ℝ)
    (hε : 0 < ε) (hr : 0 < r) (y : MorseModel n) (hy : y ∈ modelHandle hk ε r) :
    modelHandleMap hk ε r (modelHandleMapRawSymm hk ε r y) = y := by
  have hbnd₀ : ‖posPart hk y‖ ≤ r := by
    have h := (sq_le_sq.mp hy.1)
    simpa [abs_of_nonneg (norm_nonneg (posPart hk y)), abs_of_nonneg (le_of_lt hr)] using h
  have hbnd₁ : ‖(r⁻¹ • posPart hk y : EuclideanSpace ℝ (Fin (n - k)))‖ ≤ 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (le_of_lt hr))]
    rw [mul_comm, ← div_eq_mul_inv]
    exact (div_le_one hr).mpr hbnd₀
  have hbnd₂ : ‖negPart hk y‖ ≤ Real.sqrt (2 * ε + ‖posPart hk y‖ ^ 2) := by
    have h : |‖negPart hk y‖| ≤ |Real.sqrt (2 * ε + ‖posPart hk y‖ ^ 2)| := by
      exact sq_le_sq.mp (by
        rw [Real.sq_sqrt (by positivity : 0 ≤ 2 * ε + ‖posPart hk y‖ ^ 2)]
        nlinarith only [hy.2])
    simpa [abs_of_nonneg (norm_nonneg (negPart hk y)), abs_of_nonneg (Real.sqrt_nonneg _)] using h
  have hbnd₂' : ‖(Real.sqrt (2 * ε + ‖posPart hk y‖ ^ 2))⁻¹ • negPart hk y‖ ≤ 1 := by
    rw [norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (by positivity : 0 ≤ Real.sqrt (2 * ε + ‖posPart hk y‖ ^ 2)))]
    rw [mul_comm, ← div_eq_mul_inv]
    exact (div_le_one (by positivity : 0 < Real.sqrt (2 * ε + ‖posPart hk y‖ ^ 2))).mpr hbnd₂
  have hb : closedCellClamp (n - k) (r⁻¹ • posPart hk y) =
      (⟨r⁻¹ • posPart hk y, by exact hbnd₁⟩ : ClosedCell (n - k)) := by
    apply Subtype.ext
    dsimp [closedCellClamp]
    have hmax : max ‖(r⁻¹ • posPart hk y : EuclideanSpace ℝ (Fin (n - k)))‖ 1 = 1 := by
      rw [max_eq_right hbnd₁]
    rw [hmax, inv_one, one_smul]
  have ha : closedCellClamp k ((Real.sqrt (2 * ε + ‖posPart hk y‖ ^ 2))⁻¹ • negPart hk y) =
      (⟨(Real.sqrt (2 * ε + ‖posPart hk y‖ ^ 2))⁻¹ • negPart hk y, by exact hbnd₂'⟩ : ClosedCell k) := by
    apply Subtype.ext
    dsimp [closedCellClamp]
    have hmax : max ‖((Real.sqrt (2 * ε + ‖posPart hk y‖ ^ 2))⁻¹ • negPart hk y :
        EuclideanSpace ℝ (Fin k))‖ 1 = 1 := by
      rw [max_eq_right hbnd₂']
    rw [hmax, inv_one, one_smul]
  dsimp [modelHandleMapRawSymm]
  rw [hb, ha]
  dsimp [modelHandleMap]
  have hsqrt : Real.sqrt (2 * ε + r ^ 2 * ‖(r⁻¹ • posPart hk y : EuclideanSpace ℝ (Fin (n - k)))‖ ^ 2) =
      Real.sqrt (2 * ε + ‖posPart hk y‖ ^ 2) := by
    congr 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (le_of_lt hr))]
    field_simp [ne_of_gt hr]
  rw [hsqrt]
  have hscalar₁ : Real.sqrt (2 * ε + ‖posPart hk y‖ ^ 2) •
        ((Real.sqrt (2 * ε + ‖posPart hk y‖ ^ 2))⁻¹ • negPart hk y) = negPart hk y := by
    rw [smul_smul]
    rw [mul_inv_cancel₀ (ne_of_gt (by positivity : 0 < Real.sqrt (2 * ε + ‖posPart hk y‖ ^ 2)))]
    rw [one_smul]
  have hscalar₂ : r • (r⁻¹ • posPart hk y) = posPart hk y := by
    rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hr), one_smul]
  rw [hscalar₁, hscalar₂]
  exact recombine_decompose hk y

noncomputable def modelHandleCoreSet {n k : ℕ} (hk : k ≤ n) (ε r : ℝ) :
    Set {y : MorseModel n // y ∈ modelHandle hk ε r} :=
  {y : {y : MorseModel n // y ∈ modelHandle hk ε r} |
    y.1 ∈ modelHandleMap hk ε r '' (coreDisk k (n - k) : Set (StandardHandle k (n - k)))}

noncomputable def modelHandleCoreMap {n k : ℕ} (hk : k ≤ n) (ε r : ℝ)
    (y : MorseModel n) : MorseModel n :=
  modelHandleMap hk ε r ((coreRetract k (n - k)).retraction (modelHandleMapRawSymm hk ε r y))

noncomputable def modelHandleCoreHomotopyValue {n k : ℕ} (hk : k ≤ n) (ε r : ℝ)
    (q : unitInterval × MorseModel n) : MorseModel n :=
  modelHandleMap hk ε r ((coreRetract k (n - k)).homotopy (q.1, modelHandleMapRawSymm hk ε r q.2))

theorem modelHandleCoreHomotopyValue_zero {n k : ℕ} (hk : k ≤ n) (ε r : ℝ)
    (hε : 0 < ε) (hr : 0 < r) (y : MorseModel n) (hy : y ∈ modelHandle hk ε r) :
    modelHandleCoreHomotopyValue hk ε r (0, y) = y := by
  have hh : modelHandleCoreHomotopyValue hk ε r (0, y) =
      modelHandleMap hk ε r (modelHandleMapRawSymm hk ε r y) := by
    dsimp [modelHandleCoreHomotopyValue]
    exact congrArg (modelHandleMap hk ε r)
      ((coreRetract k (n - k)).homotopy.map_zero_left (modelHandleMapRawSymm hk ε r y))
  rw [hh]
  exact modelHandleMapRawSymm_map hk ε r hε hr y hy

theorem modelHandleCoreHomotopyValue_one {n k : ℕ} (hk : k ≤ n) (ε r : ℝ)
    (y : MorseModel n) :
    modelHandleCoreHomotopyValue hk ε r (1, y) = modelHandleCoreMap hk ε r y := by
  have hh : modelHandleCoreHomotopyValue hk ε r (1, y) =
      modelHandleMap hk ε r ((coreRetract k (n - k)).retraction (modelHandleMapRawSymm hk ε r y) : StandardHandle k (n - k)) := by
    dsimp [modelHandleCoreHomotopyValue]
    exact congrArg (modelHandleMap hk ε r)
      ((coreRetract k (n - k)).homotopy.map_one_left (modelHandleMapRawSymm hk ε r y))
  dsimp [modelHandleCoreMap]
  rw [hh]

theorem continuous_modelHandleCoreHomotopyValue {n k : ℕ} (hk : k ≤ n) (ε r : ℝ)
    (hε : 0 < ε) :
    Continuous (modelHandleCoreHomotopyValue hk ε r) := by
  change Continuous (fun q : unitInterval × MorseModel n =>
    modelHandleMap hk ε r ((coreRetract k (n - k)).homotopy (q.1, modelHandleMapRawSymm hk ε r q.2)))
  have hsnd : Continuous (fun q : unitInterval × MorseModel n => modelHandleMapRawSymm hk ε r q.2) :=
    (continuous_modelHandleMapRawSymm hk ε r hε).comp continuous_snd
  have hpair : Continuous (fun q : unitInterval × MorseModel n =>
      (q.1, modelHandleMapRawSymm hk ε r q.2)) :=
    continuous_fst.prodMk hsnd
  have hstep : Continuous (fun q : unitInterval × MorseModel n =>
      ((coreRetract k (n - k)).homotopy (q.1, modelHandleMapRawSymm hk ε r q.2) : StandardHandle k (n - k))) := by
    have hcoerce : Continuous (fun d : StandardHandle k (n - k) => d) := continuous_id
    exact hcoerce.comp ((coreRetract k (n - k)).homotopy.continuous.comp hpair)
  exact (continuous_modelHandleMap hk ε r).comp hstep

theorem modelHandleCoreMapRawSymm_eq {n k : ℕ} (hk : k ≤ n) (ε r : ℝ)
    (hε : 0 < ε) (hr : 0 < r) (d : StandardHandle k (n - k)) :
    modelHandleMapRawSymm hk ε r (modelHandleMap hk ε r d) = d := by
  have hmem : modelHandleMap hk ε r d ∈ modelHandle hk ε r :=
    modelHandleMap_mem hk ε r (le_of_lt hε) d
  have hback : modelHandleMap hk ε r (modelHandleMapRawSymm hk ε r (modelHandleMap hk ε r d)) =
      modelHandleMap hk ε r d :=
    modelHandleMapRawSymm_map hk ε r hε hr (modelHandleMap hk ε r d) hmem
  exact modelHandleMap_injective hk ε r hε (ne_of_gt hr) (by
    exact hback)

theorem modelHandleCoreHomotopyValue_fixed {n k : ℕ} (hk : k ≤ n) (ε r : ℝ)
    (hε : 0 < ε) (hr : 0 < r) (t : unitInterval) (y : MorseModel n)
    (hy : y ∈ modelHandleMap hk ε r '' (coreDisk k (n - k) : Set (StandardHandle k (n - k)))) :
    modelHandleCoreHomotopyValue hk ε r (t, y) = y := by
  rcases hy with ⟨d, hd, hdy⟩
  have hraw : modelHandleMapRawSymm hk ε r y = d := by
    rw [← hdy]
    exact modelHandleCoreMapRawSymm_eq hk ε r hε hr d
  have hfix : (coreRetract k (n - k)).homotopy (t, d) = d := by
    exact (coreRetract k (n - k)).homotopy.eq_fst t (by
      exact hd)
  dsimp [modelHandleCoreHomotopyValue]
  rw [hraw, hfix, hdy]

noncomputable def modelHandleCoreRetraction {n k : ℕ} (hk : k ≤ n) (ε r : ℝ)
    (hε : 0 < ε) :
    C({y : MorseModel n // y ∈ modelHandle hk ε r},
      {y : {y : MorseModel n // y ∈ modelHandle hk ε r} // y ∈ modelHandleCoreSet hk ε r}) := by
  let X : Type := {y : MorseModel n // y ∈ modelHandle hk ε r}
  have hmem : ∀ y : X, modelHandleCoreMap hk ε r y.1 ∈ modelHandle hk ε r := by
    intro y
    dsimp [modelHandleCoreMap]
    exact modelHandleMap_mem hk ε r (le_of_lt hε)
      ((coreRetract k (n - k)).retraction (modelHandleMapRawSymm hk ε r y.1))
  have hcore : ∀ y : X, modelHandleCoreMap hk ε r y.1 ∈
      modelHandleMap hk ε r '' (coreDisk k (n - k) : Set (StandardHandle k (n - k))) := by
    intro y
    dsimp [modelHandleCoreMap]
    refine ⟨(coreRetract k (n - k)).retraction (modelHandleMapRawSymm hk ε r y.1), ?_, rfl⟩
    exact ((coreRetract k (n - k)).retraction (modelHandleMapRawSymm hk ε r y.1)).2
  have hcont : Continuous (fun y : X => modelHandleCoreMap hk ε r y.1) := by
    have hinner : Continuous (fun y : X =>
        ((coreRetract k (n - k)).retraction (modelHandleMapRawSymm hk ε r y.1) : StandardHandle k (n - k))) := by
      have hcoerce : Continuous (fun d : coreDisk k (n - k) => (d : StandardHandle k (n - k))) :=
        continuous_subtype_val
      exact hcoerce.comp (((coreRetract k (n - k)).retraction.continuous.comp
        (continuous_modelHandleMapRawSymm hk ε r hε)).comp continuous_subtype_val)
    exact (continuous_modelHandleMap hk ε r).comp hinner
  exact ContinuousMap.mk (fun y : X => ⟨⟨modelHandleCoreMap hk ε r y.1, hmem y⟩, hcore y⟩)
    (Continuous.subtype_mk (Continuous.subtype_mk hcont hmem) hcore)

theorem modelHandleMap_core_eq_cellMap {n k : ℕ} (hk : k ≤ n) (ε r : ℝ)
    (x : ClosedCell k) :
    modelHandleMap hk ε r (x, (⟨(0 : EuclideanSpace ℝ (Fin (n - k))), by simp⟩ : ClosedCell (n - k))) =
      cellMap (Real.sqrt (2 * ε)) (x : EuclideanSpace ℝ (Fin k)) := by
  have hsqrt : Real.sqrt (2 * ε + r ^ 2 * ‖(0 : EuclideanSpace ℝ (Fin (n - k)))‖ ^ 2) =
      Real.sqrt (2 * ε) := by
    simp
  dsimp [modelHandleMap, cellMap]
  rw [hsqrt]
  ext i
  by_cases h : i.val < k
  · simp [cellMap, h, recombine]
  · simp [cellMap, h, recombine]

theorem modelHandleMap_coreDisk_image_eq {n k : ℕ} (hk : k ≤ n) (ε r : ℝ) :
    modelHandleMap hk ε r '' (coreDisk k (n - k) : Set (StandardHandle k (n - k))) =
      Set.range (fun x : ClosedCell k => cellMap (Real.sqrt (2 * ε)) (x : EuclideanSpace ℝ (Fin k))) := by
  ext y
  constructor
  · intro hy
    rcases hy with ⟨d, hd, hdy⟩
    have hx0 : (d.2 : EuclideanSpace ℝ (Fin (n - k))) = 0 := by
      have hx0' : d.2 = closedCellCenter (n - k) := by
        simpa [coreDisk] using hd
      have hval : (closedCellCenter (n - k) : EuclideanSpace ℝ (Fin (n - k))) = 0 := rfl
      simp [hx0', hval]
    let x : ClosedCell k := d.1
    have hd_eq : d = (x, closedCellCenter (n - k)) := by
      apply Prod.ext
      · rfl
      · apply Subtype.ext
        exact hx0
    refine ⟨x, ?_⟩
    calc
      cellMap (Real.sqrt (2 * ε)) (x : EuclideanSpace ℝ (Fin k)) = modelHandleMap hk ε r d := by
        rw [hd_eq]
        exact (modelHandleMap_core_eq_cellMap hk ε r x).symm
      _ = y := hdy
  · intro hy
    rcases hy with ⟨x, hx⟩
    let d : StandardHandle k (n - k) :=
      (x, (⟨(0 : EuclideanSpace ℝ (Fin (n - k))), by simp⟩ : ClosedCell (n - k)))
    refine ⟨d, ?_, ?_⟩
    · dsimp [d, coreDisk, closedCellCenter]
    · dsimp [d]
      exact (modelHandleMap_core_eq_cellMap hk ε r x).trans hx

noncomputable def modelHandleCoreHomotopy {n k : ℕ} (hk : k ≤ n) (ε r : ℝ)
    (hε : 0 < ε) (hr : 0 < r) :
    ContinuousMap.HomotopyRel (ContinuousMap.id {y : MorseModel n // y ∈ modelHandle hk ε r})
      (((ContinuousMap.id {y : MorseModel n // y ∈ modelHandle hk ε r}).restrict (modelHandleCoreSet hk ε r)).comp
        (modelHandleCoreRetraction hk ε r hε)) (modelHandleCoreSet hk ε r) := by
  let X : Type := {y : MorseModel n // y ∈ modelHandle hk ε r}
  let A : Set X := modelHandleCoreSet hk ε r
  let H : C(unitInterval × X, X) := by
    refine ⟨fun q => ⟨modelHandleCoreHomotopyValue hk ε r (q.1, q.2.1), ?_⟩, ?_⟩
    · dsimp [modelHandleCoreHomotopyValue]
      exact modelHandleMap_mem hk ε r (le_of_lt hε)
        ((coreRetract k (n - k)).homotopy (q.1, modelHandleMapRawSymm hk ε r q.2.1))
    · have hcont : Continuous (fun q : unitInterval × X => modelHandleCoreHomotopyValue hk ε r (q.1, q.2.1)) := by
        have hstep := continuous_modelHandleCoreHomotopyValue hk ε r hε
        have hpair : Continuous (fun q : unitInterval × X => (q.1, q.2.1)) :=
          continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
        exact hstep.comp hpair
      exact Continuous.subtype_mk hcont (fun q => by
        dsimp [modelHandleCoreHomotopyValue]
        exact modelHandleMap_mem hk ε r (le_of_lt hε)
          ((coreRetract k (n - k)).homotopy (q.1, modelHandleMapRawSymm hk ε r q.2.1)))
  refine ⟨⟨H, ?_, ?_⟩, ?_⟩
  · intro x
    apply Subtype.ext
    change modelHandleCoreHomotopyValue hk ε r (0, x.1) = x.1
    exact modelHandleCoreHomotopyValue_zero hk ε r hε hr x.1 x.2
  · intro x
    apply Subtype.ext
    change modelHandleCoreHomotopyValue hk ε r (1, x.1) = (modelHandleCoreRetraction hk ε r hε x : X).1
    dsimp [modelHandleCoreRetraction, modelHandleCoreMap]
    exact modelHandleCoreHomotopyValue_one hk ε r x.1
  · intro t x hx
    apply Subtype.ext
    change modelHandleCoreHomotopyValue hk ε r (t, x.1) = x.1
    exact modelHandleCoreHomotopyValue_fixed hk ε r hε hr t x.1 (by
      exact hx)

noncomputable def modelHandleCoreRetract {n k : ℕ} (hk : k ≤ n) (ε r : ℝ)
    (hε : 0 < ε) (hr : 0 < r) :
    StrongDeformationRetract (modelHandleCoreSet hk ε r) where
  retraction := modelHandleCoreRetraction hk ε r hε
  homotopy := modelHandleCoreHomotopy hk ε r hε hr

theorem modelHandleMapRawSymm_eq_symm {m k : ℕ} (hk : k ≤ m + 1) (ε r : ℝ)
    (hε : 0 < ε) (hr : 0 < r) (y : MorseModel (m + 1)) (hy : y ∈ modelHandle hk ε r) :
    modelHandleMapRawSymm hk ε r y =
      (morseModelHandleMapHomeo hk ε r hε hr).symm ⟨y, hy⟩ := by
  apply modelHandleMap_injective hk ε r hε (ne_of_gt hr)
  rw [modelHandleMapRawSymm_map hk ε r hε hr y hy]
  exact (morseModelHandleMapHomeo_symm_apply hk ε r hε hr ⟨y, hy⟩).symm

/-! ## The inverse belt map -/

noncomputable def morseBeltCellMapClamped {m k : ℕ} (hk : k ≤ m + 1) (c ε r : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hε : 0 < ε) (hεr' : Real.sqrt (2 * ε + 2 * r ^ 2) < data.R)
    (y : {y' : morseUpperSublevel hk c r // y' ∈ morseBeltImage hk c ε r data}) :
    {z : Handle.AdjunctionSpace k (m + 1 - k)
      (morseAttachingEmbedding hk c ε r data hε (le_of_lt hεr')) //
        z ∈ morseBeltOpenSet hk c ε r data hε (le_of_lt hεr')} := by
  let d : StandardHandle k (m + 1 - k) := modelHandleMapRawSymm hk ε r (y.1 : MorseModel (m + 1))
  have hd : morseNorm (m + 1) (modelHandleMap hk ε r d) < data.R := by
    dsimp [d]
    exact lt_of_le_of_lt (modelHandleMap_norm_le hk ε r (le_of_lt hε)
      (modelHandleMapRawSymm hk ε r (y.1 : MorseModel (m + 1)))) hεr'
  exact ⟨Handle.cell (morseAttachingEmbedding hk c ε r data hε (le_of_lt hεr')) d,
    Or.inr ⟨d, hd, rfl⟩⟩

theorem continuous_morseBeltCellMapClamped {m k : ℕ} (hk : k ≤ m + 1) (c ε r : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hε : 0 < ε) (hεr' : Real.sqrt (2 * ε + 2 * r ^ 2) < data.R) :
    Continuous (morseBeltCellMapClamped hk c ε r data hε hεr') := by
  have hproj : Continuous (fun y : {y' : morseUpperSublevel hk c r // y' ∈ morseBeltImage hk c ε r data} =>
      (y.1 : MorseModel (m + 1))) := by
    exact continuous_subtype_val.comp continuous_subtype_val
  have hraw : Continuous (modelHandleMapRawSymm hk ε r) := by
    refine Continuous.prodMk ?_ ?_
    · exact (continuous_closedCellClamp k).comp (by
        have hsqrt : Continuous (fun y : MorseModel (m + 1) =>
            (Real.sqrt (2 * ε + ‖posPart hk y‖ ^ 2))⁻¹) := by
          refine Continuous.inv₀ ?_ (fun y => ?_)
          · exact Real.continuous_sqrt.comp (by
              have hnorm : Continuous (fun y : MorseModel (m + 1) => ‖posPart hk y‖) :=
                continuous_norm.comp (continuous_posPart hk)
              have hpow : Continuous (fun y : MorseModel (m + 1) => ‖posPart hk y‖ ^ 2) := hnorm.pow 2
              exact (continuous_const.add hpow : Continuous (fun y : MorseModel (m + 1) =>
                2 * ε + ‖posPart hk y‖ ^ 2)))
          · exact ne_of_gt (by positivity : 0 < Real.sqrt (2 * ε + ‖posPart hk y‖ ^ 2))
        exact hsqrt.smul (continuous_negPart hk))
    · exact (continuous_closedCellClamp (m + 1 - k)).comp (by
        have hscalar : Continuous (fun _ : MorseModel (m + 1) => (r⁻¹ : ℝ)) := continuous_const
        exact hscalar.smul (continuous_posPart hk))
  have hmain : Continuous (fun y : {y' : morseUpperSublevel hk c r // y' ∈ morseBeltImage hk c ε r data} =>
      Handle.cell (morseAttachingEmbedding hk c ε r data hε (le_of_lt hεr'))
        (modelHandleMapRawSymm hk ε r (y.1 : MorseModel (m + 1)))) := by
    exact (continuous_cell (morseAttachingEmbedding hk c ε r data hε (le_of_lt hεr'))).comp (hraw.comp hproj)
  exact Continuous.subtype_mk hmain (fun y => Or.inr ⟨modelHandleMapRawSymm hk ε r (y.1 : MorseModel (m + 1)), by
    exact lt_of_le_of_lt (modelHandleMap_norm_le hk ε r (le_of_lt hε)
      (modelHandleMapRawSymm hk ε r (y.1 : MorseModel (m + 1)))) hεr', rfl⟩)

noncomputable def morseBeltMapOnOpenInv {m k : ℕ} (hk : k ≤ m + 1) (c ε r : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hε : 0 < ε) (hεr' : Real.sqrt (2 * ε + 2 * r ^ 2) < data.R) (hr : 0 < r)
    (y : {y' : morseUpperSublevel hk c r // y' ∈ morseBeltImage hk c ε r data}) :
    {z : Handle.AdjunctionSpace k (m + 1 - k)
      (morseAttachingEmbedding hk c ε r data hε (le_of_lt hεr')) //
        z ∈ morseBeltOpenSet hk c ε r data hε (le_of_lt hεr')} := by
  classical
  by_cases hy' : morseNormalForm hk c (y.1 : MorseModel (m + 1)) ≤ c - ε
  · have hsrc : (y.1 : MorseModel (m + 1)) ∈ data.χ.source :=
      data.closedBall_subset_source (y.1 : MorseModel (m + 1)) (le_of_lt y.2.1)
    have hsub : f (data.χ (y.1 : MorseModel (m + 1))) ≤ c - ε := by
      rw [data.normalForm_on (y.1 : MorseModel (m + 1)) (le_of_lt y.2.1)]
      exact hy'
    let x : SublevelSpace f (c - ε) := ⟨data.χ (y.1 : MorseModel (m + 1)), hsub⟩
    have hx : x ∈ morseBeltLowerSet hk c ε data := by
      dsimp [morseBeltLowerSet, x]
      exact ⟨(y.1 : MorseModel (m + 1)), y.2.1, rfl⟩
    exact ⟨Handle.lower (morseAttachingEmbedding hk c ε r data hε (le_of_lt hεr')) x,
      Or.inl ⟨x, hx, rfl⟩⟩
  · have hcell : (y.1 : MorseModel (m + 1)) ∈ modelHandle hk ε r := by
      rcases y.2.2 with hlow | hc'
      · exact False.elim (hy' hlow)
      · exact hc'
    let d : StandardHandle k (m + 1 - k) :=
      (morseModelHandleMapHomeo hk ε r hε hr).symm ⟨(y.1 : MorseModel (m + 1)), hcell⟩
    have hd : morseNorm (m + 1) (modelHandleMap hk ε r d) < data.R := by
      dsimp [d]
      rw [morseModelHandleMapHomeo_symm_apply hk ε r hε hr]
      exact y.2.1
    exact ⟨Handle.cell (morseAttachingEmbedding hk c ε r data hε (le_of_lt hεr')) d,
      Or.inr ⟨d, hd, rfl⟩⟩

theorem morseBeltMapOnOpen_right_inv {m k : ℕ} (hk : k ≤ m + 1) (c ε r : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hε : 0 < ε) (hεr' : Real.sqrt (2 * ε + 2 * r ^ 2) < data.R) (hr : 0 < r)
    (y : {y' : morseUpperSublevel hk c r // y' ∈ morseBeltImage hk c ε r data}) :
    morseBeltMapOnOpen hk c ε r data hε hεr' (morseBeltMapOnOpenInv hk c ε r data hε hεr' hr y) =
      y := by
  classical
  dsimp [morseBeltMapOnOpenInv]
  by_cases hy' : morseNormalForm hk c (y.1 : MorseModel (m + 1)) ≤ c - ε
  · rw [dite_eq_left hy']
    let x : SublevelSpace f (c - ε) := ⟨data.χ (y.1 : MorseModel (m + 1)), by
      change f (data.χ (y.1 : MorseModel (m + 1))) ≤ c - ε
      rw [data.normalForm_on (y.1 : MorseModel (m + 1)) (le_of_lt y.2.1)]
      exact hy'⟩
    have hx : x ∈ morseBeltLowerSet hk c ε data := by
      dsimp [morseBeltLowerSet, x]
      exact ⟨(y.1 : MorseModel (m + 1)), y.2.1, rfl⟩
    apply Subtype.ext
    change (morseBeltMapOnOpen hk c ε r data hε hεr'
      ⟨Handle.lower (morseAttachingEmbedding hk c ε r data hε (le_of_lt hεr'))
        x, Or.inl ⟨x, hx, rfl⟩⟩ :
          MorseModel (m + 1)) = (y.1 : MorseModel (m + 1))
    rw [morseBeltMapOnOpen_lower hk c ε r data hε hεr' x hx]
    dsimp [x]
    exact data.χ.left_inv (data.closedBall_subset_source (y.1 : MorseModel (m + 1)) (le_of_lt y.2.1))
  · rw [dite_eq_right hy']
    have hc' : (y.1 : MorseModel (m + 1)) ∈ modelHandle hk ε r := by
      rcases y.2.2 with hlow | hc'
      · exact False.elim (hy' hlow)
      · exact hc'
    let d : StandardHandle k (m + 1 - k) :=
      (morseModelHandleMapHomeo hk ε r hε hr).symm ⟨(y.1 : MorseModel (m + 1)), hc'⟩
    have hd : morseNorm (m + 1) (modelHandleMap hk ε r d) < data.R := by
      dsimp [d]
      rw [morseModelHandleMapHomeo_symm_apply hk ε r hε hr]
      exact y.2.1
    apply Subtype.ext
    change (morseBeltMapOnOpen hk c ε r data hε hεr'
      ⟨Handle.cell (morseAttachingEmbedding hk c ε r data hε (le_of_lt hεr')) d,
        Or.inr ⟨d, hd, rfl⟩⟩ :
          MorseModel (m + 1)) = (y.1 : MorseModel (m + 1))
    rw [morseBeltMapOnOpen_cell hk c ε r data hε hεr' d hd]
    dsimp [d]
    exact morseModelHandleMapHomeo_symm_apply hk ε r hε hr
      ⟨(y.1 : MorseModel (m + 1)), hc'⟩

theorem morseBeltMapOnOpen_left_inv {m k : ℕ} (hk : k ≤ m + 1) (c ε r : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hε : 0 < ε) (hεr' : Real.sqrt (2 * ε + 2 * r ^ 2) < data.R) (hr : 0 < r)
    (hcont : Continuous f)
    (z : {z' : Handle.AdjunctionSpace k (m + 1 - k)
      (morseAttachingEmbedding hk c ε r data hε (le_of_lt hεr')) //
        z' ∈ morseBeltOpenSet hk c ε r data hε (le_of_lt hεr')}) :
    morseBeltMapOnOpenInv hk c ε r data hε hεr' hr
      ⟨morseBeltMapOnOpen hk c ε r data hε hεr' z,
        morseBeltMapOnOpen_mem_image hk c ε r data hε hεr' z⟩ = z := by
  apply morseBeltMapOnOpen_injective hk c ε r data hε (ne_of_gt hr) hεr' hcont
  simpa using (morseBeltMapOnOpen_right_inv hk c ε r data hε hεr' hr
    ⟨morseBeltMapOnOpen hk c ε r data hε hεr' z,
      morseBeltMapOnOpen_mem_image hk c ε r data hε hεr' z⟩)

noncomputable def morseBeltLowerMap {m k : ℕ} (hk : k ≤ m + 1) (c ε r : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hε : 0 < ε) (hεr' : Real.sqrt (2 * ε + 2 * r ^ 2) < data.R)
    (y : {y' : morseUpperSublevel hk c r // y' ∈ morseBeltImage hk c ε r data})
    (hy : morseNormalForm hk c (y.1 : MorseModel (m + 1)) ≤ c - ε) :
    {z : Handle.AdjunctionSpace k (m + 1 - k)
      (morseAttachingEmbedding hk c ε r data hε (le_of_lt hεr')) //
        z ∈ morseBeltOpenSet hk c ε r data hε (le_of_lt hεr')} :=
  ⟨Handle.lower (morseAttachingEmbedding hk c ε r data hε (le_of_lt hεr'))
    (⟨data.χ (y.1 : MorseModel (m + 1)), by
      change f (data.χ (y.1 : MorseModel (m + 1))) ≤ c - ε
      rw [data.normalForm_on (y.1 : MorseModel (m + 1)) (le_of_lt y.2.1)]
      exact hy⟩ : SublevelSpace f (c - ε)),
    Or.inl ⟨⟨data.χ (y.1 : MorseModel (m + 1)), by
      change f (data.χ (y.1 : MorseModel (m + 1))) ≤ c - ε
      rw [data.normalForm_on (y.1 : MorseModel (m + 1)) (le_of_lt y.2.1)]
      exact hy⟩, by
        dsimp [morseBeltLowerSet]
        exact ⟨(y.1 : MorseModel (m + 1)), y.2.1, rfl⟩, rfl⟩⟩

noncomputable def morseBeltCellMap {m k : ℕ} (hk : k ≤ m + 1) (c ε r : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hε : 0 < ε) (hεr' : Real.sqrt (2 * ε + 2 * r ^ 2) < data.R) (hr : 0 < r)
    (y : {y' : morseUpperSublevel hk c r // y' ∈ morseBeltImage hk c ε r data})
    (hy : (y.1 : MorseModel (m + 1)) ∈ modelHandle hk ε r) :
    {z : Handle.AdjunctionSpace k (m + 1 - k)
      (morseAttachingEmbedding hk c ε r data hε (le_of_lt hεr')) //
        z ∈ morseBeltOpenSet hk c ε r data hε (le_of_lt hεr')} := by
  let d : StandardHandle k (m + 1 - k) :=
    (morseModelHandleMapHomeo hk ε r hε hr).symm ⟨(y.1 : MorseModel (m + 1)), hy⟩
  have hd : morseNorm (m + 1) (modelHandleMap hk ε r d) < data.R := by
    dsimp [d]
    rw [morseModelHandleMapHomeo_symm_apply hk ε r hε hr]
    exact y.2.1
  exact ⟨Handle.cell (morseAttachingEmbedding hk c ε r data hε (le_of_lt hεr')) d,
    Or.inr ⟨d, hd, rfl⟩⟩

theorem morseBeltMapOnOpen_inv_eq_lower {m k : ℕ} (hk : k ≤ m + 1) (c ε r : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hε : 0 < ε) (hεr' : Real.sqrt (2 * ε + 2 * r ^ 2) < data.R) (hr : 0 < r)
    (y : {y' : morseUpperSublevel hk c r // y' ∈ morseBeltImage hk c ε r data})
    (hy : morseNormalForm hk c (y.1 : MorseModel (m + 1)) ≤ c - ε) :
    morseBeltMapOnOpenInv hk c ε r data hε hεr' hr y =
      morseBeltLowerMap hk c ε r data hε hεr' y hy := by
  classical
  dsimp [morseBeltMapOnOpenInv, morseBeltLowerMap]
  rw [dite_eq_left hy]

theorem continuousOn_morseBeltMapOnOpen_inv_lower {m k : ℕ} (hk : k ≤ m + 1) (c ε r : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hε : 0 < ε) (hεr' : Real.sqrt (2 * ε + 2 * r ^ 2) < data.R) (hr : 0 < r) :
    ContinuousOn (morseBeltMapOnOpenInv hk c ε r data hε hεr' hr)
      {y : {y' : morseUpperSublevel hk c r // y' ∈ morseBeltImage hk c ε r data} |
        morseNormalForm hk c (y.1 : MorseModel (m + 1)) ≤ c - ε} := by
  let S : Set {y' : morseUpperSublevel hk c r // y' ∈ morseBeltImage hk c ε r data} :=
    {y : {y' : morseUpperSublevel hk c r // y' ∈ morseBeltImage hk c ε r data} |
      morseNormalForm hk c (y.1 : MorseModel (m + 1)) ≤ c - ε}
  let g : S → {z : Handle.AdjunctionSpace k (m + 1 - k)
      (morseAttachingEmbedding hk c ε r data hε (le_of_lt hεr')) //
        z ∈ morseBeltOpenSet hk c ε r data hε (le_of_lt hεr')} :=
    fun y => morseBeltLowerMap hk c ε r data hε hεr'
      (y : {y' : morseUpperSublevel hk c r // y' ∈ morseBeltImage hk c ε r data}) y.2
  have hmain : Continuous (fun y : S => data.χ (y.1.1 : MorseModel (m + 1))) := by
    have hinner : Continuous (fun y : S => (y.1.1 : MorseModel (m + 1))) := by
      exact continuous_subtype_val.comp (continuous_subtype_val.comp continuous_subtype_val)
    have hmaps : Set.MapsTo (fun y : S => (y.1.1 : MorseModel (m + 1))) Set.univ data.χ.source := by
      intro y hy
      exact data.closedBall_subset_source (y.1.1 : MorseModel (m + 1)) (le_of_lt y.1.2.1)
    exact (continuousOn_univ.mp (data.χ.continuousOn_toFun.comp hinner.continuousOn hmaps))
  have hmain2 : Continuous (fun y : S =>
      Handle.lower (morseAttachingEmbedding hk c ε r data hε (le_of_lt hεr'))
        (⟨data.χ (y.1.1 : MorseModel (m + 1)), by
          change f (data.χ (y.1.1 : MorseModel (m + 1))) ≤ c - ε
          rw [data.normalForm_on (y.1.1 : MorseModel (m + 1)) (le_of_lt y.1.2.1)]
          exact y.2⟩ : SublevelSpace f (c - ε))) := by
    exact (continuous_lower (morseAttachingEmbedding hk c ε r data hε (le_of_lt hεr'))).comp
      (Continuous.subtype_mk hmain (fun y => by
        change f (data.χ (y.1.1 : MorseModel (m + 1))) ≤ c - ε
        rw [data.normalForm_on (y.1.1 : MorseModel (m + 1)) (le_of_lt y.1.2.1)]
        exact y.2))
  have hg : Continuous g := by
    dsimp [g]
    exact Continuous.subtype_mk hmain2 (fun y => Or.inl ⟨⟨data.χ (y.1.1 : MorseModel (m + 1)), by
      change f (data.χ (y.1.1 : MorseModel (m + 1))) ≤ c - ε
      rw [data.normalForm_on (y.1.1 : MorseModel (m + 1)) (le_of_lt y.1.2.1)]
      exact y.2⟩, by
        dsimp [morseBeltLowerSet]
        exact ⟨(y.1.1 : MorseModel (m + 1)), y.1.2.1, rfl⟩, rfl⟩)
  have hmain : ContinuousOn (fun y : S =>
      morseBeltMapOnOpenInv hk c ε r data hε hεr' hr
        (y : {y' : morseUpperSublevel hk c r // y' ∈ morseBeltImage hk c ε r data})) Set.univ := by
    refine (continuousOn_congr (s := Set.univ)
      (g := fun y : S => morseBeltMapOnOpenInv hk c ε r data hε hεr' hr
        (y : {y' : morseUpperSublevel hk c r // y' ∈ morseBeltImage hk c ε r data}))
      (f := g) ?_).mpr hg.continuousOn
    intro y hy
    dsimp [g]
    exact morseBeltMapOnOpen_inv_eq_lower hk c ε r data hε hεr' hr
      (y : {y' : morseUpperSublevel hk c r // y' ∈ morseBeltImage hk c ε r data}) y.2
  rw [continuousOn_iff_continuous_domRestrict]
  exact (continuousOn_univ.mp hmain).congr (fun y => by rfl)

theorem morseBeltMapOnOpen_inv_eq_cell_strict {m k : ℕ} (hk : k ≤ m + 1) (c ε r : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hε : 0 < ε) (hεr' : Real.sqrt (2 * ε + 2 * r ^ 2) < data.R) (hr : 0 < r)
    (y : {y' : morseUpperSublevel hk c r // y' ∈ morseBeltImage hk c ε r data})
    (hy : (y.1 : MorseModel (m + 1)) ∈ modelHandle hk ε r)
    (hgt : c - ε < morseNormalForm hk c (y.1 : MorseModel (m + 1))) :
    morseBeltMapOnOpenInv hk c ε r data hε hεr' hr y =
      morseBeltCellMap hk c ε r data hε hεr' hr y hy := by
  classical
  dsimp [morseBeltMapOnOpenInv, morseBeltCellMap]
  rw [dite_eq_right (not_le_of_gt hgt)]

theorem morseBeltCellMap_eq_lower {m k : ℕ} (hk : k ≤ m + 1) (c ε r : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hε : 0 < ε) (hεr' : Real.sqrt (2 * ε + 2 * r ^ 2) < data.R) (hr : 0 < r)
    (y : {y' : morseUpperSublevel hk c r // y' ∈ morseBeltImage hk c ε r data})
    (hy : (y.1 : MorseModel (m + 1)) ∈ modelHandle hk ε r)
    (hbound : morseNormalForm hk c (y.1 : MorseModel (m + 1)) = c - ε) :
    morseBeltCellMap hk c ε r data hε hεr' hr y hy =
      morseBeltLowerMap hk c ε r data hε hεr' y (le_of_eq hbound) := by
  let d : StandardHandle k (m + 1 - k) :=
    (morseModelHandleMapHomeo hk ε r hε hr).symm ⟨(y.1 : MorseModel (m + 1)), hy⟩
  have hd : morseNorm (m + 1) (modelHandleMap hk ε r d) < data.R := by
    dsimp [d]
    rw [morseModelHandleMapHomeo_symm_apply hk ε r hε hr]
    exact y.2.1
  have hy' : (y.1 : MorseModel (m + 1)) ∈ Set.range (modelHandleMap hk ε r) := by
    simpa [← modelHandleMap_range hk ε r hε hr] using hy
  rcases hy' with ⟨d₀, hd₀⟩
  have hd₀n : ‖(d₀.1 : EuclideanSpace ℝ (Fin k))‖ = 1 := by
    have hf : morseNormalForm hk c (modelHandleMap hk ε r d₀) = c - ε := by
      rw [hd₀]
      exact hbound
    exact (modelHandleMap_f_eq_lower_iff hk c ε r hε d₀).1 hf
  let u₀ : CellBoundary k := ⟨(d₀.1 : EuclideanSpace ℝ (Fin k)), hd₀n⟩
  let a₀ : AttachingRegion k (m + 1 - k) := (u₀, d₀.2)
  have hd₀i : d₀ = attachingInclusion k (m + 1 - k) a₀ := by
    dsimp [a₀, u₀]
    apply Prod.ext
    · apply Subtype.ext
      rfl
    · rfl
  have hd_eq : d = d₀ := by
    dsimp [d]
    calc
      (morseModelHandleMapHomeo hk ε r hε hr).symm ⟨(y.1 : MorseModel (m + 1)), hy⟩ =
          (morseModelHandleMapHomeo hk ε r hε hr).symm
            ⟨modelHandleMap hk ε r d₀, modelHandleMap_mem hk ε r (le_of_lt hε) d₀⟩ := by
        congr 1
        apply Subtype.ext
        exact hd₀.symm
      _ = (morseModelHandleMapHomeo hk ε r hε hr).symm
            ((morseModelHandleMapHomeo hk ε r hε hr) d₀) := by
        rfl
      _ = d₀ := (morseModelHandleMapHomeo hk ε r hε hr).symm_apply_apply d₀
  have hφ : (morseAttachingEmbedding hk c ε r data hε (le_of_lt hεr') a₀ : M) =
      data.χ (y.1 : MorseModel (m + 1)) := by
    rw [morseAttachingEmbedding_eq_handleEmbedding hk c ε r data hε (le_of_lt hεr') a₀]
    change data.χ (modelHandleMap hk ε r (attachingInclusion k (m + 1 - k) a₀)) =
      data.χ (y.1 : MorseModel (m + 1))
    simp [← hd₀i, hd₀]
  have hcell : Handle.cell (morseAttachingEmbedding hk c ε r data hε (le_of_lt hεr')) d =
      Handle.lower (morseAttachingEmbedding hk c ε r data hε (le_of_lt hεr'))
        (⟨data.χ (y.1 : MorseModel (m + 1)), by
          change f (data.χ (y.1 : MorseModel (m + 1))) ≤ c - ε
          rw [data.normalForm_on (y.1 : MorseModel (m + 1)) (le_of_lt y.2.1)]
          exact le_of_eq hbound⟩ : SublevelSpace f (c - ε)) := by
    calc
      Handle.cell (morseAttachingEmbedding hk c ε r data hε (le_of_lt hεr')) d =
          Handle.cell (morseAttachingEmbedding hk c ε r data hε (le_of_lt hεr'))
            (attachingInclusion k (m + 1 - k) a₀) := by
        rw [hd_eq, hd₀i]
      _ = Handle.lower (morseAttachingEmbedding hk c ε r data hε (le_of_lt hεr'))
            (morseAttachingEmbedding hk c ε r data hε (le_of_lt hεr') a₀) := by
        simpa [Handle.cell, Handle.lower] using (adjunction_coherence
          (i := attachingInclusion k (m + 1 - k))
          (φ := morseAttachingEmbedding hk c ε r data hε (le_of_lt hεr')) a₀)
      _ = Handle.lower (morseAttachingEmbedding hk c ε r data hε (le_of_lt hεr'))
            (⟨data.χ (y.1 : MorseModel (m + 1)), by
              change f (data.χ (y.1 : MorseModel (m + 1))) ≤ c - ε
              rw [data.normalForm_on (y.1 : MorseModel (m + 1)) (le_of_lt y.2.1)]
              exact le_of_eq hbound⟩ : SublevelSpace f (c - ε)) := by
        congr 1
        apply Subtype.ext
        exact hφ
  apply Subtype.ext
  dsimp [morseBeltCellMap, morseBeltLowerMap]
  exact hcell

noncomputable def morseBeltCellMapExt {m k : ℕ} (hk : k ≤ m + 1) (c ε r : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hε : 0 < ε) (hεr' : Real.sqrt (2 * ε + 2 * r ^ 2) < data.R) (hr : 0 < r)
    (y : {y' : morseUpperSublevel hk c r // y' ∈ morseBeltImage hk c ε r data}) :
    {z : Handle.AdjunctionSpace k (m + 1 - k)
      (morseAttachingEmbedding hk c ε r data hε (le_of_lt hεr')) //
        z ∈ morseBeltOpenSet hk c ε r data hε (le_of_lt hεr')} := by
  classical
  by_cases hy : (y.1 : MorseModel (m + 1)) ∈ modelHandle hk ε r
  · exact morseBeltCellMap hk c ε r data hε hεr' hr y hy
  · have hlow : morseNormalForm hk c (y.1 : MorseModel (m + 1)) ≤ c - ε := by
      rcases y.2.2 with hlow | hcell
      · exact hlow
      · exact False.elim (hy hcell)
    exact morseBeltLowerMap hk c ε r data hε hεr' y hlow

theorem morseBeltCellMapExt_eq_clamped {m k : ℕ} (hk : k ≤ m + 1) (c ε r : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hε : 0 < ε) (hεr' : Real.sqrt (2 * ε + 2 * r ^ 2) < data.R) (hr : 0 < r)
    (y : {y' : morseUpperSublevel hk c r // y' ∈ morseBeltImage hk c ε r data})
    (hgt : c - ε < morseNormalForm hk c (y.1 : MorseModel (m + 1))) :
    morseBeltCellMapExt hk c ε r data hε hεr' hr y =
      morseBeltCellMapClamped hk c ε r data hε hεr' y := by
  have hmem : (y.1 : MorseModel (m + 1)) ∈ modelHandle hk ε r := by
    rcases y.2.2 with hlow | hcell
    · exact False.elim ((not_le_of_gt hgt) hlow)
    · exact hcell
  dsimp [morseBeltCellMapExt, morseBeltCellMapClamped, morseBeltCellMap]
  rw [dite_eq_left hmem]
  apply Subtype.ext
  change Handle.cell (morseAttachingEmbedding hk c ε r data hε (le_of_lt hεr'))
      ((morseModelHandleMapHomeo hk ε r hε hr).symm ⟨(y.1 : MorseModel (m + 1)), hmem⟩) =
    Handle.cell (morseAttachingEmbedding hk c ε r data hε (le_of_lt hεr'))
      (modelHandleMapRawSymm hk ε r (y.1 : MorseModel (m + 1)))
  rw [← modelHandleMapRawSymm_eq_symm hk ε r hε hr (y.1 : MorseModel (m + 1)) hmem]

theorem morseBeltCellMapExt_eq_clamped_boundary {m k : ℕ} (hk : k ≤ m + 1) (c ε r : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hε : 0 < ε) (hεr' : Real.sqrt (2 * ε + 2 * r ^ 2) < data.R) (hr : 0 < r)
    (y : {y' : morseUpperSublevel hk c r // y' ∈ morseBeltImage hk c ε r data})
    (hy : (y.1 : MorseModel (m + 1)) ∈ modelHandle hk ε r) :
    morseBeltCellMapExt hk c ε r data hε hεr' hr y =
      morseBeltCellMapClamped hk c ε r data hε hεr' y := by
  dsimp [morseBeltCellMapExt, morseBeltCellMapClamped, morseBeltCellMap]
  rw [dite_eq_left hy]
  apply Subtype.ext
  change Handle.cell (morseAttachingEmbedding hk c ε r data hε (le_of_lt hεr'))
      ((morseModelHandleMapHomeo hk ε r hε hr).symm ⟨(y.1 : MorseModel (m + 1)), hy⟩) =
    Handle.cell (morseAttachingEmbedding hk c ε r data hε (le_of_lt hεr'))
      (modelHandleMapRawSymm hk ε r (y.1 : MorseModel (m + 1)))
  rw [← modelHandleMapRawSymm_eq_symm hk ε r hε hr (y.1 : MorseModel (m + 1)) hy]

theorem morseBeltCellMapExt_eq_lower {m k : ℕ} (hk : k ≤ m + 1) (c ε r : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hε : 0 < ε) (hεr' : Real.sqrt (2 * ε + 2 * r ^ 2) < data.R) (hr : 0 < r)
    (y : {y' : morseUpperSublevel hk c r // y' ∈ morseBeltImage hk c ε r data})
    (hbound : morseNormalForm hk c (y.1 : MorseModel (m + 1)) = c - ε) :
    morseBeltCellMapExt hk c ε r data hε hεr' hr y =
      morseBeltLowerMap hk c ε r data hε hεr' y (le_of_eq hbound) := by
  classical
  dsimp [morseBeltCellMapExt]
  by_cases hy : (y.1 : MorseModel (m + 1)) ∈ modelHandle hk ε r
  · rw [dite_eq_left hy]
    exact morseBeltCellMap_eq_lower hk c ε r data hε hεr' hr y hy hbound
  · rw [dite_eq_right hy]

theorem morseBeltMapOnOpen_inv_eq_cellMapExt {m k : ℕ} (hk : k ≤ m + 1) (c ε r : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hε : 0 < ε) (hεr' : Real.sqrt (2 * ε + 2 * r ^ 2) < data.R) (hr : 0 < r)
    (y : {y' : morseUpperSublevel hk c r // y' ∈ morseBeltImage hk c ε r data}) :
    morseBeltMapOnOpenInv hk c ε r data hε hεr' hr y =
      morseBeltCellMapExt hk c ε r data hε hεr' hr y := by
  classical
  by_cases hle : morseNormalForm hk c (y.1 : MorseModel (m + 1)) ≤ c - ε
  · by_cases hy : (y.1 : MorseModel (m + 1)) ∈ modelHandle hk ε r
    · have hge : c - ε ≤ morseNormalForm hk c (y.1 : MorseModel (m + 1)) := by
        have hmem : (y.1 : MorseModel (m + 1)) ∈
            ({z : MorseModel (m + 1) | ‖posPart hk z‖ ≤ r} ∩
              {z : MorseModel (m + 1) | c - ε ≤ morseNormalForm hk c z}) := by
          simpa [modelHandle_eq_inter hk c ε r (le_of_lt hr)] using hy
        exact hmem.2
      have hb : morseNormalForm hk c (y.1 : MorseModel (m + 1)) = c - ε := le_antisymm hle hge
      calc
        morseBeltMapOnOpenInv hk c ε r data hε hεr' hr y =
            morseBeltLowerMap hk c ε r data hε hεr' y hle :=
          morseBeltMapOnOpen_inv_eq_lower hk c ε r data hε hεr' hr y hle
        _ = morseBeltLowerMap hk c ε r data hε hεr' y (le_of_eq hb) := by
          rfl
        _ = morseBeltCellMapExt hk c ε r data hε hεr' hr y :=
          (morseBeltCellMapExt_eq_lower hk c ε r data hε hεr' hr y hb).symm
    · have hlow' : morseNormalForm hk c (y.1 : MorseModel (m + 1)) ≤ c - ε := by
        rcases y.2.2 with hlow | hcell
        · exact hlow
        · exact False.elim (hy hcell)
      calc
        morseBeltMapOnOpenInv hk c ε r data hε hεr' hr y =
            morseBeltLowerMap hk c ε r data hε hεr' y hle :=
          morseBeltMapOnOpen_inv_eq_lower hk c ε r data hε hεr' hr y hle
        _ = morseBeltCellMapExt hk c ε r data hε hεr' hr y := by
          dsimp [morseBeltCellMapExt]
          rw [dite_eq_right hy]
  · have hgt : c - ε < morseNormalForm hk c (y.1 : MorseModel (m + 1)) := lt_of_not_ge hle
    have hy : (y.1 : MorseModel (m + 1)) ∈ modelHandle hk ε r := by
      rcases y.2.2 with hlow | hcell
      · exact False.elim (hle hlow)
      · exact hcell
    calc
      morseBeltMapOnOpenInv hk c ε r data hε hεr' hr y =
          morseBeltCellMap hk c ε r data hε hεr' hr y hy :=
        morseBeltMapOnOpen_inv_eq_cell_strict hk c ε r data hε hεr' hr y hy hgt
      _ = morseBeltCellMapExt hk c ε r data hε hεr' hr y := by
        dsimp [morseBeltCellMapExt]
        rw [dite_eq_left hy]

theorem continuousOn_morseBeltCellMapExt_cell {m k : ℕ} (hk : k ≤ m + 1) (c ε r : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hε : 0 < ε) (hεr' : Real.sqrt (2 * ε + 2 * r ^ 2) < data.R) (hr : 0 < r) :
    ContinuousOn (morseBeltCellMapExt hk c ε r data hε hεr' hr)
      {y : {y' : morseUpperSublevel hk c r // y' ∈ morseBeltImage hk c ε r data} |
        c - ε < morseNormalForm hk c (y.1 : MorseModel (m + 1))} := by
  let S : Set {y' : morseUpperSublevel hk c r // y' ∈ morseBeltImage hk c ε r data} :=
    {y : {y' : morseUpperSublevel hk c r // y' ∈ morseBeltImage hk c ε r data} |
      c - ε < morseNormalForm hk c (y.1 : MorseModel (m + 1))}
  let g : S → {z : Handle.AdjunctionSpace k (m + 1 - k)
      (morseAttachingEmbedding hk c ε r data hε (le_of_lt hεr')) //
        z ∈ morseBeltOpenSet hk c ε r data hε (le_of_lt hεr')} :=
    fun y => ⟨Handle.cell (morseAttachingEmbedding hk c ε r data hε (le_of_lt hεr'))
      ((morseModelHandleMapHomeo hk ε r hε hr).symm ⟨(y.1.1 : MorseModel (m + 1)), by
        rcases y.1.2.2 with hlow | hcell
        · exact False.elim ((not_le_of_gt y.2) hlow)
        · exact hcell⟩),
      Or.inr ⟨(morseModelHandleMapHomeo hk ε r hε hr).symm ⟨(y.1.1 : MorseModel (m + 1)), by
        rcases y.1.2.2 with hlow | hcell
        · exact False.elim ((not_le_of_gt y.2) hlow)
        · exact hcell⟩, by
          dsimp
          rw [morseModelHandleMapHomeo_symm_apply hk ε r hε hr]
          exact y.1.2.1, rfl⟩⟩
  have hmain : Continuous (fun y : S => (y.1.1 : MorseModel (m + 1))) := by
    exact continuous_subtype_val.comp (continuous_subtype_val.comp continuous_subtype_val)
  have hsymm : Continuous (fun y : S =>
      (morseModelHandleMapHomeo hk ε r hε hr).symm ⟨(y.1.1 : MorseModel (m + 1)), by
        rcases y.1.2.2 with hlow | hcell
        · exact False.elim ((not_le_of_gt y.2) hlow)
        · exact hcell⟩) := by
    exact (morseModelHandleMapHomeo hk ε r hε hr).symm.continuous.comp
      (Continuous.subtype_mk hmain (fun y => by
        rcases y.1.2.2 with hlow | hcell
        · exact False.elim ((not_le_of_gt y.2) hlow)
        · exact hcell))
  have hg : Continuous g := by
    dsimp [g]
    exact Continuous.subtype_mk ((continuous_cell (morseAttachingEmbedding hk c ε r data hε (le_of_lt hεr'))).comp hsymm)
      (fun y => Or.inr ⟨(morseModelHandleMapHomeo hk ε r hε hr).symm ⟨(y.1.1 : MorseModel (m + 1)), by
        rcases y.1.2.2 with hlow | hcell
        · exact False.elim ((not_le_of_gt y.2) hlow)
        · exact hcell⟩, by
          dsimp
          rw [morseModelHandleMapHomeo_symm_apply hk ε r hε hr]
          exact y.1.2.1, rfl⟩)
  have hmain2 : ContinuousOn (fun y : S =>
      morseBeltCellMapExt hk c ε r data hε hεr' hr
        (y : {y' : morseUpperSublevel hk c r // y' ∈ morseBeltImage hk c ε r data})) Set.univ := by
    refine (continuousOn_congr (s := Set.univ)
      (g := fun y : S => morseBeltCellMapExt hk c ε r data hε hεr' hr
        (y : {y' : morseUpperSublevel hk c r // y' ∈ morseBeltImage hk c ε r data}))
      (f := g) ?_).mpr hg.continuousOn
    intro y hy
    dsimp [g]
    have hmem : (y.1.1 : MorseModel (m + 1)) ∈ modelHandle hk ε r := by
      rcases y.1.2.2 with hlow | hcell
      · exact False.elim ((not_le_of_gt y.2) hlow)
      · exact hcell
    dsimp [morseBeltCellMapExt]
    rw [dite_eq_left hmem]
    rfl
  rw [continuousOn_iff_continuous_domRestrict]
  exact (continuousOn_univ.mp hmain2).congr (fun y => by rfl)

theorem continuousOn_morseBeltCellMapExt_lower {m k : ℕ} (hk : k ≤ m + 1) (c ε r : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hε : 0 < ε) (hεr' : Real.sqrt (2 * ε + 2 * r ^ 2) < data.R) (hr : 0 < r) :
    ContinuousOn (morseBeltCellMapExt hk c ε r data hε hεr' hr)
      {y : {y' : morseUpperSublevel hk c r // y' ∈ morseBeltImage hk c ε r data} |
        morseNormalForm hk c (y.1 : MorseModel (m + 1)) < c - ε} := by
  let S : Set {y' : morseUpperSublevel hk c r // y' ∈ morseBeltImage hk c ε r data} :=
    {y : {y' : morseUpperSublevel hk c r // y' ∈ morseBeltImage hk c ε r data} |
      morseNormalForm hk c (y.1 : MorseModel (m + 1)) < c - ε}
  let g : S → {z : Handle.AdjunctionSpace k (m + 1 - k)
      (morseAttachingEmbedding hk c ε r data hε (le_of_lt hεr')) //
        z ∈ morseBeltOpenSet hk c ε r data hε (le_of_lt hεr')} :=
    fun y => morseBeltLowerMap hk c ε r data hε hεr' y.1 (le_of_lt y.2)
  have hmain : Continuous (fun y : S => data.χ (y.1.1 : MorseModel (m + 1))) := by
    have hinner : Continuous (fun y : S => (y.1.1 : MorseModel (m + 1))) := by
      exact continuous_subtype_val.comp (continuous_subtype_val.comp continuous_subtype_val)
    have hmaps : Set.MapsTo (fun y : S => (y.1.1 : MorseModel (m + 1))) Set.univ data.χ.source := by
      intro y hy
      exact data.closedBall_subset_source (y.1.1 : MorseModel (m + 1)) (le_of_lt y.1.2.1)
    exact (continuousOn_univ.mp (data.χ.continuousOn_toFun.comp hinner.continuousOn hmaps))
  have hmain2 : Continuous (fun y : S =>
      Handle.lower (morseAttachingEmbedding hk c ε r data hε (le_of_lt hεr'))
        (⟨data.χ (y.1.1 : MorseModel (m + 1)), by
          change f (data.χ (y.1.1 : MorseModel (m + 1))) ≤ c - ε
          rw [data.normalForm_on (y.1.1 : MorseModel (m + 1)) (le_of_lt y.1.2.1)]
          exact le_of_lt y.2⟩ : SublevelSpace f (c - ε))) := by
    exact (continuous_lower (morseAttachingEmbedding hk c ε r data hε (le_of_lt hεr'))).comp
      (Continuous.subtype_mk hmain (fun y => by
        change f (data.χ (y.1.1 : MorseModel (m + 1))) ≤ c - ε
        rw [data.normalForm_on (y.1.1 : MorseModel (m + 1)) (le_of_lt y.1.2.1)]
        exact le_of_lt y.2))
  have hg : Continuous g := by
    dsimp [g]
    exact Continuous.subtype_mk hmain2 (fun y => Or.inl ⟨⟨data.χ (y.1.1 : MorseModel (m + 1)), by
      change f (data.χ (y.1.1 : MorseModel (m + 1))) ≤ c - ε
      rw [data.normalForm_on (y.1.1 : MorseModel (m + 1)) (le_of_lt y.1.2.1)]
      exact le_of_lt y.2⟩, by
        dsimp [morseBeltLowerSet]
        exact ⟨(y.1.1 : MorseModel (m + 1)), y.1.2.1, rfl⟩, rfl⟩)
  have hmain3 : ContinuousOn (fun y : S =>
      morseBeltCellMapExt hk c ε r data hε hεr' hr
        (y : {y' : morseUpperSublevel hk c r // y' ∈ morseBeltImage hk c ε r data})) Set.univ := by
    refine (continuousOn_congr (s := Set.univ)
      (g := fun y : S => morseBeltCellMapExt hk c ε r data hε hεr' hr
        (y : {y' : morseUpperSublevel hk c r // y' ∈ morseBeltImage hk c ε r data}))
      (f := g) ?_).mpr hg.continuousOn
    intro y hy
    dsimp [g]
    have hnot : ¬ (y.1.1 : MorseModel (m + 1)) ∈ modelHandle hk ε r := by
      intro hcell
      have hge : c - ε ≤ morseNormalForm hk c (y.1.1 : MorseModel (m + 1)) := by
        have hmem : (y.1.1 : MorseModel (m + 1)) ∈
            ({z : MorseModel (m + 1) | ‖posPart hk z‖ ≤ r} ∩
              {z : MorseModel (m + 1) | c - ε ≤ morseNormalForm hk c z}) := by
          simpa [modelHandle_eq_inter hk c ε r (le_of_lt hr)] using hcell
        exact hmem.2
      exact (not_lt_of_ge hge) y.2
    dsimp [morseBeltCellMapExt]
    rw [dite_eq_right hnot]
  rw [continuousOn_iff_continuous_domRestrict]
  exact (continuousOn_univ.mp hmain3).congr (fun y => by rfl)

theorem continuousOn_morseBeltCellMapExt_le {m k : ℕ} (hk : k ≤ m + 1) (c ε r : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hε : 0 < ε) (hεr' : Real.sqrt (2 * ε + 2 * r ^ 2) < data.R) (hr : 0 < r) :
    ContinuousOn (morseBeltCellMapExt hk c ε r data hε hεr' hr)
      {y : {y' : morseUpperSublevel hk c r // y' ∈ morseBeltImage hk c ε r data} |
        morseNormalForm hk c (y.1 : MorseModel (m + 1)) ≤ c - ε} := by
  let S : Set {y' : morseUpperSublevel hk c r // y' ∈ morseBeltImage hk c ε r data} :=
    {y : {y' : morseUpperSublevel hk c r // y' ∈ morseBeltImage hk c ε r data} |
      morseNormalForm hk c (y.1 : MorseModel (m + 1)) ≤ c - ε}
  let g : S → {z : Handle.AdjunctionSpace k (m + 1 - k)
      (morseAttachingEmbedding hk c ε r data hε (le_of_lt hεr')) //
        z ∈ morseBeltOpenSet hk c ε r data hε (le_of_lt hεr')} :=
    fun y => morseBeltLowerMap hk c ε r data hε hεr' y.1 y.2
  have hmain : Continuous (fun y : S => data.χ (y.1.1 : MorseModel (m + 1))) := by
    have hinner : Continuous (fun y : S => (y.1.1 : MorseModel (m + 1))) := by
      exact continuous_subtype_val.comp (continuous_subtype_val.comp continuous_subtype_val)
    have hmaps : Set.MapsTo (fun y : S => (y.1.1 : MorseModel (m + 1))) Set.univ data.χ.source := by
      intro y hy
      exact data.closedBall_subset_source (y.1.1 : MorseModel (m + 1)) (le_of_lt y.1.2.1)
    exact (continuousOn_univ.mp (data.χ.continuousOn_toFun.comp hinner.continuousOn hmaps))
  have hmain2 : Continuous (fun y : S =>
      Handle.lower (morseAttachingEmbedding hk c ε r data hε (le_of_lt hεr'))
        (⟨data.χ (y.1.1 : MorseModel (m + 1)), by
          change f (data.χ (y.1.1 : MorseModel (m + 1))) ≤ c - ε
          rw [data.normalForm_on (y.1.1 : MorseModel (m + 1)) (le_of_lt y.1.2.1)]
          exact y.2⟩ : SublevelSpace f (c - ε))) := by
    exact (continuous_lower (morseAttachingEmbedding hk c ε r data hε (le_of_lt hεr'))).comp
      (Continuous.subtype_mk hmain (fun y => by
        change f (data.χ (y.1.1 : MorseModel (m + 1))) ≤ c - ε
        rw [data.normalForm_on (y.1.1 : MorseModel (m + 1)) (le_of_lt y.1.2.1)]
        exact y.2))
  have hg : Continuous g := by
    dsimp [g]
    exact Continuous.subtype_mk hmain2 (fun y => Or.inl ⟨⟨data.χ (y.1.1 : MorseModel (m + 1)), by
      change f (data.χ (y.1.1 : MorseModel (m + 1))) ≤ c - ε
      rw [data.normalForm_on (y.1.1 : MorseModel (m + 1)) (le_of_lt y.1.2.1)]
      exact y.2⟩, by
        dsimp [morseBeltLowerSet]
        exact ⟨(y.1.1 : MorseModel (m + 1)), y.1.2.1, rfl⟩, rfl⟩)
  have hmain3 : ContinuousOn (fun y : S =>
      morseBeltCellMapExt hk c ε r data hε hεr' hr
        (y : {y' : morseUpperSublevel hk c r // y' ∈ morseBeltImage hk c ε r data})) Set.univ := by
    refine (continuousOn_congr (s := Set.univ)
      (g := fun y : S => morseBeltCellMapExt hk c ε r data hε hεr' hr
        (y : {y' : morseUpperSublevel hk c r // y' ∈ morseBeltImage hk c ε r data}))
      (f := g) ?_).mpr hg.continuousOn
    intro y hy
    dsimp [g]
    by_cases hy' : (y.1.1 : MorseModel (m + 1)) ∈ modelHandle hk ε r
    · have hge : c - ε ≤ morseNormalForm hk c (y.1.1 : MorseModel (m + 1)) := by
        have hmem : (y.1.1 : MorseModel (m + 1)) ∈
            ({z : MorseModel (m + 1) | ‖posPart hk z‖ ≤ r} ∩
              {z : MorseModel (m + 1) | c - ε ≤ morseNormalForm hk c z}) := by
          simpa [modelHandle_eq_inter hk c ε r (le_of_lt hr)] using hy'
        exact hmem.2
      have hb : morseNormalForm hk c (y.1.1 : MorseModel (m + 1)) = c - ε := le_antisymm y.2 hge
      have heq : morseBeltCellMapExt hk c ε r data hε hεr' hr
            (y : {y' : morseUpperSublevel hk c r // y' ∈ morseBeltImage hk c ε r data}) =
          morseBeltLowerMap hk c ε r data hε hεr'
            (y : {y' : morseUpperSublevel hk c r // y' ∈ morseBeltImage hk c ε r data}) y.2 := by
        simpa using (morseBeltCellMapExt_eq_lower hk c ε r data hε hεr' hr
          (y : {y' : morseUpperSublevel hk c r // y' ∈ morseBeltImage hk c ε r data}) hb)
      simpa [g] using heq
    · have hlow' : morseNormalForm hk c (y.1.1 : MorseModel (m + 1)) ≤ c - ε := by
        rcases y.1.2.2 with hlow | hcell
        · exact hlow
        · exact False.elim (hy' hcell)
      dsimp [morseBeltCellMapExt]
      rw [dite_eq_right hy']
  rw [continuousOn_iff_continuous_domRestrict]
  exact (continuousOn_univ.mp hmain3).congr (fun y => by rfl)

theorem continuous_morseBeltCellMapExt {m k : ℕ} (hk : k ≤ m + 1) (c ε r : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hε : 0 < ε) (hεr' : Real.sqrt (2 * ε + 2 * r ^ 2) < data.R) (hr : 0 < r) :
    Continuous (morseBeltCellMapExt hk c ε r data hε hεr' hr) := by
  rw [continuous_iff_continuousAt]
  intro y₀
  have hunion : Set.univ =
      ({y : {y' : morseUpperSublevel hk c r // y' ∈ morseBeltImage hk c ε r data} |
        c - ε < morseNormalForm hk c (y.1 : MorseModel (m + 1))} : Set
          {y' : morseUpperSublevel hk c r // y' ∈ morseBeltImage hk c ε r data}) ∪
        {y : {y' : morseUpperSublevel hk c r // y' ∈ morseBeltImage hk c ε r data} |
          morseNormalForm hk c (y.1 : MorseModel (m + 1)) ≤ c - ε} := by
    ext y
    constructor
    · intro hy
      by_cases h : c - ε < morseNormalForm hk c (y.1 : MorseModel (m + 1))
      · exact Or.inl h
      · exact Or.inr (not_lt.mp h)
    · intro hy
      trivial
  by_cases hb : morseNormalForm hk c (y₀.1 : MorseModel (m + 1)) = c - ε
  · by_cases hy₀ : (y₀.1 : MorseModel (m + 1)) ∈ modelHandle hk ε r
    · rw [← continuousWithinAt_univ, hunion, continuousWithinAt_union]
      constructor
      · have hcongr : (morseBeltCellMapExt hk c ε r data hε hεr' hr) =ᶠ[
            nhdsWithin y₀ {y : {y' : morseUpperSublevel hk c r // y' ∈ morseBeltImage hk c ε r data} |
              c - ε < morseNormalForm hk c (y.1 : MorseModel (m + 1))}]
            (morseBeltCellMapClamped hk c ε r data hε hεr') := by
          filter_upwards [self_mem_nhdsWithin] with y hy
          exact morseBeltCellMapExt_eq_clamped hk c ε r data hε hεr' hr y hy
        have hval : morseBeltCellMapExt hk c ε r data hε hεr' hr y₀ =
            morseBeltCellMapClamped hk c ε r data hε hεr' y₀ := by
          exact morseBeltCellMapExt_eq_clamped_boundary hk c ε r data hε hεr' hr y₀ hy₀
        exact (Filter.EventuallyEq.congr_continuousWithinAt hcongr hval).mpr
          (continuous_morseBeltCellMapClamped hk c ε r data hε hεr').continuousAt.continuousWithinAt
      · exact (continuousOn_morseBeltCellMapExt_le hk c ε r data hε hεr' hr) y₀ (le_of_eq hb)
    · rw [← continuousWithinAt_univ, hunion, continuousWithinAt_union]
      constructor
      · have hbot : nhdsWithin y₀ {y : {y' : morseUpperSublevel hk c r // y' ∈ morseBeltImage hk c ε r data} |
            c - ε < morseNormalForm hk c (y.1 : MorseModel (m + 1))} = ⊥ := by
          rw [← notMem_closure_iff_nhdsWithin_eq_bot]
          intro hycl
          have hsub : {y : {y' : morseUpperSublevel hk c r // y' ∈ morseBeltImage hk c ε r data} |
                c - ε < morseNormalForm hk c (y.1 : MorseModel (m + 1))} ⊆
              {y : {y' : morseUpperSublevel hk c r // y' ∈ morseBeltImage hk c ε r data} |
                (y.1 : MorseModel (m + 1)) ∈ modelHandle hk ε r} := by
            intro y hy
            rcases y.2.2 with hlow | hcell
            · exact False.elim ((not_le_of_gt hy) hlow)
            · exact hcell
          have hclosed : IsClosed {y : {y' : morseUpperSublevel hk c r // y' ∈ morseBeltImage hk c ε r data} |
              (y.1 : MorseModel (m + 1)) ∈ modelHandle hk ε r} := by
            have hcl : IsClosed (modelHandle hk ε r : Set (MorseModel (m + 1))) := by
              rw [modelHandle_eq_inter hk c ε r (le_of_lt hr)]
              exact IsClosed.inter (isClosed_le (continuous_norm.comp (continuous_posPart hk)) continuous_const)
                (isClosed_le continuous_const
                  (CellAttachment.contDiff_morseNormalForm (m := ∞) hk c).continuous)
            exact hcl.preimage (continuous_subtype_val.comp continuous_subtype_val)
          exact hy₀ (hclosed.closure_subset_iff.mpr hsub hycl)
        simp [ContinuousWithinAt, hbot]
      · exact (continuousOn_morseBeltCellMapExt_le hk c ε r data hε hεr' hr) y₀ (le_of_eq hb)
  · by_cases hgt : c - ε < morseNormalForm hk c (y₀.1 : MorseModel (m + 1))
    · exact (continuousOn_morseBeltCellMapExt_cell hk c ε r data hε hεr' hr) y₀ hgt |>.continuousAt
        (IsOpen.mem_nhds (isOpen_lt continuous_const
          ((CellAttachment.contDiff_morseNormalForm (m := ∞) hk c).continuous.comp
            (continuous_subtype_val.comp continuous_subtype_val))) hgt)
    · have hlt : morseNormalForm hk c (y₀.1 : MorseModel (m + 1)) < c - ε := by
        exact lt_of_le_of_ne (not_lt.mp hgt) hb
      exact (continuousOn_morseBeltCellMapExt_lower hk c ε r data hε hεr' hr) y₀ hlt |>.continuousAt
        (IsOpen.mem_nhds (isOpen_lt
          ((CellAttachment.contDiff_morseNormalForm (m := ∞) hk c).continuous.comp
            (continuous_subtype_val.comp continuous_subtype_val)) continuous_const) hlt)

theorem continuous_morseBeltMapOnOpen_inv {m k : ℕ} (hk : k ≤ m + 1) (c ε r : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hε : 0 < ε) (hεr' : Real.sqrt (2 * ε + 2 * r ^ 2) < data.R) (hr : 0 < r) :
    Continuous (morseBeltMapOnOpenInv hk c ε r data hε hεr' hr) := by
  refine continuous_morseBeltCellMapExt hk c ε r data hε hεr' hr |>.congr ?_
  intro y
  exact (morseBeltMapOnOpen_inv_eq_cellMapExt hk c ε r data hε hεr' hr y).symm

noncomputable def morseBeltMapHomeoImage {m k : ℕ} (hk : k ≤ m + 1) (c ε r : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hε : 0 < ε) (hεr' : Real.sqrt (2 * ε + 2 * r ^ 2) < data.R) (hr : 0 < r)
    (hcont : Continuous f) :
    {z : Handle.AdjunctionSpace k (m + 1 - k)
      (morseAttachingEmbedding hk c ε r data hε (le_of_lt hεr')) //
        z ∈ morseBeltOpenSet hk c ε r data hε (le_of_lt hεr')} ≃ₜ
      {y : morseUpperSublevel hk c r // y ∈ morseBeltImage hk c ε r data} where
  toFun := fun z => ⟨morseBeltMapOnOpen hk c ε r data hε hεr' z,
    morseBeltMapOnOpen_mem_image hk c ε r data hε hεr' z⟩
  invFun := morseBeltMapOnOpenInv hk c ε r data hε hεr' hr
  left_inv := fun z => morseBeltMapOnOpen_left_inv hk c ε r data hε hεr' hr hcont z
  right_inv := fun y => by
    apply Subtype.ext
    simpa using (morseBeltMapOnOpen_right_inv hk c ε r data hε hεr' hr y)
  continuous_toFun := Continuous.subtype_mk (continuous_morseBeltMapOnOpen hk c ε r data hε hεr')
    (fun z => morseBeltMapOnOpen_mem_image hk c ε r data hε hεr' z)
  continuous_invFun := continuous_morseBeltMapOnOpen_inv hk c ε r data hε hεr' hr

/-! ## Image in the upper sublevel -/

noncomputable def morseHandleAdjunctionToUpperSublevelFun {m k : ℕ} (hk : k ≤ m + 1) (c ε r : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hε : 0 < ε) (hεr' : Real.sqrt (2 * ε + 2 * r ^ 2) < data.R) :
    StandardHandle k (m + 1 - k) ⊕ SublevelSpace f (c - ε) → SublevelSpace f (c + r ^ 2 / 2) :=
  Sum.elim
    (fun d : StandardHandle k (m + 1 - k) => ⟨data.χ (modelHandleMap hk ε r d), by
        change f (data.χ (modelHandleMap hk ε r d)) ≤ c + r ^ 2 / 2
        rw [data.normalForm_on (modelHandleMap hk ε r d) (le_trans (modelHandleMap_norm_le hk ε r (le_of_lt hε) d) (le_of_lt hεr'))]
        exact modelHandleMap_f_le hk c ε r (le_of_lt hε) d⟩)
    (fun x : SublevelSpace f (c - ε) => ⟨x.1, by
        change f x.1 ≤ c + r ^ 2 / 2
        have hr2 : 0 ≤ r ^ 2 / 2 := div_nonneg (sq_nonneg r) (by norm_num)
        exact le_trans x.2 (by linarith [hε, hr2])⟩)

theorem morseHandleAdjunctionToUpperSublevelFun_rel {m k : ℕ} (hk : k ≤ m + 1) (c ε r : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hε : 0 < ε) (hεr' : Real.sqrt (2 * ε + 2 * r ^ 2) < data.R)
    (a b : StandardHandle k (m + 1 - k) ⊕ SublevelSpace f (c - ε))
    (hab : DifferentialGeometry.Topology.adjunctionRel (attachingInclusion k (m + 1 - k))
      (morseAttachingEmbedding hk c ε r data hε (le_of_lt hεr')) a b) :
    morseHandleAdjunctionToUpperSublevelFun hk c ε r data hε hεr' a =
      morseHandleAdjunctionToUpperSublevelFun hk c ε r data hε hεr' b := by
  rcases hab with ⟨p, hp | hp⟩
  · rcases hp with ⟨ha, hb⟩
    subst a
    subst b
    apply Subtype.ext
    change data.χ (modelHandleMap hk ε r (attachingInclusion k (m + 1 - k) p)) =
      (morseAttachingEmbedding hk c ε r data hε (le_of_lt hεr') p).1
    exact (morseAttachingEmbedding_eq_handleEmbedding hk c ε r data hε (le_of_lt hεr') p).symm
  · rcases hp with ⟨hb, ha⟩
    subst a
    subst b
    apply Subtype.ext
    change (morseAttachingEmbedding hk c ε r data hε (le_of_lt hεr') p).1 =
      data.χ (modelHandleMap hk ε r (attachingInclusion k (m + 1 - k) p))
    exact (morseAttachingEmbedding_eq_handleEmbedding hk c ε r data hε (le_of_lt hεr') p)

noncomputable def morseHandleAdjunctionToUpperSublevel {m k : ℕ} (hk : k ≤ m + 1) (c ε r : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hε : 0 < ε) (hεr' : Real.sqrt (2 * ε + 2 * r ^ 2) < data.R) :
    Handle.AdjunctionSpace k (m + 1 - k) (morseAttachingEmbedding hk c ε r data hε (le_of_lt hεr')) →
      SublevelSpace f (c + r ^ 2 / 2) :=
  Quot.lift (morseHandleAdjunctionToUpperSublevelFun hk c ε r data hε hεr')
    (morseHandleAdjunctionToUpperSublevelFun_rel hk c ε r data hε hεr')

theorem morseHandleAdjunctionToUpperSublevel_cell {m k : ℕ} (hk : k ≤ m + 1) (c ε r : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hε : 0 < ε) (hεr' : Real.sqrt (2 * ε + 2 * r ^ 2) < data.R)
    (d : StandardHandle k (m + 1 - k)) :
    (morseHandleAdjunctionToUpperSublevel hk c ε r data hε hεr'
      (Handle.cell (morseAttachingEmbedding hk c ε r data hε (le_of_lt hεr')) d) : M) =
      data.χ (modelHandleMap hk ε r d) := by
  rfl

theorem morseHandleAdjunctionToUpperSublevel_lower {m k : ℕ} (hk : k ≤ m + 1) (c ε r : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hε : 0 < ε) (hεr' : Real.sqrt (2 * ε + 2 * r ^ 2) < data.R)
    (x : SublevelSpace f (c - ε)) :
    (morseHandleAdjunctionToUpperSublevel hk c ε r data hε hεr'
      (Handle.lower (morseAttachingEmbedding hk c ε r data hε (le_of_lt hεr')) x) : M) = x.1 := by
  rfl

theorem continuous_morseHandleAdjunctionToUpperSublevel {m k : ℕ} (hk : k ≤ m + 1) (c ε r : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hε : 0 < ε) (hεr' : Real.sqrt (2 * ε + 2 * r ^ 2) < data.R) :
    Continuous (morseHandleAdjunctionToUpperSublevel hk c ε r data hε hεr') := by
  have hcell : Continuous (fun d : StandardHandle k (m + 1 - k) =>
      (⟨data.χ (modelHandleMap hk ε r d), by
        change f (data.χ (modelHandleMap hk ε r d)) ≤ c + r ^ 2 / 2
        rw [data.normalForm_on (modelHandleMap hk ε r d) (le_trans (modelHandleMap_norm_le hk ε r (le_of_lt hε) d) (le_of_lt hεr'))]
        exact modelHandleMap_f_le hk c ε r (le_of_lt hε) d⟩ : SublevelSpace f (c + r ^ 2 / 2))) := by
    have hmain : Continuous (fun d : StandardHandle k (m + 1 - k) =>
        data.χ (modelHandleMap hk ε r d)) := by
      have hmaps : Set.MapsTo (fun d : StandardHandle k (m + 1 - k) =>
          modelHandleMap hk ε r d) Set.univ data.χ.source := by
        intro d hd
        exact data.closedBall_subset_source (modelHandleMap hk ε r d)
          (le_trans (modelHandleMap_norm_le hk ε r (le_of_lt hε) d) (le_of_lt hεr'))
      exact (continuousOn_univ.mp (data.χ.continuousOn_toFun.comp (continuous_modelHandleMap hk ε r).continuousOn hmaps))
    exact Continuous.subtype_mk hmain (fun d => by
      change f (data.χ (modelHandleMap hk ε r d)) ≤ c + r ^ 2 / 2
      rw [data.normalForm_on (modelHandleMap hk ε r d) (le_trans (modelHandleMap_norm_le hk ε r (le_of_lt hε) d) (le_of_lt hεr'))]
      exact modelHandleMap_f_le hk c ε r (le_of_lt hε) d)
  have hlower : Continuous (fun x : SublevelSpace f (c - ε) =>
      (⟨x.1, by
        change f x.1 ≤ c + r ^ 2 / 2
        have hr2 : 0 ≤ r ^ 2 / 2 := div_nonneg (sq_nonneg r) (by norm_num)
        exact le_trans x.2 (by linarith [hε, hr2])⟩ : SublevelSpace f (c + r ^ 2 / 2))) := by
    exact Continuous.subtype_mk continuous_subtype_val (fun x => by
      change f x.1 ≤ c + r ^ 2 / 2
      have hr2 : 0 ≤ r ^ 2 / 2 := div_nonneg (sq_nonneg r) (by norm_num)
      exact le_trans x.2 (by linarith [hε, hr2]))
  refine continuous_quot_lift (morseHandleAdjunctionToUpperSublevelFun_rel hk c ε r data hε hεr') ?_
  dsimp [morseHandleAdjunctionToUpperSublevelFun]
  exact Continuous.sumElim hcell hlower

theorem morseHandleAdjunctionToUpperSublevel_injective {m k : ℕ} (hk : k ≤ m + 1) (c ε r : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hε : 0 < ε) (hr : r ≠ 0) (hεr' : Real.sqrt (2 * ε + 2 * r ^ 2) < data.R)
    (hcont : Continuous f) :
    Function.Injective (morseHandleAdjunctionToUpperSublevel hk c ε r data hε hεr') := by
  let H : Handle.AdjunctionSpace k (m + 1 - k)
      (morseAttachingEmbedding hk c ε r data hε (le_of_lt hεr')) ≃ₜ
      {x : M // x ∈ sublevel f (c - ε) ∪ Set.range (handleEmbedding hk c ε r data)} :=
    morseHandleAdjunctionHomeoUnion hk c ε r data hε hr (le_of_lt hεr') hcont
  have hfact : ∀ z : Handle.AdjunctionSpace k (m + 1 - k)
      (morseAttachingEmbedding hk c ε r data hε (le_of_lt hεr')),
      morseHandleAdjunctionToUpperSublevel hk c ε r data hε hεr' z =
        ⟨(H z).1, by
          rcases (H z).2 with hlow | hcell
          · change f (H z).1 ≤ c + r ^ 2 / 2
            have hr2 : 0 ≤ r ^ 2 / 2 := div_nonneg (sq_nonneg r) (by norm_num)
            exact le_trans hlow (by linarith [hε, hr2])
          · rcases hcell with ⟨d, hd⟩
            change f (H z).1 ≤ c + r ^ 2 / 2
            rw [← hd]
            rw [handleEmbedding_f_value hk c ε r data (le_of_lt hε) (le_of_lt hεr') d]
            exact modelHandleMap_f_le hk c ε r (le_of_lt hε) d⟩ := by
    intro z
    rcases Quot.exists_rep z with ⟨s, hs⟩
    cases s with
    | inl d =>
        apply Subtype.ext
        rw [← hs]
        change (morseHandleAdjunctionToUpperSublevel hk c ε r data hε hεr'
          (Handle.cell (morseAttachingEmbedding hk c ε r data hε (le_of_lt hεr')) d) : M) =
          (morseHandleAdjunctionHomeoUnion hk c ε r data hε hr (le_of_lt hεr') hcont
            (Handle.cell (morseAttachingEmbedding hk c ε r data hε (le_of_lt hεr')) d)).1
        rw [morseHandleAdjunctionToUpperSublevel_cell hk c ε r data hε hεr' d]
        rw [morseHandleAdjunctionHomeoUnion_cell hk c ε r data hε hr (le_of_lt hεr') hcont d]
        rfl
    | inr x =>
        apply Subtype.ext
        rw [← hs]
        change (morseHandleAdjunctionToUpperSublevel hk c ε r data hε hεr'
          (Handle.lower (morseAttachingEmbedding hk c ε r data hε (le_of_lt hεr')) x) : M) =
          (morseHandleAdjunctionHomeoUnion hk c ε r data hε hr (le_of_lt hεr') hcont
            (Handle.lower (morseAttachingEmbedding hk c ε r data hε (le_of_lt hεr')) x)).1
        rw [morseHandleAdjunctionToUpperSublevel_lower hk c ε r data hε hεr' x]
        rw [morseHandleAdjunctionHomeoUnion_lower hk c ε r data hε hr (le_of_lt hεr') hcont x]
  intro z w h
  apply H.injective
  apply Subtype.ext
  have hz := congrArg Subtype.val (hfact z)
  have hw := congrArg Subtype.val (hfact w)
  have hval := congrArg Subtype.val h
  exact hz.symm.trans (hval.trans hw)

noncomputable def morseHandleAdjunctionImage {m k : ℕ} (hk : k ≤ m + 1) (c ε r : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f) :
    Set (SublevelSpace f (c + r ^ 2 / 2)) :=
  {y : SublevelSpace f (c + r ^ 2 / 2) |
    f y.1 ≤ c - ε ∨ y.1 ∈ data.χ '' (modelHandle hk ε r : Set (MorseModel (m + 1)))}

theorem morseHandleAdjunctionToUpperSublevel_mem_image {m k : ℕ} (hk : k ≤ m + 1) (c ε r : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hε : 0 < ε) (hεr' : Real.sqrt (2 * ε + 2 * r ^ 2) < data.R)
    (z : Handle.AdjunctionSpace k (m + 1 - k)
      (morseAttachingEmbedding hk c ε r data hε (le_of_lt hεr'))) :
    morseHandleAdjunctionToUpperSublevel hk c ε r data hε hεr' z ∈
      morseHandleAdjunctionImage hk c ε r data := by
  rcases Quot.exists_rep z with ⟨s, hs⟩
  cases s with
  | inl d =>
      have hz : z = Handle.cell (morseAttachingEmbedding hk c ε r data hε (le_of_lt hεr')) d := by
        simpa [Handle.cell, DifferentialGeometry.Topology.adjunctionCell,
          DifferentialGeometry.Topology.adjunctionMk] using hs.symm
      rw [hz]
      dsimp [morseHandleAdjunctionImage]
      refine Or.inr ?_
      refine ⟨modelHandleMap hk ε r d, modelHandleMap_mem hk ε r (le_of_lt hε) d, ?_⟩
      rw [← morseHandleAdjunctionToUpperSublevel_cell hk c ε r data hε hεr' d]
  | inr x =>
      have hz : z = Handle.lower (morseAttachingEmbedding hk c ε r data hε (le_of_lt hεr')) x := by
        simpa [Handle.lower, DifferentialGeometry.Topology.adjunctionLower,
          DifferentialGeometry.Topology.adjunctionMk] using hs.symm
      rw [hz]
      dsimp [morseHandleAdjunctionImage]
      exact Or.inl (by
        change f (morseHandleAdjunctionToUpperSublevel hk c ε r data hε hεr'
          (Handle.lower (morseAttachingEmbedding hk c ε r data hε (le_of_lt hεr')) x)).1 ≤ c - ε
        rw [morseHandleAdjunctionToUpperSublevel_lower hk c ε r data hε hεr' x]
        exact x.2)

theorem morseHandleAdjunctionToUpperSublevel_image_subset {m k : ℕ} (hk : k ≤ m + 1) (c ε r : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hε : 0 < ε) (hεr' : Real.sqrt (2 * ε + 2 * r ^ 2) < data.R) (hr : 0 < r)
    (y : SublevelSpace f (c + r ^ 2 / 2))
    (hy : y ∈ morseHandleAdjunctionImage hk c ε r data) :
    ∃ z : Handle.AdjunctionSpace k (m + 1 - k)
      (morseAttachingEmbedding hk c ε r data hε (le_of_lt hεr')),
      morseHandleAdjunctionToUpperSublevel hk c ε r data hε hεr' z = y := by
  rcases hy with hy | hy
  · refine ⟨Handle.lower (morseAttachingEmbedding hk c ε r data hε (le_of_lt hεr'))
      (⟨y.1, hy⟩ : SublevelSpace f (c - ε)), ?_⟩
    apply Subtype.ext
    rw [morseHandleAdjunctionToUpperSublevel_lower hk c ε r data hε hεr' ⟨y.1, hy⟩]
  · rcases hy with ⟨w, hw, hwy⟩
    have hw' : w ∈ Set.range (modelHandleMap hk ε r) := by
      simpa [← modelHandleMap_range hk ε r hε hr] using hw
    rcases hw' with ⟨d, hd⟩
    refine ⟨Handle.cell (morseAttachingEmbedding hk c ε r data hε (le_of_lt hεr')) d, ?_⟩
    apply Subtype.ext
    rw [morseHandleAdjunctionToUpperSublevel_cell hk c ε r data hε hεr' d]
    rw [hd]
    rw [hwy]

theorem morseHandleAdjunctionToUpperSublevel_range {m k : ℕ} (hk : k ≤ m + 1) (c ε r : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hε : 0 < ε) (hεr' : Real.sqrt (2 * ε + 2 * r ^ 2) < data.R) (hr : 0 < r) :
    Set.range (morseHandleAdjunctionToUpperSublevel hk c ε r data hε hεr') =
      morseHandleAdjunctionImage hk c ε r data := by
  ext y
  constructor
  · intro hy
    rcases hy with ⟨z, rfl⟩
    exact morseHandleAdjunctionToUpperSublevel_mem_image hk c ε r data hε hεr' z
  · intro hy
    exact morseHandleAdjunctionToUpperSublevel_image_subset hk c ε r data hε hεr' hr y hy

noncomputable def morseHandleAdjunctionToUpperSublevelInv {m k : ℕ} (hk : k ≤ m + 1) (c ε r : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hε : 0 < ε) (hεr' : Real.sqrt (2 * ε + 2 * r ^ 2) < data.R) (hr : 0 < r)
    (y : {y' : SublevelSpace f (c + r ^ 2 / 2) // y' ∈ morseHandleAdjunctionImage hk c ε r data}) :
    Handle.AdjunctionSpace k (m + 1 - k) (morseAttachingEmbedding hk c ε r data hε (le_of_lt hεr')) := by
  classical
  by_cases hlow : f y.1 ≤ c - ε
  · exact Handle.lower (morseAttachingEmbedding hk c ε r data hε (le_of_lt hεr')) ⟨y.1, hlow⟩
  · have hcell : (y.1 : M) ∈ data.χ '' (modelHandle hk ε r : Set (MorseModel (m + 1))) := by
      by_contra hnot
      exact hlow (by
        rcases y.2 with hlow' | hcell
        · exact hlow'
        · exact False.elim (hnot hcell))
    let w : MorseModel (m + 1) := Classical.choose hcell
    have hw : w ∈ modelHandle hk ε r := (Classical.choose_spec hcell).1
    have hw' : w ∈ Set.range (modelHandleMap hk ε r) := by
      simpa [← modelHandleMap_range hk ε r hε hr] using hw
    let d : StandardHandle k (m + 1 - k) := Classical.choose hw'
    exact Handle.cell (morseAttachingEmbedding hk c ε r data hε (le_of_lt hεr')) d

theorem morseHandleAdjunctionToUpperSublevel_right_inv {m k : ℕ} (hk : k ≤ m + 1) (c ε r : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hε : 0 < ε) (hεr' : Real.sqrt (2 * ε + 2 * r ^ 2) < data.R) (hr : 0 < r)
    (y : {y' : SublevelSpace f (c + r ^ 2 / 2) // y' ∈ morseHandleAdjunctionImage hk c ε r data}) :
    morseHandleAdjunctionToUpperSublevel hk c ε r data hε hεr'
      (morseHandleAdjunctionToUpperSublevelInv hk c ε r data hε hεr' hr y) = y := by
  classical
  dsimp [morseHandleAdjunctionToUpperSublevelInv]
  by_cases hlow : f y.1 ≤ c - ε
  · rw [dite_eq_left hlow]
    apply Subtype.ext
    rw [morseHandleAdjunctionToUpperSublevel_lower hk c ε r data hε hεr' ⟨y.1, hlow⟩]
  · rw [dite_eq_right hlow]
    have hcell : (y.1 : M) ∈ data.χ '' (modelHandle hk ε r : Set (MorseModel (m + 1))) := by
      rcases y.2 with hlow' | hcell
      · exact False.elim (hlow hlow')
      · exact hcell
    let w : MorseModel (m + 1) := Classical.choose hcell
    have hw : w ∈ modelHandle hk ε r := (Classical.choose_spec hcell).1
    have hwy : data.χ w = (y.1 : M) := (Classical.choose_spec hcell).2
    have hw' : w ∈ Set.range (modelHandleMap hk ε r) := by
      simpa [← modelHandleMap_range hk ε r hε hr] using hw
    let d : StandardHandle k (m + 1 - k) := Classical.choose hw'
    have hd : modelHandleMap hk ε r d = w := Classical.choose_spec hw'
    apply Subtype.ext
    change (morseHandleAdjunctionToUpperSublevel hk c ε r data hε hεr'
      (Handle.cell (morseAttachingEmbedding hk c ε r data hε (le_of_lt hεr')) d) : M) = y.1
    rw [morseHandleAdjunctionToUpperSublevel_cell hk c ε r data hε hεr' d]
    rw [hd]
    rw [hwy]

theorem morseHandleAdjunctionToUpperSublevel_left_inv {m k : ℕ} (hk : k ≤ m + 1) (c ε r : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hε : 0 < ε) (hεr' : Real.sqrt (2 * ε + 2 * r ^ 2) < data.R) (hr : 0 < r)
    (hcont : Continuous f)
    (z : Handle.AdjunctionSpace k (m + 1 - k)
      (morseAttachingEmbedding hk c ε r data hε (le_of_lt hεr'))) :
    morseHandleAdjunctionToUpperSublevelInv hk c ε r data hε hεr' hr
      ⟨morseHandleAdjunctionToUpperSublevel hk c ε r data hε hεr' z,
        morseHandleAdjunctionToUpperSublevel_mem_image hk c ε r data hε hεr' z⟩ = z := by
  apply morseHandleAdjunctionToUpperSublevel_injective hk c ε r data hε (ne_of_gt hr) hεr' hcont
  exact morseHandleAdjunctionToUpperSublevel_right_inv hk c ε r data hε hεr' hr
    ⟨morseHandleAdjunctionToUpperSublevel hk c ε r data hε hεr' z,
      morseHandleAdjunctionToUpperSublevel_mem_image hk c ε r data hε hεr' z⟩

theorem morseHandleAdjunctionInv_eq_cell_coherence {m k : ℕ} (hk : k ≤ m + 1) (c ε r : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hε : 0 < ε) (hεr' : Real.sqrt (2 * ε + 2 * r ^ 2) < data.R) (hr : 0 < r)
    (y : {y' : SublevelSpace f (c + r ^ 2 / 2) // y' ∈ morseHandleAdjunctionImage hk c ε r data})
    (hy : (y.1 : M) ∈ data.χ '' (modelHandle hk ε r : Set (MorseModel (m + 1))))
    (hbound : f (y.1 : M) ≤ c - ε) :
    morseHandleAdjunctionToUpperSublevelInv hk c ε r data hε hεr' hr y =
      Handle.cell (morseAttachingEmbedding hk c ε r data hε (le_of_lt hεr'))
        (modelHandleMapRawSymm hk ε r (data.χ.symm (y.1 : M))) := by
  rcases hy with ⟨w, hw, hwy⟩
  have hw' : w ∈ Set.range (modelHandleMap hk ε r) := by
    simpa [← modelHandleMap_range hk ε r hε hr] using hw
  rcases hw' with ⟨d, hd⟩
  have hbound' : morseNorm (m + 1) w ≤ data.R := by
    rw [← hd]
    exact le_trans (modelHandleMap_norm_le hk ε r (le_of_lt hε) d) (le_of_lt hεr')
  have hsrc : w ∈ data.χ.source := data.closedBall_subset_source w hbound'
  have hsymm : data.χ.symm (y.1 : M) = w := by
    rw [← hwy]
    exact data.χ.left_inv hsrc
  have hmNF : morseNormalForm hk c w = c - ε := by
    have hle : morseNormalForm hk c w ≤ c - ε := by
      rw [← data.normalForm_on w hbound', hwy]
      exact hbound
    have hge : c - ε ≤ morseNormalForm hk c w := by
      have hmem : w ∈ ({z : MorseModel (m + 1) | ‖posPart hk z‖ ≤ r} ∩
          {z : MorseModel (m + 1) | c - ε ≤ morseNormalForm hk c z}) := by
        simpa [modelHandle_eq_inter hk c ε r (le_of_lt hr)] using hw
      exact hmem.2
    exact le_antisymm hle hge
  have hd₁ : ‖(d.1 : EuclideanSpace ℝ (Fin k))‖ = 1 := by
    have hnf : morseNormalForm hk c (modelHandleMap hk ε r d) ≤ c - ε := by
      rw [hd]
      exact le_of_eq hmNF
    exact (modelHandleMap_mem_lower_iff hk c ε r hε d).1 hnf
  let u₀ : CellBoundary k := ⟨(d.1 : EuclideanSpace ℝ (Fin k)), hd₁⟩
  let p : AttachingRegion k (m + 1 - k) := (u₀, d.2)
  have hdi : d = attachingInclusion k (m + 1 - k) p := by
    dsimp [p, u₀]
    apply Prod.ext
    · apply Subtype.ext
      rfl
    · rfl
  have hraw : modelHandleMapRawSymm hk ε r w = attachingInclusion k (m + 1 - k) p := by
    rw [modelHandleMapRawSymm_eq_symm hk ε r hε hr w hw]
    apply modelHandleMap_injective hk ε r hε (ne_of_gt hr)
    calc
      modelHandleMap hk ε r ((morseModelHandleMapHomeo hk ε r hε hr).symm ⟨w, hw⟩) = w :=
        morseModelHandleMapHomeo_symm_apply hk ε r hε hr ⟨w, hw⟩
      _ = modelHandleMap hk ε r (attachingInclusion k (m + 1 - k) p) := by
        rw [← hd, ← hdi]
  have hφ : (morseAttachingEmbedding hk c ε r data hε (le_of_lt hεr') p : M) = (y.1 : M) := by
    rw [morseAttachingEmbedding_eq_handleEmbedding hk c ε r data hε (le_of_lt hεr') p]
    change data.χ (modelHandleMap hk ε r (attachingInclusion k (m + 1 - k) p)) = (y.1 : M)
    rw [← hdi]
    rw [hd]
    exact hwy
  dsimp [morseHandleAdjunctionToUpperSublevelInv]
  rw [dite_eq_left hbound]
  rw [hsymm, hraw]
  calc
    Handle.lower (morseAttachingEmbedding hk c ε r data hε (le_of_lt hεr')) ⟨(y.1 : M), hbound⟩ =
        Handle.lower (morseAttachingEmbedding hk c ε r data hε (le_of_lt hεr'))
          (morseAttachingEmbedding hk c ε r data hε (le_of_lt hεr') p) := by
      congr 1
      apply Subtype.ext
      exact hφ.symm
    _ = Handle.cell (morseAttachingEmbedding hk c ε r data hε (le_of_lt hεr'))
          (attachingInclusion k (m + 1 - k) p) := by
      simpa [Handle.cell, Handle.lower] using (adjunction_coherence (i := attachingInclusion k (m + 1 - k))
        (φ := morseAttachingEmbedding hk c ε r data hε (le_of_lt hεr')) p).symm

theorem morseHandleAdjunctionInv_eq_cell_strict {m k : ℕ} (hk : k ≤ m + 1) (c ε r : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hε : 0 < ε) (hεr' : Real.sqrt (2 * ε + 2 * r ^ 2) < data.R) (hr : 0 < r)
    (y : {y' : SublevelSpace f (c + r ^ 2 / 2) // y' ∈ morseHandleAdjunctionImage hk c ε r data})
    (hy : (y.1 : M) ∈ data.χ '' (modelHandle hk ε r : Set (MorseModel (m + 1))))
    (hnot : ¬ f (y.1 : M) ≤ c - ε) :
    morseHandleAdjunctionToUpperSublevelInv hk c ε r data hε hεr' hr y =
      Handle.cell (morseAttachingEmbedding hk c ε r data hε (le_of_lt hεr'))
        (modelHandleMapRawSymm hk ε r (data.χ.symm (y.1 : M))) := by
  let w : MorseModel (m + 1) := Classical.choose hy
  have hw : w ∈ modelHandle hk ε r := (Classical.choose_spec hy).1
  have hwy : data.χ w = (y.1 : M) := (Classical.choose_spec hy).2
  have hsrc : w ∈ data.χ.source := by
    rcases (by simpa [← modelHandleMap_range hk ε r hε hr] using hw :
      ∃ d : StandardHandle k (m + 1 - k), modelHandleMap hk ε r d = w) with ⟨d, hd⟩
    exact data.closedBall_subset_source w (by
      rw [← hd]
      exact le_trans (modelHandleMap_norm_le hk ε r (le_of_lt hε) d) (le_of_lt hεr'))
  have hsymm : data.χ.symm (y.1 : M) = w := by
    rw [← hwy]
    exact data.χ.left_inv hsrc
  have hw' : w ∈ Set.range (modelHandleMap hk ε r) := by
    simpa [← modelHandleMap_range hk ε r hε hr] using hw
  have hraw : Classical.choose hw' = modelHandleMapRawSymm hk ε r w := by
    apply modelHandleMap_injective hk ε r hε (ne_of_gt hr)
    rw [Classical.choose_spec hw', modelHandleMapRawSymm_map hk ε r hε hr w hw]
  dsimp [morseHandleAdjunctionToUpperSublevelInv]
  rw [dite_eq_right hnot]
  change Handle.cell (morseAttachingEmbedding hk c ε r data hε (le_of_lt hεr'))
      (Classical.choose hw') =
    Handle.cell (morseAttachingEmbedding hk c ε r data hε (le_of_lt hεr'))
      (modelHandleMapRawSymm hk ε r (data.χ.symm (y.1 : M)))
  rw [hsymm, hraw]

theorem continuousOn_morseHandleAdjunctionInv_cell {m k : ℕ} (hk : k ≤ m + 1) (c ε r : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hε : 0 < ε) (hεr' : Real.sqrt (2 * ε + 2 * r ^ 2) < data.R) (hr : 0 < r) :
    ContinuousOn (morseHandleAdjunctionToUpperSublevelInv hk c ε r data hε hεr' hr)
      {y : {y' : SublevelSpace f (c + r ^ 2 / 2) // y' ∈ morseHandleAdjunctionImage hk c ε r data} |
        (y.1 : M) ∈ data.χ '' (modelHandle hk ε r : Set (MorseModel (m + 1)))} := by
  let S : Set {y' : SublevelSpace f (c + r ^ 2 / 2) // y' ∈ morseHandleAdjunctionImage hk c ε r data} :=
    {y : {y' : SublevelSpace f (c + r ^ 2 / 2) // y' ∈ morseHandleAdjunctionImage hk c ε r data} |
      (y.1 : M) ∈ data.χ '' (modelHandle hk ε r : Set (MorseModel (m + 1)))}
  let g : S → Handle.AdjunctionSpace k (m + 1 - k)
      (morseAttachingEmbedding hk c ε r data hε (le_of_lt hεr')) :=
    fun y => Handle.cell (morseAttachingEmbedding hk c ε r data hε (le_of_lt hεr'))
      (modelHandleMapRawSymm hk ε r (data.χ.symm (y.1 : M)))
  have hproj : Continuous (fun y : S => (y.1 : M)) := by
    exact continuous_subtype_val.comp (continuous_subtype_val.comp continuous_subtype_val)
  have hχ : Continuous (fun y : S => data.χ.symm (y.1 : M)) := by
    have hmaps : Set.MapsTo (fun y : S => (y.1 : M)) Set.univ data.χ.target := by
      intro y hy
      rcases y.2 with ⟨w, hw, hwy⟩
      simpa [hwy] using data.χ.map_source (data.closedBall_subset_source w (by
        rcases (by simpa [← modelHandleMap_range hk ε r hε hr] using hw :
          ∃ d : StandardHandle k (m + 1 - k), modelHandleMap hk ε r d = w) with ⟨d, hd⟩
        rw [← hd]
        exact le_trans (modelHandleMap_norm_le hk ε r (le_of_lt hε) d) (le_of_lt hεr')))
    exact (continuousOn_univ.mp (data.χ.continuousOn_invFun.comp hproj.continuousOn hmaps))
  have hmain : Continuous (fun y : S =>
      Handle.cell (morseAttachingEmbedding hk c ε r data hε (le_of_lt hεr'))
        (modelHandleMapRawSymm hk ε r (data.χ.symm (y.1 : M)))) := by
    exact (continuous_cell (morseAttachingEmbedding hk c ε r data hε (le_of_lt hεr'))).comp
      (by
        have hraw : Continuous (modelHandleMapRawSymm hk ε r) := by
          refine Continuous.prodMk ?_ ?_
          · exact (continuous_closedCellClamp k).comp (by
              have hsqrt : Continuous (fun y : MorseModel (m + 1) =>
                  (Real.sqrt (2 * ε + ‖posPart hk y‖ ^ 2))⁻¹) := by
                refine Continuous.inv₀ ?_ (fun y => ?_)
                · exact Real.continuous_sqrt.comp (by
                    have hnorm : Continuous (fun y : MorseModel (m + 1) => ‖posPart hk y‖) :=
                      continuous_norm.comp (continuous_posPart hk)
                    have hpow : Continuous (fun y : MorseModel (m + 1) => ‖posPart hk y‖ ^ 2) := hnorm.pow 2
                    exact (continuous_const.add hpow : Continuous (fun y : MorseModel (m + 1) =>
                      2 * ε + ‖posPart hk y‖ ^ 2)))
                · exact ne_of_gt (by positivity : 0 < Real.sqrt (2 * ε + ‖posPart hk y‖ ^ 2))
              exact hsqrt.smul (continuous_negPart hk))
          · exact (continuous_closedCellClamp (m + 1 - k)).comp (by
              have hscalar : Continuous (fun _ : MorseModel (m + 1) => (r⁻¹ : ℝ)) := continuous_const
              exact hscalar.smul (continuous_posPart hk))
        exact hraw.comp hχ)
  have hg : Continuous g := by
    dsimp [g]
    exact hmain
  have hmain2 : ContinuousOn (fun y : S =>
      morseHandleAdjunctionToUpperSublevelInv hk c ε r data hε hεr' hr
        (y : {y' : SublevelSpace f (c + r ^ 2 / 2) // y' ∈ morseHandleAdjunctionImage hk c ε r data})) Set.univ := by
    refine (continuousOn_congr (s := Set.univ)
      (g := fun y : S => morseHandleAdjunctionToUpperSublevelInv hk c ε r data hε hεr' hr
        (y : {y' : SublevelSpace f (c + r ^ 2 / 2) // y' ∈ morseHandleAdjunctionImage hk c ε r data}))
      (f := g) ?_).mpr hg.continuousOn
    intro y hy
    dsimp [g]
    by_cases hlow : f (y.1 : M) ≤ c - ε
    · exact morseHandleAdjunctionInv_eq_cell_coherence hk c ε r data hε hεr' hr
        (y : {y' : SublevelSpace f (c + r ^ 2 / 2) // y' ∈ morseHandleAdjunctionImage hk c ε r data}) y.2 hlow
    · exact morseHandleAdjunctionInv_eq_cell_strict hk c ε r data hε hεr' hr
        (y : {y' : SublevelSpace f (c + r ^ 2 / 2) // y' ∈ morseHandleAdjunctionImage hk c ε r data}) y.2 hlow
  rw [continuousOn_iff_continuous_domRestrict]
  exact (continuousOn_univ.mp hmain2).congr (fun y => by rfl)

theorem continuousOn_morseHandleAdjunctionInv_lower {m k : ℕ} (hk : k ≤ m + 1) (c ε r : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hε : 0 < ε) (hεr' : Real.sqrt (2 * ε + 2 * r ^ 2) < data.R) (hr : 0 < r) :
    ContinuousOn (morseHandleAdjunctionToUpperSublevelInv hk c ε r data hε hεr' hr)
      {y : {y' : SublevelSpace f (c + r ^ 2 / 2) // y' ∈ morseHandleAdjunctionImage hk c ε r data} |
        f (y.1 : M) ≤ c - ε} := by
  let S : Set {y' : SublevelSpace f (c + r ^ 2 / 2) // y' ∈ morseHandleAdjunctionImage hk c ε r data} :=
    {y : {y' : SublevelSpace f (c + r ^ 2 / 2) // y' ∈ morseHandleAdjunctionImage hk c ε r data} |
      f (y.1 : M) ≤ c - ε}
  let g : S → Handle.AdjunctionSpace k (m + 1 - k)
      (morseAttachingEmbedding hk c ε r data hε (le_of_lt hεr')) :=
    fun y => Handle.lower (morseAttachingEmbedding hk c ε r data hε (le_of_lt hεr'))
      (⟨(y.1 : M), y.2⟩ : SublevelSpace f (c - ε))
  have hproj : Continuous (fun y : S => (y.1 : M)) := by
    exact continuous_subtype_val.comp (continuous_subtype_val.comp continuous_subtype_val)
  have hg : Continuous g := by
    dsimp [g]
    exact (continuous_lower (morseAttachingEmbedding hk c ε r data hε (le_of_lt hεr'))).comp
      (Continuous.subtype_mk hproj (fun y => y.2))
  have hmain2 : ContinuousOn (fun y : S =>
      morseHandleAdjunctionToUpperSublevelInv hk c ε r data hε hεr' hr
        (y : {y' : SublevelSpace f (c + r ^ 2 / 2) // y' ∈ morseHandleAdjunctionImage hk c ε r data})) Set.univ := by
    refine (continuousOn_congr (s := Set.univ)
      (g := fun y : S => morseHandleAdjunctionToUpperSublevelInv hk c ε r data hε hεr' hr
        (y : {y' : SublevelSpace f (c + r ^ 2 / 2) // y' ∈ morseHandleAdjunctionImage hk c ε r data}))
      (f := g) ?_).mpr hg.continuousOn
    intro y hy
    dsimp [g]
    dsimp [morseHandleAdjunctionToUpperSublevelInv]
    have hcond : f (y.1 : M) ≤ c - ε := y.2
    rw [dite_eq_left hcond]
  rw [continuousOn_iff_continuous_domRestrict]
  exact (continuousOn_univ.mp hmain2).congr (fun y => by rfl)

theorem continuous_morseHandleAdjunctionInv {m k : ℕ} (hk : k ≤ m + 1) (c ε r : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hε : 0 < ε) (hεr' : Real.sqrt (2 * ε + 2 * r ^ 2) < data.R) (hr : 0 < r)
    (hcont : Continuous f) :
    Continuous (morseHandleAdjunctionToUpperSublevelInv hk c ε r data hε hεr' hr) := by
  let S₁ : Set {y' : SublevelSpace f (c + r ^ 2 / 2) // y' ∈ morseHandleAdjunctionImage hk c ε r data} :=
    {y : {y' : SublevelSpace f (c + r ^ 2 / 2) // y' ∈ morseHandleAdjunctionImage hk c ε r data} |
      f (y.1 : M) ≤ c - ε}
  let S₂ : Set {y' : SublevelSpace f (c + r ^ 2 / 2) // y' ∈ morseHandleAdjunctionImage hk c ε r data} :=
    {y : {y' : SublevelSpace f (c + r ^ 2 / 2) // y' ∈ morseHandleAdjunctionImage hk c ε r data} |
      (y.1 : M) ∈ data.χ '' (modelHandle hk ε r : Set (MorseModel (m + 1)))}
  have hsrc_all : ∀ w ∈ modelHandle hk ε r, w ∈ data.χ.source := by
    intro w hw
    rcases (by simpa [← modelHandleMap_range hk ε r hε hr] using hw :
      ∃ d : StandardHandle k (m + 1 - k), modelHandleMap hk ε r d = w) with ⟨d, hd⟩
    exact data.closedBall_subset_source w (by
      rw [← hd]
      exact le_trans (modelHandleMap_norm_le hk ε r (le_of_lt hε) d) (le_of_lt hεr'))
  have hclosed₁ : IsClosed S₁ := by
    dsimp [S₁]
    exact IsClosed.preimage (hcont.comp (continuous_subtype_val.comp continuous_subtype_val))
      (isClosed_Iic (a := c - ε))
  have hclosed₂ : IsClosed S₂ := by
    have hcomp : IsCompact (data.χ '' (modelHandle hk ε r : Set (MorseModel (m + 1)))) := by
      have hcomp' : IsCompact (modelHandle hk ε r : Set (MorseModel (m + 1))) := by
        rw [← modelHandleMap_range hk ε r hε hr]
        simpa using (IsCompact.image isCompact_univ (continuous_modelHandleMap hk ε r))
      exact IsCompact.image_of_continuousOn hcomp' (data.χ.continuousOn_toFun.mono (fun w hw => hsrc_all w hw))
    dsimp [S₂]
    exact IsClosed.preimage (continuous_subtype_val.comp continuous_subtype_val)
      hcomp.isClosed
  have hunion : Set.univ = S₁ ∪ S₂ := by
    ext y
    constructor
    · intro hy
      rcases y.2 with h₁ | h₂
      · exact Or.inl h₁
      · exact Or.inr h₂
    · intro hy
      trivial
  exact continuousOn_univ.mp (by
    rw [hunion]
    exact (continuousOn_morseHandleAdjunctionInv_lower hk c ε r data hε hεr' hr).union_of_isClosed
      (continuousOn_morseHandleAdjunctionInv_cell hk c ε r data hε hεr' hr) hclosed₁ hclosed₂)

noncomputable def morseHandleAdjunctionHomeoImage {m k : ℕ} (hk : k ≤ m + 1) (c ε r : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hε : 0 < ε) (hεr' : Real.sqrt (2 * ε + 2 * r ^ 2) < data.R) (hr : 0 < r)
    (hcont : Continuous f) :
    Handle.AdjunctionSpace k (m + 1 - k) (morseAttachingEmbedding hk c ε r data hε (le_of_lt hεr')) ≃ₜ
      {y : SublevelSpace f (c + r ^ 2 / 2) // y ∈ morseHandleAdjunctionImage hk c ε r data} where
  toFun := fun z => ⟨morseHandleAdjunctionToUpperSublevel hk c ε r data hε hεr' z,
    morseHandleAdjunctionToUpperSublevel_mem_image hk c ε r data hε hεr' z⟩
  invFun := morseHandleAdjunctionToUpperSublevelInv hk c ε r data hε hεr' hr
  left_inv := fun z => morseHandleAdjunctionToUpperSublevel_left_inv hk c ε r data hε hεr' hr hcont z
  right_inv := fun y => by
    apply Subtype.ext
    simpa using (morseHandleAdjunctionToUpperSublevel_right_inv hk c ε r data hε hεr' hr y)
  continuous_toFun := Continuous.subtype_mk (continuous_morseHandleAdjunctionToUpperSublevel hk c ε r data hε hεr')
    (fun z => morseHandleAdjunctionToUpperSublevel_mem_image hk c ε r data hε hεr' z)
  continuous_invFun := continuous_morseHandleAdjunctionInv hk c ε r data hε hεr' hr hcont

end ManifoldCellAttachment

end
end DifferentialGeometry.Topology.Morse
