/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Topology.Morse.Attachment.ModelCell.AttachedRegion
import ReasLib.Geometry.DifferentialGeometry.Topology.Attachment.Union
import Mathlib.Topology.Homotopy.Equiv
import ReasLib.Analysis.Calculus.Hadamard

/-! # Cell attachment and smooth rounding in the Morse model

Contracting the positive directions gives a homotopy equivalence between the upper sublevel
and the lower sublevel with a disk attached, also inside a ball. Interpolation along the
cocore makes the rounded handle agree with the rounded lower sublevel on the attaching
region. Together they cover the capped region, and the handle map is smooth and injective. -/

namespace DifferentialGeometry.Topology.Morse

open Filter
open DifferentialGeometry.Topology.Handle
open scoped _root_.Topology

noncomputable section

namespace CellAttachment

noncomputable def lowerCellUnion {n k : ℕ} (hk : k ≤ n) (c ε : ℝ) : Set (MorseModel n) :=
  sublevel (morseNormalForm hk c) (c - ε) ∪
    Set.range (fun x : ClosedCell k => cellMap (Real.sqrt (2 * ε)) (x : EuclideanSpace ℝ (Fin k)))

abbrev upperSublevel {n k : ℕ} (hk : k ≤ n) (c ε : ℝ) : Type :=
  SublevelSpace (morseNormalForm hk c) (c + ε)

abbrev lowerUnion {n k : ℕ} (hk : k ≤ n) (c ε : ℝ) : Type :=
  {y : MorseModel n // y ∈ lowerCellUnion hk c ε}

theorem spineMap_mem_union {n k : ℕ} (hk : k ≤ n) (c ε : ℝ) (hε : 0 < ε)
    (y : MorseModel n) :
    spineMap hk y ∈ lowerCellUnion hk c ε := by
  dsimp [lowerCellUnion]
  by_cases h : 2 * ε ≤ ‖negPart hk y‖ ^ 2
  · exact Or.inl (spineMap_mem_lower hk c ε h)
  · exact Or.inr (spineMap_mem_cell hk ε hε (le_of_not_ge h))

def cellAttachmentMap {n k : ℕ} (hk : k ≤ n) (c ε : ℝ) (hε : 0 < ε) :
    upperSublevel hk c ε → lowerUnion hk c ε :=
  fun y =>
    ⟨spineMap hk y.1, spineMap_mem_union hk c ε hε y.1⟩

theorem cellAttachmentInclusion_mem {n k : ℕ} (hk : k ≤ n) (c ε : ℝ) (hε : 0 ≤ ε)
    (z : lowerUnion hk c ε) :
    z.1 ∈ sublevel (morseNormalForm hk c) (c + ε) := by
  change morseNormalForm hk c z.1 ≤ c + ε
  rcases z.2 with hz | ⟨x, hx⟩
  · have hle : morseNormalForm hk c z.1 ≤ c - ε := by simpa [sublevel] using hz
    linarith
  · rw [← hx]
    simpa [sublevel] using (cellMap_mem_sublevel_upper hk c ε (⟨x, x.2⟩ : ClosedCell k) hε)

def cellAttachmentInclusion {n k : ℕ} (hk : k ≤ n) (c ε : ℝ) (hε : 0 ≤ ε) :
    lowerUnion hk c ε → upperSublevel hk c ε :=
  fun z =>
    ⟨z.1, cellAttachmentInclusion_mem hk c ε hε z⟩

def cellRetractionHomotopyFun {n k : ℕ} (hk : k ≤ n) (c ε : ℝ) :
    Set.Icc (0 : ℝ) 1 × upperSublevel hk c ε → upperSublevel hk c ε :=
  fun p =>
    ⟨cellRetractionStep hk (p.1 : ℝ) p.2.1,
      cellRetractionStep_mem_upper hk c ε (t := p.1.1) (y := p.2.1) p.1.2.1 p.1.2.2 p.2.2⟩

theorem cellRetractionHomotopy_zero {n k : ℕ} (hk : k ≤ n) (c ε : ℝ) (hε : 0 < ε)
    (y : upperSublevel hk c ε) :
    cellRetractionHomotopyFun hk c ε (⟨0, by norm_num⟩, y) =
      cellAttachmentInclusion hk c ε (le_of_lt hε) (cellAttachmentMap hk c ε hε y) := by
  apply Subtype.ext
  dsimp [cellRetractionHomotopyFun, cellAttachmentInclusion, cellAttachmentMap]
  exact cellRetractionStep_spine hk y.1

theorem cellRetractionHomotopy_one {n k : ℕ} (hk : k ≤ n) (c ε : ℝ)
    (y : upperSublevel hk c ε) :
    cellRetractionHomotopyFun hk c ε (⟨1, by norm_num⟩, y) = y := by
  apply Subtype.ext
  dsimp [cellRetractionHomotopyFun]
  exact cellRetractionStep_decompose hk y.1

def cellInclusionStepFun {n k : ℕ} (hk : k ≤ n) (c ε : ℝ) :
    Set.Icc (0 : ℝ) 1 × lowerUnion hk c ε → lowerUnion hk c ε :=
  fun p =>
    ⟨cellRetractionStep hk (p.1 : ℝ) p.2.1, by
      rcases p.2.2 with hz | ⟨x, hx⟩
      · left
        change morseNormalForm hk c (cellRetractionStep hk (p.1 : ℝ) p.2.1) ≤ c - ε
        rw [cellRetractionStep_level hk c p.2.1]
        have hz' : morseNormalForm hk c p.2.1 ≤ c - ε := by simpa [sublevel] using hz
        have hsplit := morseNormalForm_split hk c p.2.1
        rw [hsplit] at hz'
        have hle : (p.1 : ℝ) ^ 2 ≤ 1 := by nlinarith only [sq_nonneg (p.1 : ℝ), p.1.2.1, p.1.2.2]
        nlinarith only [hz', hle, sq_nonneg ‖negPart hk p.2.1‖,
          sq_nonneg ‖posPart hk p.2.1‖]
      · right
        have hposz : posPart hk p.2.1 = 0 := by
          ext j
          rw [← hx]
          dsimp [posPart]
          exact cellMap_posIdx hk (Real.sqrt (2 * ε)) (x : EuclideanSpace ℝ (Fin k)) j
        have hstep : cellRetractionStep hk (p.1 : ℝ) p.2.1 = p.2.1 := by
          calc
            cellRetractionStep hk (p.1 : ℝ) p.2.1
                = recombine hk (negPart hk p.2.1) ((p.1 : ℝ) • posPart hk p.2.1) := rfl
            _ = recombine hk (negPart hk p.2.1) 0 := by rw [hposz, smul_zero]
            _ = recombine hk (negPart hk p.2.1) (posPart hk p.2.1) := by rw [hposz]
            _ = p.2.1 := recombine_decompose hk p.2.1
        rw [hstep]
        exact ⟨x, hx⟩⟩

theorem cellInclusionStep_mem {n k : ℕ} (hk : k ≤ n) (c ε : ℝ)
    (t : Set.Icc (0 : ℝ) 1) (z : lowerUnion hk c ε) :
    cellRetractionStep hk (t : ℝ) z.1 ∈ lowerCellUnion hk c ε := by
  dsimp [lowerCellUnion]
  rcases z.2 with hz | ⟨x, hx⟩
  · left
    change morseNormalForm hk c (cellRetractionStep hk (t : ℝ) z.1) ≤ c - ε
    rw [cellRetractionStep_level hk c z.1]
    have hz' : morseNormalForm hk c z.1 ≤ c - ε := by simpa [sublevel] using hz
    have hsplit := morseNormalForm_split hk c z.1
    rw [hsplit] at hz'
    have hle : (t : ℝ) ^ 2 ≤ 1 := by nlinarith only [sq_nonneg (t : ℝ), t.2.1, t.2.2]
    nlinarith only [hz', hle, sq_nonneg ‖negPart hk z.1‖,
      sq_nonneg ‖posPart hk z.1‖]
  · right
    have hposz : posPart hk z.1 = 0 := by
      ext j
      rw [← hx]
      dsimp [posPart]
      exact cellMap_posIdx hk (Real.sqrt (2 * ε)) (x : EuclideanSpace ℝ (Fin k)) j
    have hstep : cellRetractionStep hk (t : ℝ) z.1 = z.1 := by
      calc
        cellRetractionStep hk (t : ℝ) z.1
            = recombine hk (negPart hk z.1) ((t : ℝ) • posPart hk z.1) := rfl
        _ = recombine hk (negPart hk z.1) 0 := by rw [hposz, smul_zero]
        _ = recombine hk (negPart hk z.1) (posPart hk z.1) := by rw [hposz]
        _ = z.1 := recombine_decompose hk z.1
    rw [hstep]
    exact ⟨x, hx⟩

theorem cellInclusionStep_zero {n k : ℕ} (hk : k ≤ n) (c ε : ℝ) (hε : 0 < ε)
    (z : lowerUnion hk c ε) :
    cellInclusionStepFun hk c ε (⟨0, by norm_num⟩, z) =
      cellAttachmentMap hk c ε hε (cellAttachmentInclusion hk c ε (le_of_lt hε) z) := by
  apply Subtype.ext
  dsimp [cellInclusionStepFun, cellAttachmentMap, cellAttachmentInclusion]
  exact cellRetractionStep_spine hk z.1

theorem cellInclusionStep_one {n k : ℕ} (hk : k ≤ n) (c ε : ℝ)
    (z : lowerUnion hk c ε) :
    cellInclusionStepFun hk c ε (⟨1, by norm_num⟩, z) = z := by
  apply Subtype.ext
  dsimp [cellInclusionStepFun]
  exact cellRetractionStep_decompose hk z.1

theorem continuous_cellAttachmentMap {n k : ℕ} (hk : k ≤ n) (c ε : ℝ) (hε : 0 < ε) :
    Continuous (cellAttachmentMap hk c ε hε) := by
  have h : Continuous (fun y : upperSublevel hk c ε => spineMap hk y.1) :=
    (continuous_spineMap hk).comp continuous_subtype_val
  have hcomp : (fun y : upperSublevel hk c ε =>
      ((cellAttachmentMap hk c ε hε y : lowerUnion hk c ε) : MorseModel n)) =
      fun y => spineMap hk y.1 := by
    funext y
    rfl
  exact (Topology.IsInducing.subtypeVal.continuous_iff).2
    (h.congr fun y => (congrFun hcomp y).symm)

theorem continuous_cellAttachmentInclusion {n k : ℕ} (hk : k ≤ n) (c ε : ℝ) (hε : 0 ≤ ε) :
    Continuous (cellAttachmentInclusion hk c ε hε) := by
  have hcomp : (fun z : lowerUnion hk c ε =>
      ((cellAttachmentInclusion hk c ε hε z : upperSublevel hk c ε) : MorseModel n)) =
      fun z : lowerUnion hk c ε => (z : MorseModel n) := by
    funext z
    rfl
  exact (Topology.IsInducing.subtypeVal.continuous_iff).2
    ((continuous_subtype_val : Continuous (fun z : lowerUnion hk c ε => (z : MorseModel n))).congr
      fun z => (congrFun hcomp z).symm)

theorem continuous_cellRetractionHomotopyFun {n k : ℕ} (hk : k ≤ n) (c ε : ℝ) :
    Continuous (cellRetractionHomotopyFun hk c ε) := by
  have hpair : Continuous (fun p : Set.Icc (0 : ℝ) 1 × upperSublevel hk c ε =>
      (p.1, p.2.1)) :=
    continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  have h : Continuous (fun p : Set.Icc (0 : ℝ) 1 × upperSublevel hk c ε =>
      cellRetractionStep hk (p.1 : ℝ) p.2.1) :=
    continuous_cellRetractionStep hk |>.comp hpair
  have hcomp : (fun p : Set.Icc (0 : ℝ) 1 × upperSublevel hk c ε =>
      ((cellRetractionHomotopyFun hk c ε p : upperSublevel hk c ε) : MorseModel n)) =
      fun p => cellRetractionStep hk (p.1 : ℝ) p.2.1 := by
    funext p
    rfl
  exact (Topology.IsInducing.subtypeVal.continuous_iff).2
    (h.congr fun p => (congrFun hcomp p).symm)

theorem continuous_cellInclusionStepFun {n k : ℕ} (hk : k ≤ n) (c ε : ℝ) :
    Continuous (cellInclusionStepFun hk c ε) := by
  have hpair : Continuous (fun p : Set.Icc (0 : ℝ) 1 × lowerUnion hk c ε =>
      (p.1, p.2.1)) :=
    continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  have h : Continuous (fun p : Set.Icc (0 : ℝ) 1 × lowerUnion hk c ε =>
      cellRetractionStep hk (p.1 : ℝ) p.2.1) :=
    continuous_cellRetractionStep hk |>.comp hpair
  have hcomp : (fun p : Set.Icc (0 : ℝ) 1 × lowerUnion hk c ε =>
      ((cellInclusionStepFun hk c ε p : lowerUnion hk c ε) : MorseModel n)) =
      fun p => cellRetractionStep hk (p.1 : ℝ) p.2.1 := by
    funext p
    rfl
  exact (Topology.IsInducing.subtypeVal.continuous_iff).2
    (h.congr fun p => (congrFun hcomp p).symm)

private noncomputable def cellAttachmentMapC {n k : ℕ} (hk : k ≤ n) (c ε : ℝ) (hε : 0 < ε) :
    C(upperSublevel hk c ε, lowerUnion hk c ε) :=
  ⟨cellAttachmentMap hk c ε hε, continuous_cellAttachmentMap hk c ε hε⟩

private noncomputable def cellAttachmentInclusionC {n k : ℕ} (hk : k ≤ n) (c ε : ℝ) (hε : 0 ≤ ε) :
    C(lowerUnion hk c ε, upperSublevel hk c ε) :=
  ⟨cellAttachmentInclusion hk c ε hε, continuous_cellAttachmentInclusion hk c ε hε⟩

noncomputable def cellRetractionHomotopy {n k : ℕ} (hk : k ≤ n) (c ε : ℝ) (hε : 0 < ε) :
    ContinuousMap.Homotopy
      ((cellAttachmentInclusionC hk c ε (le_of_lt hε)).comp (cellAttachmentMapC hk c ε hε))
      (ContinuousMap.id (upperSublevel hk c ε)) where
  toFun := ContinuousMap.mk (cellRetractionHomotopyFun hk c ε) (continuous_cellRetractionHomotopyFun hk c ε)
  map_zero_left := by
    intro y
    exact cellRetractionHomotopy_zero hk c ε hε y
  map_one_left := by
    intro y
    exact cellRetractionHomotopy_one hk c ε y

noncomputable def cellInclusionHomotopy {n k : ℕ} (hk : k ≤ n) (c ε : ℝ) (hε : 0 < ε) :
    ContinuousMap.Homotopy
      ((cellAttachmentMapC hk c ε hε).comp (cellAttachmentInclusionC hk c ε (le_of_lt hε)))
      (ContinuousMap.id (lowerUnion hk c ε)) where
  toFun := ContinuousMap.mk (cellInclusionStepFun hk c ε) (continuous_cellInclusionStepFun hk c ε)
  map_zero_left := by
    intro z
    exact cellInclusionStep_zero hk c ε hε z
  map_one_left := by
    intro z
    exact cellInclusionStep_one hk c ε z

noncomputable def cellAttachmentHomotopyEquiv {n k : ℕ} (hk : k ≤ n) (c ε : ℝ) (hε : 0 < ε) :
    ContinuousMap.HomotopyEquiv (upperSublevel hk c ε) (lowerUnion hk c ε) where
  toFun := cellAttachmentMapC hk c ε hε
  invFun := cellAttachmentInclusionC hk c ε (le_of_lt hε)
  left_inv := ⟨cellRetractionHomotopy hk c ε hε⟩
  right_inv := ⟨cellInclusionHomotopy hk c ε hε⟩

noncomputable def cellAttachmentAdjunctionHomeo {n k : ℕ} (hk : k ≤ n) (c ε : ℝ) (hε : 0 < ε) :
    CellAdjunctionSpace k (attachMap hk c ε (le_of_lt hε)) ≃ₜ lowerUnion hk c ε := by
  refine cellAdjunctionHomeomorphUnionImage (n := k) (φ := attachMap hk c ε (le_of_lt hε))
    (c := fun x : ClosedCell k => cellMap (Real.sqrt (2 * ε)) (x : EuclideanSpace ℝ (Fin k)))
    ?hφ ?hc ?hcont ?hinterior ?hclosed
  · intro b
    rfl
  · exact cellMap_injective hk ε hε
  · exact continuous_cellMap (Real.sqrt (2 * ε))
  · exact cellInterior_disjoint hk c ε hε
  · exact isClosed_sublevel_normalForm hk c (c - ε)

noncomputable def cellAttachmentModel {n k : ℕ} (hk : k ≤ n) (c ε : ℝ) (hε : 0 < ε) :
    ContinuousMap.HomotopyEquiv (upperSublevel hk c ε)
      (CellAdjunctionSpace k (attachMap hk c ε (le_of_lt hε))) :=
  (cellAttachmentHomotopyEquiv hk c ε hε).trans
    (cellAttachmentAdjunctionHomeo hk c ε hε).symm.toHomotopyEquiv

/-! ## Cell attachment inside a ball -/

abbrev ballUpperSublevel {n k : ℕ} (hk : k ≤ n) (c ε R : ℝ) : Type :=
  {y : MorseModel n // y ∈ sublevel (morseNormalForm hk c) (c + ε) ∧ morseNorm n y ≤ R}

abbrev ballLowerUnion {n k : ℕ} (hk : k ≤ n) (c ε R : ℝ) : Type :=
  {y : MorseModel n //
    (y ∈ sublevel (morseNormalForm hk c) (c - ε) ∧ morseNorm n y ≤ R) ∨
      y ∈ Set.range (fun x : ClosedCell k => cellMap (Real.sqrt (2 * ε)) (x : EuclideanSpace ℝ (Fin k)))}

theorem mem_ballLowerUnion_iff {n k : ℕ} (hk : k ≤ n) (c ε R : ℝ)
    (hR : Real.sqrt (2 * ε) ≤ R) (y : MorseModel n) :
    y ∈ lowerCellUnion hk c ε ∧ morseNorm n y ≤ R ↔
      (y ∈ sublevel (morseNormalForm hk c) (c - ε) ∧ morseNorm n y ≤ R) ∨
        y ∈ Set.range (fun x : ClosedCell k => cellMap (Real.sqrt (2 * ε)) (x : EuclideanSpace ℝ (Fin k))) := by
  constructor
  · rintro ⟨h | ⟨x, hx⟩, hb⟩
    · exact Or.inl ⟨h, hb⟩
    · exact Or.inr ⟨x, hx⟩
  · rintro (h | ⟨x, hx⟩)
    · exact ⟨Or.inl h.1, h.2⟩
    · rw [← hx]
      exact ⟨Or.inr ⟨x, rfl⟩, norm_cellMap_le hk ε R hR (x : EuclideanSpace ℝ (Fin k)) x.2⟩

theorem norm_le_of_mem_ballLowerUnion {n k : ℕ} (hk : k ≤ n) (c ε R : ℝ)
    (hR : Real.sqrt (2 * ε) ≤ R) {y : MorseModel n}
    (h : (y ∈ sublevel (morseNormalForm hk c) (c - ε) ∧ morseNorm n y ≤ R) ∨
      y ∈ Set.range (fun x : ClosedCell k => cellMap (Real.sqrt (2 * ε)) (x : EuclideanSpace ℝ (Fin k)))) :
    morseNorm n y ≤ R := by
  rcases h with h | ⟨x, hx⟩
  · exact h.2
  · rw [← hx]
    exact norm_cellMap_le hk ε R hR (x : EuclideanSpace ℝ (Fin k)) x.2

def ballCellAttachmentMap {n k : ℕ} (hk : k ≤ n) (c ε R : ℝ) (hε : 0 < ε)
    (y : ballUpperSublevel hk c ε R) : ballLowerUnion hk c ε R :=
  ⟨spineMap hk y.1, by
    rcases spineMap_mem_union hk c ε hε y.1 with h | ⟨x, hx⟩
    · exact Or.inl ⟨h, le_trans (norm_spineMap_le hk y.1) y.2.2⟩
    · exact Or.inr ⟨x, hx⟩⟩

def ballCellAttachmentInclusion {n k : ℕ} (hk : k ≤ n) (c ε R : ℝ) (hε : 0 ≤ ε)
    (hR : Real.sqrt (2 * ε) ≤ R) (z : ballLowerUnion hk c ε R) : ballUpperSublevel hk c ε R :=
  ⟨z.1, by
    constructor
    · exact cellAttachmentInclusion_mem hk c ε hε ⟨z.1, by
        rcases z.2 with h | ⟨x, hx⟩
        · exact Or.inl h.1
        · exact Or.inr ⟨x, hx⟩⟩
    · exact norm_le_of_mem_ballLowerUnion hk c ε R hR z.2⟩

def ballCellRetractionHomotopyFun {n k : ℕ} (hk : k ≤ n) (c ε R : ℝ) :
    Set.Icc (0 : ℝ) 1 × ballUpperSublevel hk c ε R → ballUpperSublevel hk c ε R :=
  fun p =>
    ⟨cellRetractionStep hk (p.1 : ℝ) p.2.1,
      ⟨cellRetractionStep_mem_upper hk c ε (t := p.1.1) (y := p.2.1) p.1.2.1 p.1.2.2 p.2.2.1,
        le_trans (norm_cellRetractionStep_le hk p.1.2.1 p.1.2.2 p.2.1) p.2.2.2⟩⟩

def ballCellInclusionStepFun {n k : ℕ} (hk : k ≤ n) (c ε R : ℝ) (hR : Real.sqrt (2 * ε) ≤ R) :
    Set.Icc (0 : ℝ) 1 × ballLowerUnion hk c ε R → ballLowerUnion hk c ε R :=
  fun p =>
    ⟨cellRetractionStep hk (p.1 : ℝ) p.2.1, by
      have hmem : cellRetractionStep hk (p.1 : ℝ) p.2.1 ∈ lowerCellUnion hk c ε :=
        cellInclusionStep_mem hk c ε p.1 ⟨p.2.1, by
          rcases p.2.2 with h | ⟨x, hx⟩
          · exact Or.inl h.1
          · exact Or.inr ⟨x, hx⟩⟩
      rcases hmem with h | ⟨x, hx⟩
      · exact Or.inl ⟨h, le_trans (norm_cellRetractionStep_le hk p.1.2.1 p.1.2.2 p.2.1)
          (norm_le_of_mem_ballLowerUnion hk c ε R hR p.2.2)⟩
      · exact Or.inr ⟨x, hx⟩⟩

theorem ballCellRetractionHomotopy_zero {n k : ℕ} (hk : k ≤ n) (c ε R : ℝ) (hε : 0 < ε)
    (hR : Real.sqrt (2 * ε) ≤ R) (y : ballUpperSublevel hk c ε R) :
    ballCellRetractionHomotopyFun hk c ε R (⟨0, by norm_num⟩, y) =
      ballCellAttachmentInclusion hk c ε R (le_of_lt hε) hR (ballCellAttachmentMap hk c ε R hε y) := by
  apply Subtype.ext
  dsimp [ballCellRetractionHomotopyFun, ballCellAttachmentInclusion, ballCellAttachmentMap]
  exact cellRetractionStep_spine hk y.1

theorem ballCellRetractionHomotopy_one {n k : ℕ} (hk : k ≤ n) (c ε R : ℝ)
    (y : ballUpperSublevel hk c ε R) :
    ballCellRetractionHomotopyFun hk c ε R (⟨1, by norm_num⟩, y) = y := by
  apply Subtype.ext
  dsimp [ballCellRetractionHomotopyFun]
  exact cellRetractionStep_decompose hk y.1

theorem ballCellInclusionStep_zero {n k : ℕ} (hk : k ≤ n) (c ε R : ℝ) (hε : 0 < ε)
    (hR : Real.sqrt (2 * ε) ≤ R) (z : ballLowerUnion hk c ε R) :
    ballCellInclusionStepFun hk c ε R hR (⟨0, by norm_num⟩, z) =
      ballCellAttachmentMap hk c ε R hε (ballCellAttachmentInclusion hk c ε R (le_of_lt hε) hR z) := by
  apply Subtype.ext
  dsimp [ballCellInclusionStepFun, ballCellAttachmentMap, ballCellAttachmentInclusion]
  exact cellRetractionStep_spine hk z.1

theorem ballCellInclusionStep_one {n k : ℕ} (hk : k ≤ n) (c ε R : ℝ) (hR : Real.sqrt (2 * ε) ≤ R)
    (z : ballLowerUnion hk c ε R) :
    ballCellInclusionStepFun hk c ε R hR (⟨1, by norm_num⟩, z) = z := by
  apply Subtype.ext
  dsimp [ballCellInclusionStepFun]
  exact cellRetractionStep_decompose hk z.1

theorem continuous_ballCellAttachmentMap {n k : ℕ} (hk : k ≤ n) (c ε R : ℝ) (hε : 0 < ε) :
    Continuous (ballCellAttachmentMap hk c ε R hε) := by
  have h : Continuous (fun y : ballUpperSublevel hk c ε R => spineMap hk y.1) :=
    (continuous_spineMap hk).comp continuous_subtype_val
  have hcomp : (fun y : ballUpperSublevel hk c ε R =>
      ((ballCellAttachmentMap hk c ε R hε y : ballLowerUnion hk c ε R) : MorseModel n)) =
      fun y => spineMap hk y.1 := by
    funext y
    rfl
  exact (Topology.IsInducing.subtypeVal.continuous_iff).2
    (h.congr fun y => (congrFun hcomp y).symm)

theorem continuous_ballCellAttachmentInclusion {n k : ℕ} (hk : k ≤ n) (c ε R : ℝ) (hε : 0 ≤ ε)
    (hR : Real.sqrt (2 * ε) ≤ R) : Continuous (ballCellAttachmentInclusion hk c ε R hε hR) := by
  have hcomp : (fun z : ballLowerUnion hk c ε R =>
      ((ballCellAttachmentInclusion hk c ε R hε hR z : ballUpperSublevel hk c ε R) : MorseModel n)) =
      fun z : ballLowerUnion hk c ε R => (z : MorseModel n) := by
    funext z
    rfl
  exact (Topology.IsInducing.subtypeVal.continuous_iff).2
    ((continuous_subtype_val : Continuous (fun z : ballLowerUnion hk c ε R => (z : MorseModel n))).congr
      fun z => (congrFun hcomp z).symm)

theorem continuous_ballCellRetractionHomotopyFun {n k : ℕ} (hk : k ≤ n) (c ε R : ℝ) :
    Continuous (ballCellRetractionHomotopyFun hk c ε R) := by
  have hpair : Continuous (fun p : Set.Icc (0 : ℝ) 1 × ballUpperSublevel hk c ε R =>
      (p.1, p.2.1)) :=
    continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  have h : Continuous (fun p : Set.Icc (0 : ℝ) 1 × ballUpperSublevel hk c ε R =>
      cellRetractionStep hk (p.1 : ℝ) p.2.1) :=
    continuous_cellRetractionStep hk |>.comp hpair
  have hcomp : (fun p : Set.Icc (0 : ℝ) 1 × ballUpperSublevel hk c ε R =>
      ((ballCellRetractionHomotopyFun hk c ε R p : ballUpperSublevel hk c ε R) : MorseModel n)) =
      fun p => cellRetractionStep hk (p.1 : ℝ) p.2.1 := by
    funext p
    rfl
  exact (Topology.IsInducing.subtypeVal.continuous_iff).2
    (h.congr fun p => (congrFun hcomp p).symm)

theorem continuous_ballCellInclusionStepFun {n k : ℕ} (hk : k ≤ n) (c ε R : ℝ)
    (hR : Real.sqrt (2 * ε) ≤ R) : Continuous (ballCellInclusionStepFun hk c ε R hR) := by
  have hpair : Continuous (fun p : Set.Icc (0 : ℝ) 1 × ballLowerUnion hk c ε R =>
      (p.1, p.2.1)) :=
    continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  have h : Continuous (fun p : Set.Icc (0 : ℝ) 1 × ballLowerUnion hk c ε R =>
      cellRetractionStep hk (p.1 : ℝ) p.2.1) :=
    continuous_cellRetractionStep hk |>.comp hpair
  have hcomp : (fun p : Set.Icc (0 : ℝ) 1 × ballLowerUnion hk c ε R =>
      ((ballCellInclusionStepFun hk c ε R hR p : ballLowerUnion hk c ε R) : MorseModel n)) =
      fun p => cellRetractionStep hk (p.1 : ℝ) p.2.1 := by
    funext p
    rfl
  exact (Topology.IsInducing.subtypeVal.continuous_iff).2
    (h.congr fun p => (congrFun hcomp p).symm)

private noncomputable def ballCellAttachmentMapC {n k : ℕ} (hk : k ≤ n) (c ε R : ℝ) (hε : 0 < ε) :
    C(ballUpperSublevel hk c ε R, ballLowerUnion hk c ε R) :=
  ⟨ballCellAttachmentMap hk c ε R hε, continuous_ballCellAttachmentMap hk c ε R hε⟩

private noncomputable def ballCellAttachmentInclusionC {n k : ℕ} (hk : k ≤ n) (c ε R : ℝ) (hε : 0 ≤ ε)
    (hR : Real.sqrt (2 * ε) ≤ R) : C(ballLowerUnion hk c ε R, ballUpperSublevel hk c ε R) :=
  ⟨ballCellAttachmentInclusion hk c ε R hε hR, continuous_ballCellAttachmentInclusion hk c ε R hε hR⟩

noncomputable def ballCellRetractionHomotopy {n k : ℕ} (hk : k ≤ n) (c ε R : ℝ) (hε : 0 < ε)
    (hR : Real.sqrt (2 * ε) ≤ R) :
    ContinuousMap.Homotopy
      ((ballCellAttachmentInclusionC hk c ε R (le_of_lt hε) hR).comp
        (ballCellAttachmentMapC hk c ε R hε))
      (ContinuousMap.id (ballUpperSublevel hk c ε R)) where
  toFun := ContinuousMap.mk (ballCellRetractionHomotopyFun hk c ε R)
    (continuous_ballCellRetractionHomotopyFun hk c ε R)
  map_zero_left := by
    intro y
    exact ballCellRetractionHomotopy_zero hk c ε R hε hR y
  map_one_left := by
    intro y
    exact ballCellRetractionHomotopy_one hk c ε R y

noncomputable def ballCellInclusionHomotopy {n k : ℕ} (hk : k ≤ n) (c ε R : ℝ) (hε : 0 < ε)
    (hR : Real.sqrt (2 * ε) ≤ R) :
    ContinuousMap.Homotopy
      ((ballCellAttachmentMapC hk c ε R hε).comp
        (ballCellAttachmentInclusionC hk c ε R (le_of_lt hε) hR))
      (ContinuousMap.id (ballLowerUnion hk c ε R)) where
  toFun := ContinuousMap.mk (ballCellInclusionStepFun hk c ε R hR)
    (continuous_ballCellInclusionStepFun hk c ε R hR)
  map_zero_left := by
    intro z
    exact ballCellInclusionStep_zero hk c ε R hε hR z
  map_one_left := by
    intro z
    exact ballCellInclusionStep_one hk c ε R hR z

noncomputable def ballCellAttachmentHomotopyEquiv {n k : ℕ} (hk : k ≤ n) (c ε R : ℝ) (hε : 0 < ε)
    (hR : Real.sqrt (2 * ε) ≤ R) :
    ContinuousMap.HomotopyEquiv (ballUpperSublevel hk c ε R) (ballLowerUnion hk c ε R) where
  toFun := ballCellAttachmentMapC hk c ε R hε
  invFun := ballCellAttachmentInclusionC hk c ε R (le_of_lt hε) hR
  left_inv := ⟨ballCellRetractionHomotopy hk c ε R hε hR⟩
  right_inv := ⟨ballCellInclusionHomotopy hk c ε R hε hR⟩

def ballAttachMap {n k : ℕ} (hk : k ≤ n) (c ε R : ℝ) (hε : 0 ≤ ε) (hR : Real.sqrt (2 * ε) ≤ R)
    (x : CellBoundary k) : {y : MorseModel n // y ∈ sublevel (morseNormalForm hk c) (c - ε) ∧ morseNorm n y ≤ R} :=
  ⟨cellMap (Real.sqrt (2 * ε)) (x : EuclideanSpace ℝ (Fin k)), by
    constructor
    · change morseNormalForm hk c (cellMap (Real.sqrt (2 * ε)) (x : EuclideanSpace ℝ (Fin k))) ≤ c - ε
      have hf := morseNormalForm_cellMap hk c (Real.sqrt (2 * ε)) (x : EuclideanSpace ℝ (Fin k))
      rw [hf]
      have hnorm : ‖(x : EuclideanSpace ℝ (Fin k))‖ = 1 := x.2
      have hsq : (Real.sqrt (2 * ε)) ^ 2 = 2 * ε := by
        rw [Real.sq_sqrt (by positivity : 0 ≤ 2 * ε)]
      rw [hsq, hnorm]
      linarith
    · exact norm_cellMap_le hk ε R hR (x : EuclideanSpace ℝ (Fin k)) (le_of_eq x.2)⟩

noncomputable def ballCellAdjunctionHomeo {n k : ℕ} (hk : k ≤ n) (c ε R : ℝ) (hε : 0 < ε)
    (hR : Real.sqrt (2 * ε) ≤ R) :
    CellAdjunctionSpace k (ballAttachMap hk c ε R (le_of_lt hε) hR) ≃ₜ ballLowerUnion hk c ε R := by
  refine cellAdjunctionHomeomorphUnionImage (n := k) (φ := ballAttachMap hk c ε R (le_of_lt hε) hR)
    (c := fun x : ClosedCell k => cellMap (Real.sqrt (2 * ε)) (x : EuclideanSpace ℝ (Fin k)))
    ?hφ ?hc ?hcont ?hinterior ?hclosed
  · intro b
    rfl
  · exact cellMap_injective hk ε hε
  · exact continuous_cellMap (Real.sqrt (2 * ε))
  · refine Set.disjoint_left.mpr ?_
    intro y hyA hyB
    exact (Set.disjoint_left.mp (cellInterior_disjoint hk c ε hε)) hyA hyB.1
  · have hclosed : IsClosed {y : MorseModel n |
        y ∈ sublevel (morseNormalForm hk c) (c - ε) ∧ morseNorm n y ≤ R} := by
      have hcont : Continuous (fun y : MorseModel n => morseNorm n y) :=
        continuous_norm.comp (PiLp.continuous_toLp 2 (fun _ : Fin n => ℝ))
      exact (isClosed_sublevel_normalForm hk c (c - ε)).inter (isClosed_Iic.preimage hcont)
    exact hclosed

noncomputable def ballCellAttachmentModel {n k : ℕ} (hk : k ≤ n) (c ε R : ℝ) (hε : 0 < ε)
    (hR : Real.sqrt (2 * ε) ≤ R) :
    ContinuousMap.HomotopyEquiv (ballUpperSublevel hk c ε R)
      (CellAdjunctionSpace k (ballAttachMap hk c ε R (le_of_lt hε) hR)) :=
  (ballCellAttachmentHomotopyEquiv hk c ε R hε hR).trans
    (ballCellAdjunctionHomeo hk c ε R hε hR).symm.toHomotopyEquiv

/-! ## Rounding the lower sublevel -/

noncomputable def modelRoundGap (ε r δ : ℝ) (t : ℝ) : ℝ :=
  t - 2 * ε - smoothCap ε r δ t

theorem contDiff_modelRoundGap (ε r δ : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (modelRoundGap ε r δ) := by
  have hlin : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => t - 2 * ε) := by fun_prop
  change ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => t - 2 * ε - smoothCap ε r δ t)
  exact hlin.sub (smoothCap_contDiff ε r δ)

theorem modelRoundGap_nonpos_of_le {ε r δ t : ℝ} (ht : t ≤ r ^ 2 + 2 * ε) :
    modelRoundGap ε r δ t ≤ 0 := by
  dsimp [modelRoundGap]
  have hcoef : t - 2 * ε - r ^ 2 ≤ 0 := by nlinarith only [ht]
  have hτ0 : 0 ≤ Real.smoothTransition ((t - (r ^ 2 + 2 * ε - δ)) / (2 * δ)) :=
    Real.smoothTransition.nonneg _
  have hτ1 : Real.smoothTransition ((t - (r ^ 2 + 2 * ε - δ)) / (2 * δ)) ≤ 1 :=
    Real.smoothTransition.le_one _
  change t - 2 * ε - (r ^ 2 + (t - 2 * ε - r ^ 2) *
    Real.smoothTransition ((t - (r ^ 2 + 2 * ε - δ)) / (2 * δ))) ≤ 0
  have hmul : (t - 2 * ε - r ^ 2) *
      (1 - Real.smoothTransition ((t - (r ^ 2 + 2 * ε - δ)) / (2 * δ))) ≤ 0 := by
    nlinarith only [hcoef, hτ0, hτ1]
  nlinarith only [hmul]

noncomputable def modelRoundDip (ε r δ θ : ℝ) (t : ℝ) : ℝ :=
  Real.smoothTransition ((t - (r ^ 2 + 2 * ε - θ)) / θ) * modelRoundGap ε r δ t

theorem contDiff_modelRoundDip {ε r δ θ : ℝ} :
    ContDiff ℝ (⊤ : ℕ∞) (modelRoundDip ε r δ θ) := by
  have htr : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ =>
      Real.smoothTransition ((t - (r ^ 2 + 2 * ε - θ)) / θ)) := by fun_prop
  have hgap : ContDiff ℝ (⊤ : ℕ∞) (modelRoundGap ε r δ) := contDiff_modelRoundGap ε r δ
  change ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ =>
    Real.smoothTransition ((t - (r ^ 2 + 2 * ε - θ)) / θ) * modelRoundGap ε r δ t)
  exact htr.mul hgap

noncomputable def modelRoundBound (ε r δ θ : ℝ) (t : ℝ) : ℝ :=
  t - 2 * ε - modelRoundDip ε r δ θ t

theorem contDiff_modelRoundBound {ε r δ θ : ℝ} :
    ContDiff ℝ (⊤ : ℕ∞) (modelRoundBound ε r δ θ) := by
  have hlin : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => t - 2 * ε) := by fun_prop
  have hdip : ContDiff ℝ (⊤ : ℕ∞) (modelRoundDip ε r δ θ) := contDiff_modelRoundDip
  change ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => t - 2 * ε - modelRoundDip ε r δ θ t)
  exact hlin.sub hdip

theorem modelRoundBound_eq_self_of_le {ε r δ θ t : ℝ} (hθ : 0 < θ)
    (ht : t ≤ r ^ 2 + 2 * ε - θ) :
    modelRoundBound ε r δ θ t = t - 2 * ε := by
  dsimp [modelRoundBound, modelRoundDip, modelRoundGap]
  have harg : (t - (r ^ 2 + 2 * ε - θ)) / θ ≤ 0 := by
    have hden : 0 < θ := hθ
    exact (div_le_iff₀ hden).2 (by nlinarith only [ht])
  rw [Real.smoothTransition.zero_of_nonpos harg]
  ring

theorem modelRoundBound_eq_self_of_ge {ε r δ θ t : ℝ} (hθ : 0 < θ) (hδ : 0 < δ)
    (ht : r ^ 2 + 2 * ε + δ ≤ t) :
    modelRoundBound ε r δ θ t = t - 2 * ε := by
  dsimp [modelRoundBound, modelRoundDip, modelRoundGap]
  have harg : 1 ≤ (t - (r ^ 2 + 2 * ε - θ)) / θ := by
    have hden : 0 < θ := hθ
    exact (le_div_iff₀ hden).2 (by nlinarith only [hθ, hδ, ht])
  rw [Real.smoothTransition.one_of_one_le harg]
  rw [smoothCap_upper hδ ht]
  ring

theorem modelRoundBound_le_smoothCap {ε r δ θ t : ℝ} (hθ : 0 < θ) :
    modelRoundBound ε r δ θ t ≤ smoothCap ε r δ t := by
  by_cases ht : t ≤ r ^ 2 + 2 * ε
  · have hgap : modelRoundGap ε r δ t ≤ 0 := modelRoundGap_nonpos_of_le ht
    have hτ0 : 0 ≤ Real.smoothTransition ((t - (r ^ 2 + 2 * ε - θ)) / θ) :=
      Real.smoothTransition.nonneg _
    have hτ1 : Real.smoothTransition ((t - (r ^ 2 + 2 * ε - θ)) / θ) ≤ 1 :=
      Real.smoothTransition.le_one _
    dsimp [modelRoundBound, modelRoundDip, modelRoundGap] at hgap ⊢
    have hmul : (1 - Real.smoothTransition ((t - (r ^ 2 + 2 * ε - θ)) / θ)) *
        (t - 2 * ε - smoothCap ε r δ t) ≤ 0 := by
      nlinarith only [hgap, hτ0, hτ1]
    nlinarith only [hmul]
  · have ht0 : r ^ 2 + 2 * ε ≤ t := le_of_not_ge ht
    have hτ1 : 1 ≤ (t - (r ^ 2 + 2 * ε - θ)) / θ := by
      have hden : 0 < θ := hθ
      exact (le_div_iff₀ hden).2 (by nlinarith only [ht0])
    dsimp [modelRoundBound, modelRoundDip, modelRoundGap]
    rw [Real.smoothTransition.one_of_one_le hτ1]
    linarith

noncomputable def modelRoundRatio (ε r δ : ℝ) (t : ℝ) : ℝ :=
  smoothCap ε r δ t / (t - 2 * ε)

theorem contDiffOn_modelRoundRatio {ε r δ : ℝ} :
    ContDiffOn ℝ (⊤ : ℕ∞) (modelRoundRatio ε r δ) {t : ℝ | 2 * ε < t} := by
  have hsc : ContDiffOn ℝ (⊤ : ℕ∞) (fun t : ℝ => smoothCap ε r δ t)
      {t : ℝ | 2 * ε < t} := by
    exact (smoothCap_contDiff ε r δ).contDiffOn.mono (Set.subset_univ _)
  have hid : ContDiffOn ℝ (⊤ : ℕ∞) (fun t : ℝ => t - 2 * ε)
      {t : ℝ | 2 * ε < t} := by
    fun_prop
  have hdiv : ContDiffOn ℝ (⊤ : ℕ∞) (fun t : ℝ => smoothCap ε r δ t / (t - 2 * ε))
      {t : ℝ | 2 * ε < t} := by
    refine ContDiffOn.div hsc hid (s := {t : ℝ | 2 * ε < t}) ?_
    intro t ht
    change 2 * ε < t at ht
    linarith [ht]
  change ContDiffOn ℝ (⊤ : ℕ∞) (fun t : ℝ => smoothCap ε r δ t / (t - 2 * ε))
    {t : ℝ | 2 * ε < t}
  exact hdiv

noncomputable def modelRoundScale (ε r δ θ : ℝ) (t : ℝ) : ℝ :=
  1 - Real.smoothTransition ((t - (r ^ 2 + 2 * ε - θ)) / θ) *
    (1 - Real.sqrt (modelRoundRatio ε r δ t))

theorem contDiff_modelRoundScale {ε r δ θ : ℝ} (hθ : 0 < θ) (hδ : 0 < δ) (hδr : δ < r ^ 2)
    (hθr : θ < r ^ 2) : ContDiff ℝ (⊤ : ℕ∞) (modelRoundScale ε r δ θ) := by
  have htr : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ =>
      Real.smoothTransition ((t - (r ^ 2 + 2 * ε - θ)) / θ)) := by
    fun_prop
  have hU₁ : ContDiffOn ℝ (⊤ : ℕ∞) (modelRoundScale ε r δ θ)
      {t : ℝ | t < r ^ 2 + 2 * ε - θ} := by
    exact ContDiffOn.congr (f := fun _ : ℝ => (1 : ℝ))
      (s := {t : ℝ | t < r ^ 2 + 2 * ε - θ})
      (by simpa using
        (contDiff_const : ContDiff ℝ (⊤ : ℕ∞) (fun _ : ℝ => (1 : ℝ))).contDiffOn)
      (by
        intro t ht
        change t < r ^ 2 + 2 * ε - θ at ht
        dsimp [modelRoundScale]
        have harg : (t - (r ^ 2 + 2 * ε - θ)) / θ ≤ 0 := by
          have hden : 0 < θ := hθ
          exact (div_le_iff₀ hden).2 (by nlinarith only [ht])
        rw [Real.smoothTransition.zero_of_nonpos harg]
        ring)
  have hratio : ContDiffOn ℝ (⊤ : ℕ∞) (modelRoundRatio ε r δ)
      {t : ℝ | 2 * ε < t} :=
    contDiffOn_modelRoundRatio (ε := ε) (r := r) (δ := δ)
  have hsqrt : ContDiffOn ℝ (⊤ : ℕ∞) (fun t : ℝ => Real.sqrt (modelRoundRatio ε r δ t))
      {t : ℝ | 2 * ε < t} := by
    refine hratio.sqrt ?_
    intro t ht
    change 2 * ε < t at ht
    have hscpos : 0 < smoothCap ε r δ t := smoothCap_pos hδ hδr
    have hdenpos : 0 < t - 2 * ε := by linarith [ht]
    dsimp [modelRoundRatio]
    exact ne_of_gt (div_pos hscpos hdenpos)
  have hmain : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun t : ℝ => Real.smoothTransition ((t - (r ^ 2 + 2 * ε - θ)) / θ) *
        (1 - Real.sqrt (modelRoundRatio ε r δ t))) {t : ℝ | 2 * ε < t} := by
    have htr' : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun t : ℝ => Real.smoothTransition ((t - (r ^ 2 + 2 * ε - θ)) / θ))
        {t : ℝ | 2 * ε < t} :=
      htr.contDiffOn.mono (Set.subset_univ _)
    have hsub : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun t : ℝ => 1 - Real.sqrt (modelRoundRatio ε r δ t))
        {t : ℝ | 2 * ε < t} :=
      (contDiff_const : ContDiff ℝ (⊤ : ℕ∞) (fun _ : ℝ => (1 : ℝ))).contDiffOn.sub hsqrt
    exact htr'.mul hsub
  have hU₂ : ContDiffOn ℝ (⊤ : ℕ∞) (modelRoundScale ε r δ θ)
      {t : ℝ | 2 * ε < t} := by
    change ContDiffOn ℝ (⊤ : ℕ∞) (fun t : ℝ =>
      1 - Real.smoothTransition ((t - (r ^ 2 + 2 * ε - θ)) / θ) *
        (1 - Real.sqrt (modelRoundRatio ε r δ t))) {t : ℝ | 2 * ε < t}
    exact (contDiff_const : ContDiff ℝ (⊤ : ℕ∞) (fun _ : ℝ => (1 : ℝ))).contDiffOn.sub hmain
  rw [contDiff_iff_contDiffAt]
  intro t
  by_cases ht : t < r ^ 2 + 2 * ε - θ
  · exact hU₁.contDiffAt (by exact (isOpen_Iio.mem_nhds ht))
  · have ht2 : 2 * ε < t := by
      have hle : r ^ 2 + 2 * ε - θ ≤ t := le_of_not_gt ht
      nlinarith only [hθr, hle]
    exact hU₂.contDiffAt (by exact (isOpen_Ioi.mem_nhds ht2))

theorem modelRoundScale_eq_one_of_le {ε r δ θ t : ℝ} (hθ : 0 < θ)
    (ht : t ≤ r ^ 2 + 2 * ε - θ) :
    modelRoundScale ε r δ θ t = 1 := by
  dsimp [modelRoundScale]
  have harg : (t - (r ^ 2 + 2 * ε - θ)) / θ ≤ 0 := by
    have hden : 0 < θ := hθ
    exact (div_le_iff₀ hden).2 (by nlinarith only [ht])
  rw [Real.smoothTransition.zero_of_nonpos harg]
  ring

theorem modelRoundScale_eq_one_of_ge {ε r δ θ t : ℝ} (hθ : 0 < θ) (hδ : 0 < δ)
    (ht : r ^ 2 + 2 * ε + δ ≤ t) :
    modelRoundScale ε r δ θ t = 1 := by
  dsimp [modelRoundScale]
  have harg : 1 ≤ (t - (r ^ 2 + 2 * ε - θ)) / θ := by
    have hden : 0 < θ := hθ
    exact (le_div_iff₀ hden).2 (by nlinarith only [hθ, hδ, ht])
  rw [Real.smoothTransition.one_of_one_le harg]
  have hcap : smoothCap ε r δ t = t - 2 * ε := smoothCap_upper hδ ht
  dsimp [modelRoundRatio]
  rw [hcap]
  have hdiv : (t - 2 * ε) / (t - 2 * ε) = 1 := by
    have hne : t - 2 * ε ≠ 0 := by nlinarith only [ht, hδ]
    exact div_self hne
  rw [hdiv]
  rw [Real.sqrt_one]
  ring

theorem modelRoundScale_nonneg {ε r δ θ t : ℝ} (hδ : 0 < δ) (hθ : 0 < θ) (hδr : δ < r ^ 2)
    (ht : 2 * ε < t) :
    0 ≤ modelRoundScale ε r δ θ t := by
  by_cases ht0 : t ≤ r ^ 2 + 2 * ε
  · have hgap : modelRoundGap ε r δ t ≤ 0 := modelRoundGap_nonpos_of_le ht0
    have hτ0 : 0 ≤ Real.smoothTransition ((t - (r ^ 2 + 2 * ε - θ)) / θ) :=
      Real.smoothTransition.nonneg _
    dsimp [modelRoundScale]
    have hden : 0 < t - 2 * ε := by linarith [ht]
    have hnum : 0 ≤ smoothCap ε r δ t := smoothCap_nonneg hδ hδr
    have hratio : 0 ≤ smoothCap ε r δ t / (t - 2 * ε) := div_nonneg hnum (le_of_lt hden)
    have hsqrt : 0 ≤ Real.sqrt (smoothCap ε r δ t / (t - 2 * ε)) := Real.sqrt_nonneg _
    have hgap' : t - 2 * ε ≤ smoothCap ε r δ t := by
      dsimp [modelRoundGap] at hgap
      nlinarith
    have hsqrt1 : 1 ≤ Real.sqrt (smoothCap ε r δ t / (t - 2 * ε)) := by
      have hsq : 1 ≤ (Real.sqrt (smoothCap ε r δ t / (t - 2 * ε))) ^ 2 := by
        rw [Real.sq_sqrt hratio]
        rw [one_le_div₀ hden]
        exact hgap'
      have hnon : 0 ≤ Real.sqrt (smoothCap ε r δ t / (t - 2 * ε)) := Real.sqrt_nonneg _
      nlinarith only [hsq, hnon]
    have hτ : 0 ≤ Real.smoothTransition ((t - (r ^ 2 + 2 * ε - θ)) / θ) :=
      Real.smoothTransition.nonneg _
    have hmul : Real.smoothTransition ((t - (r ^ 2 + 2 * ε - θ)) / θ) *
        (1 - Real.sqrt (smoothCap ε r δ t / (t - 2 * ε))) ≤ 0 := by
      nlinarith only [hτ, hsqrt1]
    dsimp [modelRoundRatio]
    nlinarith only [hmul]
  · have ht0 : r ^ 2 + 2 * ε ≤ t := le_of_not_ge ht0
    have hτ1 : 1 ≤ (t - (r ^ 2 + 2 * ε - θ)) / θ := by
      have hden : 0 < θ := hθ
      exact (le_div_iff₀ hden).2 (by nlinarith only [ht0])
    dsimp [modelRoundScale]
    rw [Real.smoothTransition.one_of_one_le hτ1]
    have hden : 0 < t - 2 * ε := by linarith [ht]
    have hnum : 0 ≤ smoothCap ε r δ t := smoothCap_nonneg hδ hδr
    have hratio : 0 ≤ smoothCap ε r δ t / (t - 2 * ε) := div_nonneg hnum (le_of_lt hden)
    have hsqrt : 0 ≤ Real.sqrt (smoothCap ε r δ t / (t - 2 * ε)) := Real.sqrt_nonneg _
    dsimp [modelRoundRatio]
    nlinarith only [hsqrt]

theorem modelRoundScale_pos {ε r δ θ t : ℝ} (hδ : 0 < δ) (hθ : 0 < θ)
    (hδr : δ < r ^ 2) (hθr : θ < r ^ 2) :
    0 < modelRoundScale ε r δ θ t := by
  by_cases ht2 : 2 * ε < t
  · have hratio_pos : 0 < modelRoundRatio ε r δ t := by
      dsimp [modelRoundRatio]
      exact div_pos (smoothCap_pos hδ hδr) (by linarith [ht2])
    have hsqrt : 0 < Real.sqrt (modelRoundRatio ε r δ t) := Real.sqrt_pos.2 hratio_pos
    let τ : ℝ := Real.smoothTransition ((t - (r ^ 2 + 2 * ε - θ)) / θ)
    have hτ0 : 0 ≤ τ := Real.smoothTransition.nonneg _
    have hτ1 : τ ≤ 1 := Real.smoothTransition.le_one _
    have hscale : modelRoundScale ε r δ θ t =
        (1 - τ) + τ * Real.sqrt (modelRoundRatio ε r δ t) := by
      dsimp [modelRoundScale, τ]
      ring
    rw [hscale]
    have h1 : 0 ≤ 1 - τ := by linarith [hτ1]
    by_cases hτzero : τ = 0
    · rw [hτzero]
      nlinarith only [h1]
    · have hτpos : 0 < τ := lt_of_le_of_ne hτ0 (Ne.symm hτzero)
      have hprod : 0 < τ * Real.sqrt (modelRoundRatio ε r δ t) := mul_pos hτpos hsqrt
      nlinarith only [h1, hprod]
  · have ht_le : t ≤ 2 * ε := le_of_not_gt ht2
    have hle : t ≤ r ^ 2 + 2 * ε - θ := by nlinarith only [ht_le, hθr]
    rw [modelRoundScale_eq_one_of_le hθ hle]
    norm_num

theorem modelRoundScale_le_sqrt_ratio {ε r δ θ t : ℝ} (hδ : 0 < δ) (hθ : 0 < θ)
    (hδr : δ < r ^ 2) (ht : 2 * ε < t) :
    modelRoundScale ε r δ θ t ≤ Real.sqrt (modelRoundRatio ε r δ t) := by
  by_cases ht0 : t ≤ r ^ 2 + 2 * ε
  · have hgap : modelRoundGap ε r δ t ≤ 0 := modelRoundGap_nonpos_of_le ht0
    have hτ1 : Real.smoothTransition ((t - (r ^ 2 + 2 * ε - θ)) / θ) ≤ 1 :=
      Real.smoothTransition.le_one _
    have hden : 0 < t - 2 * ε := by linarith [ht]
    have hnum : 0 ≤ smoothCap ε r δ t := smoothCap_nonneg hδ hδr
    have hratio0 : 0 ≤ smoothCap ε r δ t / (t - 2 * ε) := div_nonneg hnum (le_of_lt hden)
    have hgap' : t - 2 * ε ≤ smoothCap ε r δ t := by
      dsimp [modelRoundGap] at hgap
      nlinarith
    have hratio1 : 1 ≤ smoothCap ε r δ t / (t - 2 * ε) := by
      rw [one_le_div₀ hden]
      exact hgap'
    have hsqrt1 : 1 ≤ Real.sqrt (smoothCap ε r δ t / (t - 2 * ε)) := by
      have hsq : 1 ≤ (Real.sqrt (smoothCap ε r δ t / (t - 2 * ε))) ^ 2 := by
        rw [Real.sq_sqrt hratio0]
        exact hratio1
      have hnon : 0 ≤ Real.sqrt (smoothCap ε r δ t / (t - 2 * ε)) := Real.sqrt_nonneg _
      nlinarith only [hsq, hnon]
    have hmul : (1 - Real.smoothTransition ((t - (r ^ 2 + 2 * ε - θ)) / θ)) *
        (1 - Real.sqrt (smoothCap ε r δ t / (t - 2 * ε))) ≤ 0 := by
      nlinarith only [hτ1, hsqrt1]
    dsimp [modelRoundScale, modelRoundRatio]
    nlinarith only [hmul]
  · have ht0 : r ^ 2 + 2 * ε ≤ t := le_of_not_ge ht0
    have hτ1 : 1 ≤ (t - (r ^ 2 + 2 * ε - θ)) / θ := by
      have hden : 0 < θ := hθ
      exact (le_div_iff₀ hden).2 (by nlinarith only [ht0])
    dsimp [modelRoundScale]
    rw [Real.smoothTransition.one_of_one_le hτ1]
    simp

theorem modelRoundScale_sq_le_ratio {ε r δ θ t : ℝ} (hδ : 0 < δ) (hθ : 0 < θ)
    (hδr : δ < r ^ 2) (ht : 2 * ε < t) :
    modelRoundScale ε r δ θ t ^ 2 ≤ modelRoundRatio ε r δ t := by
  have hle := modelRoundScale_le_sqrt_ratio hδ hθ hδr ht
  have hnon : 0 ≤ modelRoundScale ε r δ θ t := modelRoundScale_nonneg hδ hθ hδr ht
  have hsqrt : 0 ≤ Real.sqrt (modelRoundRatio ε r δ t) := Real.sqrt_nonneg _
  have hmul := mul_le_mul hle hle hnon hsqrt
  have hmul' : modelRoundScale ε r δ θ t ^ 2 ≤
      (Real.sqrt (modelRoundRatio ε r δ t)) ^ 2 := by
    simpa [pow_two] using hmul
  have hden : 0 < t - 2 * ε := by linarith [ht]
  have hnum : 0 ≤ smoothCap ε r δ t := smoothCap_nonneg hδ hδr
  have hratio0 : 0 ≤ smoothCap ε r δ t / (t - 2 * ε) := div_nonneg hnum (le_of_lt hden)
  dsimp [modelRoundRatio] at hmul'
  rw [Real.sq_sqrt hratio0] at hmul'
  exact hmul'

noncomputable def modelLowerRoundMap {n k : ℕ} (hk : k ≤ n) (ε r δ θ : ℝ)
    (y : MorseModel n) : MorseModel n :=
  recombine hk (negPart hk y) (modelRoundScale ε r δ θ (‖negPart hk y‖ ^ 2) • posPart hk y)

theorem modelLowerRoundMap_negPart {n k : ℕ} (hk : k ≤ n) (ε r δ θ : ℝ) (y : MorseModel n) :
    negPart hk (modelLowerRoundMap hk ε r δ θ y) = negPart hk y := by
  dsimp [modelLowerRoundMap]
  rw [negPart_recombine]

theorem modelLowerRoundMap_posPart {n k : ℕ} (hk : k ≤ n) (ε r δ θ : ℝ) (y : MorseModel n) :
    posPart hk (modelLowerRoundMap hk ε r δ θ y) =
      modelRoundScale ε r δ θ (‖negPart hk y‖ ^ 2) • posPart hk y := by
  dsimp [modelLowerRoundMap]
  rw [posPart_recombine]

theorem modelLowerRoundMap_eq_self_of_le {n k : ℕ} (hk : k ≤ n) (ε r δ θ : ℝ) (hθ : 0 < θ)
    (y : MorseModel n) (ht : ‖negPart hk y‖ ^ 2 ≤ r ^ 2 + 2 * ε - θ) :
    modelLowerRoundMap hk ε r δ θ y = y := by
  rw [← recombine_decompose hk y]
  dsimp [modelLowerRoundMap]
  rw [negPart_recombine, posPart_recombine]
  rw [modelRoundScale_eq_one_of_le hθ ht]
  simp

theorem modelLowerRoundMap_eq_self_of_ge {n k : ℕ} (hk : k ≤ n) (ε r δ θ : ℝ) (hθ : 0 < θ)
    (hδ : 0 < δ) (y : MorseModel n) (ht : r ^ 2 + 2 * ε + δ ≤ ‖negPart hk y‖ ^ 2) :
    modelLowerRoundMap hk ε r δ θ y = y := by
  rw [← recombine_decompose hk y]
  dsimp [modelLowerRoundMap]
  rw [negPart_recombine, posPart_recombine]
  rw [modelRoundScale_eq_one_of_ge hθ hδ ht]
  simp

theorem modelLowerRoundMap_mem_attached {n k : ℕ} (hk : k ≤ n) (c ε r δ θ : ℝ)
    (hδ : 0 < δ) (hθ : 0 < θ) (hδr : δ < r ^ 2)
    (y : MorseModel n) (hy : y ∈ sublevel (morseNormalForm hk c) (c - ε)) :
    modelLowerRoundMap hk ε r δ θ y ∈ modelAttachedRegion hk ε r δ := by
  dsimp [modelAttachedRegion]
  rw [modelLowerRoundMap_posPart]
  rw [modelLowerRoundMap_negPart]
  rw [norm_smul]
  rw [Real.norm_eq_abs]
  rw [mul_pow]
  rw [sq_abs]
  have hle : ‖posPart hk y‖ ^ 2 ≤ ‖negPart hk y‖ ^ 2 - 2 * ε := by
    have hsplit := morseNormalForm_split hk c y
    change morseNormalForm hk c y ≤ c - ε at hy
    nlinarith only [hsplit, hy]
  by_cases ht : 2 * ε < ‖negPart hk y‖ ^ 2
  · have hsc := modelRoundScale_sq_le_ratio hδ hθ hδr ht
    have hden : ‖negPart hk y‖ ^ 2 - 2 * ε ≠ 0 := by linarith [ht]
    have hratio : modelRoundRatio ε r δ (‖negPart hk y‖ ^ 2) *
        (‖negPart hk y‖ ^ 2 - 2 * ε) = smoothCap ε r δ (‖negPart hk y‖ ^ 2) := by
      dsimp [modelRoundRatio]
      field_simp [hden]
    have hmain : modelRoundScale ε r δ θ (‖negPart hk y‖ ^ 2) ^ 2 *
        ‖posPart hk y‖ ^ 2 ≤ smoothCap ε r δ (‖negPart hk y‖ ^ 2) := by
      have hle' : modelRoundScale ε r δ θ (‖negPart hk y‖ ^ 2) ^ 2 *
          ‖posPart hk y‖ ^ 2 ≤
          modelRoundRatio ε r δ (‖negPart hk y‖ ^ 2) * (‖negPart hk y‖ ^ 2 - 2 * ε) := by
        nlinarith only [hsc, hle]
      nlinarith only [hle', hratio]
    exact hmain
  · have ht' : ‖negPart hk y‖ ^ 2 ≤ 2 * ε := le_of_not_gt ht
    have hpos : ‖posPart hk y‖ = 0 := by
      have hsq : ‖posPart hk y‖ ^ 2 = 0 := by nlinarith only [hle, ht']
      exact sq_eq_zero_iff.mp hsq
    rw [hpos]
    norm_num
    exact smoothCap_nonneg hδ hδr

noncomputable def modelLowerRoundBound (ε r δ θ : ℝ) (t : ℝ) : ℝ :=
  modelRoundScale ε r δ θ t ^ 2 * (t - 2 * ε)

theorem modelLowerRoundBound_eq_self_of_le {ε r δ θ t : ℝ} (hθ : 0 < θ)
    (ht : t ≤ r ^ 2 + 2 * ε - θ) :
    modelLowerRoundBound ε r δ θ t = t - 2 * ε := by
  dsimp [modelLowerRoundBound]
  rw [modelRoundScale_eq_one_of_le hθ ht]
  ring

theorem modelLowerRoundBound_eq_self_of_ge {ε r δ θ t : ℝ} (hθ : 0 < θ) (hδ : 0 < δ)
    (ht : r ^ 2 + 2 * ε + δ ≤ t) :
    modelLowerRoundBound ε r δ θ t = t - 2 * ε := by
  dsimp [modelLowerRoundBound]
  rw [modelRoundScale_eq_one_of_ge hθ hδ ht]
  ring

theorem contDiff_modelLowerRoundBound {ε r δ θ : ℝ} (hθ : 0 < θ) (hδ : 0 < δ)
    (hδr : δ < r ^ 2) (hθr : θ < r ^ 2) :
    ContDiff ℝ (⊤ : ℕ∞) (modelLowerRoundBound ε r δ θ) := by
  have hsc : ContDiff ℝ (⊤ : ℕ∞) (modelRoundScale ε r δ θ) :=
    contDiff_modelRoundScale hθ hδ hδr hθr
  have hsq : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => modelRoundScale ε r δ θ t ^ 2) :=
    hsc.pow 2
  have hlin : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => t - 2 * ε) := by fun_prop
  change ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ =>
    modelRoundScale ε r δ θ t ^ 2 * (t - 2 * ε))
  exact hsq.mul hlin

theorem contDiff_modelLowerRoundMap {n k : ℕ} (hk : k ≤ n) (ε r δ θ : ℝ)
    (hθ : 0 < θ) (hδ : 0 < δ) (hδr : δ < r ^ 2) (hθr : θ < r ^ 2) :
    ContDiff ℝ (⊤ : ℕ∞) (modelLowerRoundMap hk ε r δ θ) := by
  have hsc : ContDiff ℝ (⊤ : ℕ∞)
      (fun y : MorseModel n => modelRoundScale ε r δ θ (‖negPart hk y‖ ^ 2)) :=
    (contDiff_modelRoundScale hθ hδ hδr hθr).comp (contDiff_negPart_normSq hk)
  rw [contDiff_pi]
  intro i
  by_cases hi : i.val < k
  · have hcoord : (fun y : MorseModel n => modelLowerRoundMap hk ε r δ θ y i) =
        fun y : MorseModel n => (negPart hk y) ⟨i.val, hi⟩ := by
      funext y
      have hneq : i = negIdx hk ⟨i.val, hi⟩ := by
        apply Fin.ext
        rfl
      conv_lhs => rw [hneq]
      rw [← recombine_decompose hk (modelLowerRoundMap hk ε r δ θ y)]
      rw [recombine_negPart hk (negPart hk (modelLowerRoundMap hk ε r δ θ y))
        (posPart hk (modelLowerRoundMap hk ε r δ θ y)) ⟨i.val, hi⟩]
      rw [modelLowerRoundMap_negPart]
    rw [hcoord]
    fun_prop
  · have hi' : i.val - k < n - k := by
      omega
    have hcoord : (fun y : MorseModel n => modelLowerRoundMap hk ε r δ θ y i) =
        fun y : MorseModel n =>
          modelRoundScale ε r δ θ (‖negPart hk y‖ ^ 2) * (posPart hk y) ⟨i.val - k, hi'⟩ := by
      funext y
      have hneq : i = posIdx hk ⟨i.val - k, hi'⟩ := by
        apply Fin.ext
        dsimp [posIdx]
        omega
      conv_lhs => rw [hneq]
      rw [← recombine_decompose hk (modelLowerRoundMap hk ε r δ θ y)]
      rw [recombine_posPart hk (negPart hk (modelLowerRoundMap hk ε r δ θ y))
        (posPart hk (modelLowerRoundMap hk ε r δ θ y)) ⟨i.val - k, hi'⟩]
      rw [modelLowerRoundMap_posPart]
      simp
    rw [hcoord]
    fun_prop

theorem contMDiff_modelLowerRoundMap {n k : ℕ} (hk : k ≤ n) (ε r δ θ : ℝ)
    (hθ : 0 < θ) (hδ : 0 < δ) (hδr : δ < r ^ 2) (hθr : θ < r ^ 2) :
    ContMDiff (modelWithCornersSelf ℝ (MorseModel n)) (modelWithCornersSelf ℝ (MorseModel n)) (⊤ : ℕ∞)
      (modelLowerRoundMap hk ε r δ θ) :=
  contMDiff_iff_contDiff.mpr (contDiff_modelLowerRoundMap hk ε r δ θ hθ hδ hδr hθr)

noncomputable def modelLowerRoundScaleGlobal {n k : ℕ} (hk : k ≤ n) (c ε r δ θ η : ℝ)
    (y : MorseModel n) : ℝ :=
  modelRoundScale ε r δ θ (‖negPart hk y‖ ^ 2) +
    Real.smoothTransition ((morseNormalForm hk c y - (c - ε)) / η) *
      (1 - modelRoundScale ε r δ θ (‖negPart hk y‖ ^ 2))

noncomputable def modelLowerRoundMapGlobal {n k : ℕ} (hk : k ≤ n) (c ε r δ θ η : ℝ)
    (y : MorseModel n) : MorseModel n :=
  recombine hk (negPart hk y) (modelLowerRoundScaleGlobal hk c ε r δ θ η y • posPart hk y)

theorem modelLowerRoundMapGlobal_negPart {n k : ℕ} (hk : k ≤ n) (c ε r δ θ η : ℝ)
    (y : MorseModel n) :
    negPart hk (modelLowerRoundMapGlobal hk c ε r δ θ η y) = negPart hk y := by
  dsimp [modelLowerRoundMapGlobal]
  rw [negPart_recombine]

theorem modelLowerRoundMapGlobal_posPart {n k : ℕ} (hk : k ≤ n) (c ε r δ θ η : ℝ)
    (y : MorseModel n) :
    posPart hk (modelLowerRoundMapGlobal hk c ε r δ θ η y) =
      modelLowerRoundScaleGlobal hk c ε r δ θ η y • posPart hk y := by
  dsimp [modelLowerRoundMapGlobal]
  rw [posPart_recombine]

theorem contDiff_modelLowerRoundMapGlobal {n k : ℕ} (hk : k ≤ n) (c ε r δ θ η : ℝ)
    (hθ : 0 < θ) (hδ : 0 < δ) (hδr : δ < r ^ 2) (hθr : θ < r ^ 2) :
    ContDiff ℝ (⊤ : ℕ∞) (modelLowerRoundMapGlobal hk c ε r δ θ η) := by
  have hsc : ContDiff ℝ (⊤ : ℕ∞)
      (fun y : MorseModel n => modelRoundScale ε r δ θ (‖negPart hk y‖ ^ 2)) :=
    (contDiff_modelRoundScale hθ hδ hδr hθr).comp (contDiff_negPart_normSq hk)
  have hnf : ContDiff ℝ (⊤ : ℕ∞) (fun y : MorseModel n => morseNormalForm hk c y) := by
    rw [show (fun y : MorseModel n => morseNormalForm hk c y) =
        fun y : MorseModel n => c + (1 / 2) * (‖posPart hk y‖ ^ 2 - ‖negPart hk y‖ ^ 2) by
      funext y
      exact morseNormalForm_split hk c y]
    exact (contDiff_const : ContDiff ℝ (⊤ : ℕ∞) (fun _ : MorseModel n => c)).add
      (((contDiff_const : ContDiff ℝ (⊤ : ℕ∞) (fun _ : MorseModel n => (1 / 2 : ℝ))).mul
        ((contDiff_posPart_normSq hk).sub (contDiff_negPart_normSq hk))))
  have harg : ContDiff ℝ (⊤ : ℕ∞) (fun y : MorseModel n =>
      (morseNormalForm hk c y - (c - ε)) / η) := by
    exact (hnf.sub contDiff_const).div_const η
  have hg : ContDiff ℝ (⊤ : ℕ∞) (modelLowerRoundScaleGlobal hk c ε r δ θ η) := by
    change ContDiff ℝ (⊤ : ℕ∞) (fun y : MorseModel n =>
      modelRoundScale ε r δ θ (‖negPart hk y‖ ^ 2) +
        Real.smoothTransition ((morseNormalForm hk c y - (c - ε)) / η) *
          (1 - modelRoundScale ε r δ θ (‖negPart hk y‖ ^ 2)))
    have ht : ContDiff ℝ (⊤ : ℕ∞) (fun y : MorseModel n =>
        Real.smoothTransition ((morseNormalForm hk c y - (c - ε)) / η)) :=
      (Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).comp harg
    exact hsc.add (ht.mul ((contDiff_const : ContDiff ℝ (⊤ : ℕ∞)
      (fun _ : MorseModel n => (1 : ℝ))).sub hsc))
  rw [contDiff_pi]
  intro i
  by_cases hi : i.val < k
  · have hcoord : (fun y : MorseModel n => modelLowerRoundMapGlobal hk c ε r δ θ η y i) =
        fun y : MorseModel n => (negPart hk y) ⟨i.val, hi⟩ := by
      funext y
      have hneq : i = negIdx hk ⟨i.val, hi⟩ := by
        apply Fin.ext
        rfl
      conv_lhs => rw [hneq]
      rw [← recombine_decompose hk (modelLowerRoundMapGlobal hk c ε r δ θ η y)]
      rw [recombine_negPart hk (negPart hk (modelLowerRoundMapGlobal hk c ε r δ θ η y))
        (posPart hk (modelLowerRoundMapGlobal hk c ε r δ θ η y)) ⟨i.val, hi⟩]
      rw [modelLowerRoundMapGlobal_negPart]
    rw [hcoord]
    fun_prop
  · have hi' : i.val - k < n - k := by
      omega
    have hcoord : (fun y : MorseModel n => modelLowerRoundMapGlobal hk c ε r δ θ η y i) =
        fun y : MorseModel n =>
          modelLowerRoundScaleGlobal hk c ε r δ θ η y * (posPart hk y) ⟨i.val - k, hi'⟩ := by
      funext y
      have hneq : i = posIdx hk ⟨i.val - k, hi'⟩ := by
        apply Fin.ext
        dsimp [posIdx]
        omega
      conv_lhs => rw [hneq]
      rw [← recombine_decompose hk (modelLowerRoundMapGlobal hk c ε r δ θ η y)]
      rw [recombine_posPart hk (negPart hk (modelLowerRoundMapGlobal hk c ε r δ θ η y))
        (posPart hk (modelLowerRoundMapGlobal hk c ε r δ θ η y)) ⟨i.val - k, hi'⟩]
      rw [modelLowerRoundMapGlobal_posPart]
      simp
    rw [hcoord]
    fun_prop

theorem modelLowerRoundMapGlobal_eq_modelLowerRoundMap_of_sublevel {n k : ℕ} (hk : k ≤ n)
    (c ε r δ θ η : ℝ) (hη : 0 < η) {y : MorseModel n}
    (hy : morseNormalForm hk c y ≤ c - ε) :
    modelLowerRoundMapGlobal hk c ε r δ θ η y = modelLowerRoundMap hk ε r δ θ y := by
  dsimp [modelLowerRoundMapGlobal, modelLowerRoundMap, modelLowerRoundScaleGlobal]
  have harg : (morseNormalForm hk c y - (c - ε)) / η ≤ 0 := by
    exact div_nonpos_of_nonpos_of_nonneg (by nlinarith only [hy]) (le_of_lt hη)
  rw [Real.smoothTransition.zero_of_nonpos harg]
  simp only [zero_mul, add_zero]

theorem modelLowerRoundMapGlobal_eq_self_of_above {n k : ℕ} (hk : k ≤ n)
    (c ε r δ θ η : ℝ) (hη : 0 < η) {y : MorseModel n}
    (hy : c - ε + η ≤ morseNormalForm hk c y) :
    modelLowerRoundMapGlobal hk c ε r δ θ η y = y := by
  dsimp [modelLowerRoundMapGlobal, modelLowerRoundScaleGlobal]
  have harg : 1 ≤ (morseNormalForm hk c y - (c - ε)) / η := by
    exact (one_le_div hη).mpr (by nlinarith only [hy])
  rw [Real.smoothTransition.one_of_one_le harg]
  simp only [one_mul, add_sub_cancel, one_smul]
  exact recombine_decompose hk y

/-! ## Interpolation along the cocore -/

noncomputable def modelRoundCapInterp (ε r : ℝ) (a b : ℝ) : ℝ :=
  (1 - a) / ((1 - a) + (1 - b) * (r ^ 2 / (r ^ 2 * b + 2 * ε)))

theorem contDiffOn_modelRoundCapInterp {ε r : ℝ} :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => modelRoundCapInterp ε r p.1 p.2)
      {p : ℝ × ℝ | p.1 < 1 ∧ 0 < r ^ 2 * p.2 + 2 * ε ∧
        (1 - p.1) + (1 - p.2) * (r ^ 2 / (r ^ 2 * p.2 + 2 * ε)) ≠ 0} := by
  let U : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 < 1 ∧ 0 < r ^ 2 * p.2 + 2 * ε ∧
    (1 - p.1) + (1 - p.2) * (r ^ 2 / (r ^ 2 * p.2 + 2 * ε)) ≠ 0}
  have hnum : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => 1 - p.1) U := by
    fun_prop
  have hd₁ : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => 1 - p.2) U := by
    fun_prop
  have hd₂ : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => r ^ 2 * p.2 + 2 * ε) U := by
    fun_prop
  have hd₂ne : ∀ p ∈ U, r ^ 2 * p.2 + 2 * ε ≠ 0 := by
    intro p hp
    rcases hp with ⟨hp₁, hp₂, hp₃⟩
    exact ne_of_gt hp₂
  have hfrac : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × ℝ => r ^ 2 / (r ^ 2 * p.2 + 2 * ε)) U := by
    have hr2 : ContDiffOn ℝ (⊤ : ℕ∞) (fun _p : ℝ × ℝ => r ^ 2) U := by
      fun_prop
    exact hr2.div hd₂ hd₂ne
  have hden : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × ℝ => (1 - p.1) + (1 - p.2) * (r ^ 2 / (r ^ 2 * p.2 + 2 * ε))) U :=
    hnum.add (hd₁.mul hfrac)
  have hdenne : ∀ p ∈ U, (1 - p.1) + (1 - p.2) * (r ^ 2 / (r ^ 2 * p.2 + 2 * ε)) ≠ 0 := by
    intro p hp
    rcases hp with ⟨hp₁, hp₂, hp₃⟩
    exact hp₃
  have hmain : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × ℝ => (1 - p.1) /
        ((1 - p.1) + (1 - p.2) * (r ^ 2 / (r ^ 2 * p.2 + 2 * ε)))) U :=
    hnum.div hden hdenne
  have heq : (fun p : ℝ × ℝ => modelRoundCapInterp ε r p.1 p.2) =
      fun p : ℝ × ℝ => (1 - p.1) /
        ((1 - p.1) + (1 - p.2) * (r ^ 2 / (r ^ 2 * p.2 + 2 * ε))) := by
    rfl
  rw [heq]
  exact hmain

theorem contDiffOn_modelRoundCapInterp_handle {ε r : ℝ} (hε : 0 < ε) (hr : 0 < r) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => modelRoundCapInterp ε r p.1 p.2)
      {p : ℝ × ℝ | p.1 < 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1} := by
  refine (contDiffOn_modelRoundCapInterp).mono ?_
  intro p hp
  rcases hp with ⟨hp₁, hp₂₀, hp₂₁⟩
  constructor
  · exact hp₁
  constructor
  · have hmain : 0 ≤ r ^ 2 * p.2 := mul_nonneg (sq_nonneg r) hp₂₀
    nlinarith only [hε, hmain]
  · have hc : 0 < r ^ 2 / (r ^ 2 * p.2 + 2 * ε) := by
      have hden : 0 < r ^ 2 * p.2 + 2 * ε := by
        have hmain : 0 ≤ r ^ 2 * p.2 := mul_nonneg (sq_nonneg r) hp₂₀
        nlinarith only [hε, hmain]
      exact div_pos (sq_pos_of_pos hr) hden
    have h₁ : 0 < 1 - p.1 := by linarith [hp₁]
    have h₂ : 0 ≤ (1 - p.2) * (r ^ 2 / (r ^ 2 * p.2 + 2 * ε)) := by
      exact mul_nonneg (by linarith [hp₂₁]) (le_of_lt hc)
    have hsum : 0 < (1 - p.1) + (1 - p.2) * (r ^ 2 / (r ^ 2 * p.2 + 2 * ε)) := by
      nlinarith only [h₁, h₂]
    exact ne_of_gt hsum

theorem modelRoundCapInterp_eq_zero_of_eq_one {ε r a b : ℝ} (ha : a = 1) :
    modelRoundCapInterp ε r a b = 0 := by
  dsimp [modelRoundCapInterp]
  rw [ha]
  simp only [sub_self, zero_add, zero_div]

theorem modelRoundCapInterp_eq_one_of_eq_one {ε r a b : ℝ} (hb : b = 1) (ha : a ≠ 1) :
    modelRoundCapInterp ε r a b = 1 := by
  dsimp [modelRoundCapInterp]
  rw [hb]
  simp only [sub_self, zero_mul, add_zero]
  exact div_self (sub_ne_zero.mpr ha.symm)

theorem modelRoundCapInterp_eq_cocore {ε r a b : ℝ} (ha : a = 0) (hε : 0 < ε)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    modelRoundCapInterp ε r a b = (r ^ 2 * b + 2 * ε) / (r ^ 2 + 2 * ε) := by
  dsimp [modelRoundCapInterp]
  rw [ha]
  simp only [sub_zero]
  have hdenpos : 0 < (1 : ℝ) + (1 - b) * (r ^ 2 / (r ^ 2 * b + 2 * ε)) := by
    have h1 : 0 < r ^ 2 * b + 2 * ε := by nlinarith only [hε, hb0, sq_nonneg r]
    have h2 : 0 ≤ (1 - b) * (r ^ 2 / (r ^ 2 * b + 2 * ε)) := by
      exact mul_nonneg (by nlinarith only [hb1]) (div_nonneg (sq_nonneg r) (le_of_lt h1))
    nlinarith
  have hden : (1 : ℝ) + (1 - b) * (r ^ 2 / (r ^ 2 * b + 2 * ε)) ≠ 0 := ne_of_gt hdenpos
  have hε2 : r ^ 2 + 2 * ε ≠ 0 := by nlinarith only [hε]
  have hbden : r ^ 2 * b + 2 * ε ≠ 0 := by nlinarith only [hε, hb0, sq_nonneg r]
  rw [div_eq_iff hden]
  have hD : (1 : ℝ) + (1 - b) * (r ^ 2 / (r ^ 2 * b + 2 * ε)) =
      (r ^ 2 + 2 * ε) / (r ^ 2 * b + 2 * ε) := by
    field_simp [hbden, hε2]
    ring
  rw [hD]
  field_simp [hbden, hε2]

noncomputable def modelRoundCapQ (ε r δ θ : ℝ) (a b : ℝ) : ℝ :=
  (1 - modelRoundCapInterp ε r a b) *
      modelLowerRoundBound ε r δ θ ((2 * ε + r ^ 2 * b) * a) +
    modelRoundCapInterp ε r a b * smoothCap ε r δ ((2 * ε + r ^ 2 * b) * a)

theorem contDiffOn_modelRoundCapQ {ε r δ θ : ℝ} (hθ : 0 < θ) (hδ : 0 < δ) (hδr : δ < r ^ 2)
    (hθr : θ < r ^ 2) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => modelRoundCapQ ε r δ θ p.1 p.2)
      {p : ℝ × ℝ | p.1 < 1 ∧ 0 < r ^ 2 * p.2 + 2 * ε ∧
        (1 - p.1) + (1 - p.2) * (r ^ 2 / (r ^ 2 * p.2 + 2 * ε)) ≠ 0} := by
  let U : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 < 1 ∧ 0 < r ^ 2 * p.2 + 2 * ε ∧
    (1 - p.1) + (1 - p.2) * (r ^ 2 / (r ^ 2 * p.2 + 2 * ε)) ≠ 0}
  have hφ : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => modelRoundCapInterp ε r p.1 p.2) U :=
    contDiffOn_modelRoundCapInterp.mono (by intro p hp; exact hp)
  have htU : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × ℝ => (2 * ε + r ^ 2 * p.2) * p.1) U := by
    fun_prop
  have hB : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × ℝ => modelLowerRoundBound ε r δ θ ((2 * ε + r ^ 2 * p.2) * p.1)) U :=
    (contDiff_modelLowerRoundBound hθ hδ hδr hθr).contDiffOn.comp
      (s := U) (t := Set.univ)
      htU (by intro p hp; trivial)
  have hS : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × ℝ => smoothCap ε r δ ((2 * ε + r ^ 2 * p.2) * p.1)) U :=
    (smoothCap_contDiff ε r δ).contDiffOn.comp
      (s := U) (t := Set.univ)
      htU (by intro p hp; trivial)
  have hmain : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × ℝ => (1 - modelRoundCapInterp ε r p.1 p.2) *
          modelLowerRoundBound ε r δ θ ((2 * ε + r ^ 2 * p.2) * p.1) +
        modelRoundCapInterp ε r p.1 p.2 * smoothCap ε r δ ((2 * ε + r ^ 2 * p.2) * p.1)) U := by
    have h₁ : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun p : ℝ × ℝ => (1 - modelRoundCapInterp ε r p.1 p.2) *
          modelLowerRoundBound ε r δ θ ((2 * ε + r ^ 2 * p.2) * p.1)) U := by
      exact (contDiffOn_const.sub hφ).mul hB
    have h₂ : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun p : ℝ × ℝ => modelRoundCapInterp ε r p.1 p.2 *
          smoothCap ε r δ ((2 * ε + r ^ 2 * p.2) * p.1)) U := by
      exact hφ.mul hS
    exact h₁.add h₂
  have heq : (fun p : ℝ × ℝ => modelRoundCapQ ε r δ θ p.1 p.2) =
      fun p : ℝ × ℝ => (1 - modelRoundCapInterp ε r p.1 p.2) *
          modelLowerRoundBound ε r δ θ ((2 * ε + r ^ 2 * p.2) * p.1) +
        modelRoundCapInterp ε r p.1 p.2 * smoothCap ε r δ ((2 * ε + r ^ 2 * p.2) * p.1) := by
    rfl
  rw [heq]
  exact hmain

theorem contDiffOn_modelRoundCapQ_handle {ε r δ θ : ℝ} (hε : 0 < ε) (hr : 0 < r) (hθ : 0 < θ)
    (hδ : 0 < δ) (hδr : δ < r ^ 2) (hθr : θ < r ^ 2) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => modelRoundCapQ ε r δ θ p.1 p.2)
      {p : ℝ × ℝ | p.1 < 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1} := by
  refine (contDiffOn_modelRoundCapQ hθ hδ hδr hθr).mono ?_
  intro p hp
  rcases hp with ⟨hp₁, hp₂₀, hp₂₁⟩
  constructor
  · exact hp₁
  constructor
  · have hmain : 0 ≤ r ^ 2 * p.2 := mul_nonneg (sq_nonneg r) hp₂₀
    nlinarith only [hε, hmain]
  · have hc : 0 < r ^ 2 / (r ^ 2 * p.2 + 2 * ε) := by
      have hden : 0 < r ^ 2 * p.2 + 2 * ε := by
        have hmain : 0 ≤ r ^ 2 * p.2 := mul_nonneg (sq_nonneg r) hp₂₀
        nlinarith only [hε, hmain]
      exact div_pos (sq_pos_of_pos hr) hden
    have h₁ : 0 < 1 - p.1 := by linarith [hp₁]
    have h₂ : 0 ≤ (1 - p.2) * (r ^ 2 / (r ^ 2 * p.2 + 2 * ε)) := by
      exact mul_nonneg (by linarith [hp₂₁]) (le_of_lt hc)
    have hsum : 0 < (1 - p.1) + (1 - p.2) * (r ^ 2 / (r ^ 2 * p.2 + 2 * ε)) := by
      nlinarith only [h₁, h₂]
    exact ne_of_gt hsum

theorem modelRoundCapQ_eq_lowerBound_of_eq_one {ε r δ θ a b : ℝ} (ha : a = 1) :
    modelRoundCapQ ε r δ θ a b = modelLowerRoundBound ε r δ θ (2 * ε + r ^ 2 * b) := by
  dsimp [modelRoundCapQ]
  rw [modelRoundCapInterp_eq_zero_of_eq_one ha, ha]
  simp

theorem modelRoundCapQ_eq_smoothCap_of_eq_one {ε r δ θ a b : ℝ} (hb : b = 1) (ha : a ≠ 1) :
    modelRoundCapQ ε r δ θ a b = smoothCap ε r δ ((2 * ε + r ^ 2) * a) := by
  dsimp [modelRoundCapQ]
  rw [modelRoundCapInterp_eq_one_of_eq_one hb ha, hb]
  simp

private theorem smoothCap_eq_rSq_of_vertex {ε r δ : ℝ} :
    smoothCap ε r δ (r ^ 2 + 2 * ε) = r ^ 2 := by
  dsimp [smoothCap]
  ring

private theorem modelRoundScale_eq_one_of_vertex {ε r δ θ : ℝ} (hθ : 0 < θ) (hr : r ≠ 0) :
    modelRoundScale ε r δ θ (r ^ 2 + 2 * ε) = 1 := by
  dsimp [modelRoundScale]
  have harg : (r ^ 2 + 2 * ε - (r ^ 2 + 2 * ε - θ)) / θ = 1 := by
    field_simp [ne_of_gt hθ]
    ring
  rw [harg]
  have hratio : modelRoundRatio ε r δ (r ^ 2 + 2 * ε) = 1 := by
    dsimp [modelRoundRatio]
    rw [smoothCap_eq_rSq_of_vertex]
    have hden : (r ^ 2 + 2 * ε) - 2 * ε = r ^ 2 := by ring
    rw [hden]
    rw [div_self (pow_ne_zero 2 hr)]
  rw [hratio]
  rw [Real.sqrt_one]
  rw [Real.smoothTransition.one]
  ring

private theorem modelLowerRoundBound_eq_rSq_of_vertex {ε r δ θ : ℝ} (hθ : 0 < θ) (hr : r ≠ 0) :
    modelLowerRoundBound ε r δ θ (r ^ 2 + 2 * ε) = r ^ 2 := by
  dsimp [modelLowerRoundBound]
  rw [modelRoundScale_eq_one_of_vertex hθ hr]
  have harg : (r ^ 2 + 2 * ε) - 2 * ε = r ^ 2 := by ring
  rw [harg]
  ring

noncomputable def modelRoundCapGap (ε r δ θ : ℝ) (t : ℝ) : ℝ :=
  smoothCap ε r δ t - modelLowerRoundBound ε r δ θ t

theorem contDiff_modelRoundCapGap {ε r δ θ : ℝ} (hθ : 0 < θ) (hδ : 0 < δ)
    (hδr : δ < r ^ 2) (hθr : θ < r ^ 2) :
    ContDiff ℝ (⊤ : ℕ∞) (modelRoundCapGap ε r δ θ) := by
  change ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ =>
    smoothCap ε r δ t - modelLowerRoundBound ε r δ θ t)
  exact (smoothCap_contDiff ε r δ).sub (contDiff_modelLowerRoundBound hθ hδ hδr hθr)

noncomputable def modelRoundCapFactor (ε r δ θ : ℝ) (t : ℝ) : ℝ :=
  - hadamardFactor (modelRoundCapGap ε r δ θ)
      (r ^ 2 + 2 * ε) t

theorem modelRoundCapGap_eq_factor {ε r δ θ : ℝ} (hθ : 0 < θ) (hδ : 0 < δ)
    (hδr : δ < r ^ 2) (hθr : θ < r ^ 2) (t : ℝ) :
    modelRoundCapGap ε r δ θ t = (r ^ 2 + 2 * ε - t) * modelRoundCapFactor ε r δ θ t := by
  have hsq : 0 < r ^ 2 := lt_trans hθ hθr
  have hr : r ≠ 0 := by
    intro h
    subst h
    nlinarith
  have hD : ContDiff ℝ (⊤ : ℕ∞) (modelRoundCapGap ε r δ θ) :=
    contDiff_modelRoundCapGap hθ hδ hδr hθr
  have hgap0 : modelRoundCapGap ε r δ θ (r ^ 2 + 2 * ε) = 0 := by
    change smoothCap ε r δ (r ^ 2 + 2 * ε) -
      modelLowerRoundBound ε r δ θ (r ^ 2 + 2 * ε) = 0
    rw [smoothCap_eq_rSq_of_vertex, modelLowerRoundBound_eq_rSq_of_vertex hθ hr]
    ring
  have hhad := hD.sub_eq_smul_hadamardFactor (r ^ 2 + 2 * ε) t
  have hhad' : modelRoundCapGap ε r δ θ t =
      (t - (r ^ 2 + 2 * ε)) * hadamardFactor
        (modelRoundCapGap ε r δ θ) (r ^ 2 + 2 * ε) t := by
    simpa [hgap0] using hhad
  dsimp [modelRoundCapFactor]
  rw [hhad']
  ring

theorem contDiff_modelRoundCapFactor {ε r δ θ : ℝ} (hθ : 0 < θ) (hδ : 0 < δ)
    (hδr : δ < r ^ 2) (hθr : θ < r ^ 2) :
    ContDiff ℝ (⊤ : ℕ∞) (modelRoundCapFactor ε r δ θ) := by
  have hD : ContDiff ℝ (⊤ : ℕ∞) (modelRoundCapGap ε r δ θ) :=
    contDiff_modelRoundCapGap hθ hδ hδr hθr
  change ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ =>
    -hadamardFactor
      (modelRoundCapGap ε r δ θ) (r ^ 2 + 2 * ε) t)
  exact (hD.hadamardFactor (n := ⊤) (by simp) (r ^ 2 + 2 * ε)).neg

noncomputable def modelRoundCapQext (ε r δ θ : ℝ) (a b : ℝ) : ℝ :=
  modelLowerRoundBound ε r δ θ ((2 * ε + r ^ 2 * b) * a) +
    ((2 * ε + r ^ 2 * b) - (2 * ε + r ^ 2 * b) * a) *
      modelRoundCapFactor ε r δ θ ((2 * ε + r ^ 2 * b) * a)

theorem contDiff_modelRoundCapQext {ε r δ θ : ℝ} (hθ : 0 < θ) (hδ : 0 < δ)
    (hδr : δ < r ^ 2) (hθr : θ < r ^ 2) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => modelRoundCapQext ε r δ θ p.1 p.2) := by
  have hinner : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => (2 * ε + r ^ 2 * p.2) * p.1) := by
    fun_prop
  have hL : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : ℝ × ℝ => modelLowerRoundBound ε r δ θ ((2 * ε + r ^ 2 * p.2) * p.1)) :=
    (contDiff_modelLowerRoundBound hθ hδ hδr hθr).comp hinner
  have hH : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : ℝ × ℝ => modelRoundCapFactor ε r δ θ ((2 * ε + r ^ 2 * p.2) * p.1)) :=
    (contDiff_modelRoundCapFactor hθ hδ hδr hθr).comp hinner
  have hcoef : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : ℝ × ℝ => (2 * ε + r ^ 2 * p.2) - (2 * ε + r ^ 2 * p.2) * p.1) := by
    fun_prop
  dsimp [modelRoundCapQext]
  exact hL.add (hcoef.mul hH)

private theorem modelRoundCapInterp_denom_eq {ε r a b : ℝ} (hB : b * r ^ 2 + 2 * ε ≠ 0) :
    (1 - a) + (1 - b) * (r ^ 2 / (r ^ 2 * b + 2 * ε)) =
      (r ^ 2 + 2 * ε - (r ^ 2 * b + 2 * ε) * a) / (r ^ 2 * b + 2 * ε) := by
  field_simp [hB]
  ring

theorem modelRoundCapQeq_Qext {ε r δ θ : ℝ} (hε : 0 < ε) (hθ : 0 < θ)
    (hδ : 0 < δ) (hδr : δ < r ^ 2) (hθr : θ < r ^ 2) {a b : ℝ}
    (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    modelRoundCapQ ε r δ θ a b = modelRoundCapQext ε r δ θ a b := by
  by_cases ha : a = 1
  · have hq := modelRoundCapQ_eq_lowerBound_of_eq_one (ε := ε) (r := r) (δ := δ) (θ := θ)
      (a := a) (b := b) ha
    rw [hq]
    dsimp [modelRoundCapQext]
    rw [ha]
    simp
  · have ha_lt : a < 1 := lt_of_le_of_ne ha1 ha
    let B : ℝ := 2 * ε + r ^ 2 * b
    let t : ℝ := (2 * ε + r ^ 2 * b) * a
    let T : ℝ := r ^ 2 + 2 * ε
    have hBpos : 0 < B := by
      dsimp [B]
      nlinarith only [hε, hb0, sq_nonneg r]
    have hBne : B ≠ 0 := ne_of_gt hBpos
    have hBle : B ≤ T := by
      dsimp [B, T]
      nlinarith only [hb1]
    have ht_lt : t < T := by
      dsimp [t, T]
      nlinarith only [ha_lt, hBpos, hBle]
    have htne : t ≠ T := ne_of_lt ht_lt
    have hTtne : T - t ≠ 0 := by
      intro h
      have h' : t = T := by linarith
      exact htne h'
    have hdenom : (1 - a) + (1 - b) * (r ^ 2 / B) = (T - t) / B := by
      have hB' : b * r ^ 2 + 2 * ε ≠ 0 := by
        intro h
        apply hBne
        dsimp [B]
        nlinarith
      dsimp [B, t, T]
      rw [add_comm (2 * ε) (r ^ 2 * b)]
      exact modelRoundCapInterp_denom_eq (ε := ε) (r := r) (a := a) (b := b) hB'
    have hQ : modelRoundCapQ ε r δ θ a b =
        modelLowerRoundBound ε r δ θ t + modelRoundCapInterp ε r a b * modelRoundCapGap ε r δ θ t := by
      dsimp [modelRoundCapQ, modelRoundCapGap, t]
      ring
    have hgap : modelRoundCapGap ε r δ θ t = (T - t) * modelRoundCapFactor ε r δ θ t := by
      dsimp [T]
      exact modelRoundCapGap_eq_factor hθ hδ hδr hθr t
    have hmain : modelRoundCapQ ε r δ θ a b =
        modelLowerRoundBound ε r δ θ t + (B - B * a) * modelRoundCapFactor ε r δ θ t := by
      calc
        modelRoundCapQ ε r δ θ a b
            = modelLowerRoundBound ε r δ θ t +
                modelRoundCapInterp ε r a b * modelRoundCapGap ε r δ θ t := hQ
        _ = modelLowerRoundBound ε r δ θ t +
              modelRoundCapInterp ε r a b * ((T - t) * modelRoundCapFactor ε r δ θ t) := by
                rw [hgap]
        _ = modelLowerRoundBound ε r δ θ t +
              (B - B * a) * modelRoundCapFactor ε r δ θ t := by
                congr 1
                dsimp [modelRoundCapInterp]
                rw [show (1 - a) + (1 - b) * (r ^ 2 / (r ^ 2 * b + 2 * ε)) =
                    (1 - a) + (1 - b) * (r ^ 2 / B) by
                  dsimp [B]
                  ring_nf]
                rw [hdenom]
                field_simp [hBne, hTtne]
    rw [hmain]
    rfl

theorem contDiffOn_modelRoundCapQ_closed {ε r δ θ : ℝ} (hε : 0 < ε)
    (hθ : 0 < θ) (hδ : 0 < δ) (hδr : δ < r ^ 2) (hθr : θ < r ^ 2) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => modelRoundCapQ ε r δ θ p.1 p.2)
      {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1} := by
  refine (contDiff_modelRoundCapQext (ε := ε) (r := r) (δ := δ) (θ := θ)
    hθ hδ hδr hθr).contDiffOn.congr ?_
  intro p hp
  exact modelRoundCapQeq_Qext hε hθ hδ hδr hθr hp.2.1 hp.2.2.1 hp.2.2.2

theorem modelLowerRoundBound_le_smoothCap {ε r δ θ t : ℝ} (hδ : 0 < δ) (hθ : 0 < θ)
    (hδr : δ < r ^ 2) (ht : 2 * ε < t) :
    modelLowerRoundBound ε r δ θ t ≤ smoothCap ε r δ t := by
  dsimp [modelLowerRoundBound]
  have hsc := modelRoundScale_sq_le_ratio hδ hθ hδr ht
  have hden : 0 < t - 2 * ε := by linarith [ht]
  have hnum : 0 ≤ smoothCap ε r δ t := smoothCap_nonneg hδ hδr
  have hratio : modelRoundRatio ε r δ t * (t - 2 * ε) = smoothCap ε r δ t := by
    dsimp [modelRoundRatio]
    have hne : t - 2 * ε ≠ 0 := ne_of_gt hden
    rw [div_mul_cancel₀ _ hne]
  calc
    modelRoundScale ε r δ θ t ^ 2 * (t - 2 * ε) ≤
        modelRoundRatio ε r δ t * (t - 2 * ε) :=
      mul_le_mul_of_nonneg_right hsc (le_of_lt hden)
    _ = smoothCap ε r δ t := hratio

theorem modelLowerRoundMap_mem_attached_strict {n k : ℕ} (hk : k ≤ n) (c ε r δ θ : ℝ)
    (hδ : 0 < δ) (hθ : 0 < θ) (hδr : δ < r ^ 2) (hθr : θ < r ^ 2)
    (y : MorseModel n) (hy : morseNormalForm hk c y < c - ε) :
    modelAttachedFunction hk c ε r δ (modelLowerRoundMap hk ε r δ θ y) < c := by
  dsimp [modelAttachedFunction]
  rw [modelLowerRoundMap_posPart, modelLowerRoundMap_negPart]
  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hstrict : ‖posPart hk y‖ ^ 2 < ‖negPart hk y‖ ^ 2 - 2 * ε := by
    have hsplit := morseNormalForm_split hk c y
    nlinarith only [hsplit, hy]
  have ht : 2 * ε < ‖negPart hk y‖ ^ 2 := by
    have hpos0 : 0 ≤ ‖posPart hk y‖ ^ 2 := sq_nonneg _
    nlinarith only [hstrict, hpos0]
  have hscale_pos : 0 < modelRoundScale ε r δ θ (‖negPart hk y‖ ^ 2) :=
    modelRoundScale_pos hδ hθ hδr hθr
  have hscale2_pos : 0 < modelRoundScale ε r δ θ (‖negPart hk y‖ ^ 2) ^ 2 :=
    sq_pos_of_pos hscale_pos
  have hlt : modelRoundScale ε r δ θ (‖negPart hk y‖ ^ 2) ^ 2 * ‖posPart hk y‖ ^ 2 <
      modelRoundScale ε r δ θ (‖negPart hk y‖ ^ 2) ^ 2 *
        (‖negPart hk y‖ ^ 2 - 2 * ε) := by
    exact mul_lt_mul_of_pos_left hstrict hscale2_pos
  have hbnd : modelLowerRoundBound ε r δ θ (‖negPart hk y‖ ^ 2) ≤
      smoothCap ε r δ (‖negPart hk y‖ ^ 2) :=
    modelLowerRoundBound_le_smoothCap hδ hθ hδr ht
  have hmain : modelRoundScale ε r δ θ (‖negPart hk y‖ ^ 2) ^ 2 * ‖posPart hk y‖ ^ 2 <
      smoothCap ε r δ (‖negPart hk y‖ ^ 2) := by
    have hle' : modelRoundScale ε r δ θ (‖negPart hk y‖ ^ 2) ^ 2 *
        (‖negPart hk y‖ ^ 2 - 2 * ε) ≤
        smoothCap ε r δ (‖negPart hk y‖ ^ 2) := by
      simpa [modelLowerRoundBound] using hbnd
    exact lt_of_lt_of_le hlt hle'
  nlinarith

theorem morseNorm_le_of_negPart_le_lower {n k : ℕ} (hk : k ≤ n) (c ε r δ R₀ : ℝ)
    (hε : 0 ≤ ε) (hR0 : 0 ≤ R₀) (hbig : 2 * (r ^ 2 + 2 * ε + δ) ≤ R₀ ^ 2)
    {y : MorseModel n} (hneg : ‖negPart hk y‖ ^ 2 ≤ r ^ 2 + 2 * ε + δ)
    (hlow : morseNormalForm hk c y ≤ c - ε) :
    morseNorm n y ≤ R₀ := by
  have hsplit := morseNormalForm_split hk c y
  have hpos : ‖posPart hk y‖ ^ 2 ≤ ‖negPart hk y‖ ^ 2 - 2 * ε := by
    nlinarith only [hsplit, hlow]
  have hpos_le : ‖posPart hk y‖ ^ 2 ≤ r ^ 2 + δ := by nlinarith only [hpos, hneg]
  have hsum : ‖negPart hk y‖ ^ 2 + ‖posPart hk y‖ ^ 2 ≤ R₀ ^ 2 := by
    nlinarith only [hneg, hpos_le, hbig, hε]
  have hsq : morseNorm n y ^ 2 ≤ R₀ ^ 2 := by
    rw [morseNorm_sq_eq_negPart_add_posPart hk y]
    exact hsum
  have hnonneg : 0 ≤ morseNorm n y := by
    dsimp [morseNorm]
    exact norm_nonneg _
  have habs : |morseNorm n y| ≤ |R₀| := sq_le_sq.mp hsq
  rwa [abs_of_nonneg hnonneg, abs_of_nonneg hR0] at habs

theorem modelLowerRoundBound_eq_smoothCap_of_ge {ε r δ θ t : ℝ} (hδ : 0 < δ) (hθ : 0 < θ)
    (hδr : δ < r ^ 2) (ht : r ^ 2 + 2 * ε ≤ t) :
    modelLowerRoundBound ε r δ θ t = smoothCap ε r δ t := by
  dsimp [modelLowerRoundBound]
  have hτ : Real.smoothTransition ((t - (r ^ 2 + 2 * ε - θ)) / θ) = 1 := by
    have harg : 1 ≤ (t - (r ^ 2 + 2 * ε - θ)) / θ := by
      have hden : 0 < θ := hθ
      exact (le_div_iff₀ hden).2 (by nlinarith only [ht])
    exact Real.smoothTransition.one_of_one_le harg
  have hsc : modelRoundScale ε r δ θ t = Real.sqrt (modelRoundRatio ε r δ t) := by
    dsimp [modelRoundScale]
    rw [hτ]
    ring
  rw [hsc]
  have hden : 0 < t - 2 * ε := by nlinarith only [ht, hδr, hδ]
  have hratio_nonneg : 0 ≤ modelRoundRatio ε r δ t := by
    dsimp [modelRoundRatio]
    exact div_nonneg (smoothCap_nonneg hδ hδr) (le_of_lt hden)
  rw [Real.sq_sqrt hratio_nonneg]
  dsimp [modelRoundRatio]
  rw [div_mul_cancel₀ _ (ne_of_gt hden)]

theorem modelRoundCapInterp_nonneg {ε r a b : ℝ} (hε : 0 < ε) (ha1 : a ≤ 1)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    0 ≤ modelRoundCapInterp ε r a b := by
  by_cases ha : a = 1
  · rw [modelRoundCapInterp_eq_zero_of_eq_one ha]
  · have ha_lt : a < 1 := lt_of_le_of_ne ha1 ha
    have ha' : 1 - a > 0 := by linarith
    dsimp [modelRoundCapInterp]
    have h1 : 0 < r ^ 2 * b + 2 * ε := by nlinarith only [hε, hb0, sq_nonneg r]
    have h2 : 0 ≤ (1 - b) * (r ^ 2 / (r ^ 2 * b + 2 * ε)) := by
      exact mul_nonneg (by nlinarith only [hb1]) (div_nonneg (sq_nonneg r) (le_of_lt h1))
    have hden : 0 < (1 - a) + (1 - b) * (r ^ 2 / (r ^ 2 * b + 2 * ε)) := by
      nlinarith only [ha', h2]
    exact div_nonneg (le_of_lt ha') (le_of_lt hden)

theorem modelRoundCapInterp_le_one {ε r a b : ℝ} (hε : 0 < ε) (ha1 : a ≤ 1)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    modelRoundCapInterp ε r a b ≤ 1 := by
  by_cases ha : a = 1
  · rw [modelRoundCapInterp_eq_zero_of_eq_one ha]
    norm_num
  · have ha_lt : a < 1 := lt_of_le_of_ne ha1 ha
    have ha' : 1 - a > 0 := by linarith
    dsimp [modelRoundCapInterp]
    have h1 : 0 < r ^ 2 * b + 2 * ε := by nlinarith only [hε, hb0, sq_nonneg r]
    have h2 : 0 ≤ (1 - b) * (r ^ 2 / (r ^ 2 * b + 2 * ε)) := by
      exact mul_nonneg (by nlinarith only [hb1]) (div_nonneg (sq_nonneg r) (le_of_lt h1))
    have hden : 0 < (1 - a) + (1 - b) * (r ^ 2 / (r ^ 2 * b + 2 * ε)) := by
      nlinarith only [ha', h2]
    rw [div_le_iff₀ hden]
    nlinarith only [ha', h2]

theorem modelRoundCapInverse_params {ε r t φ a b : ℝ} (hε : 0 < ε) (hr : 0 < r)
    (htpos : 0 < t) (htr : t < r ^ 2 + 2 * ε) (hφ0 : 0 ≤ φ) (hφ1 : φ ≤ 1)
    (hphiD : 2 * ε - t ≤ φ * (r ^ 2 + 2 * ε - t))
    (ha : a = t / (t + φ * (r ^ 2 + 2 * ε - t)))
    (hb : b = (t / a - 2 * ε) / r ^ 2) :
    (2 * ε + r ^ 2 * b) * a = t ∧
      t * (1 - a) / (a * (r ^ 2 + 2 * ε - t)) = φ ∧
      0 < a ∧ a ≤ 1 ∧ 0 ≤ b ∧ b ≤ 1 := by
  let _ := hε
  let D : ℝ := r ^ 2 + 2 * ε - t
  have hDpos : 0 < D := by
    dsimp [D]
    nlinarith only [htr]
  have hden_pos : 0 < t + φ * D := by nlinarith only [htpos, hφ0, hDpos]
  have hden_ne : t + φ * D ≠ 0 := ne_of_gt hden_pos
  have hane_aux : 0 < a := by
    have ha' : a = t / (t + φ * D) := by
      simpa [D] using ha
    rw [ha']
    exact div_pos htpos hden_pos
  have hane : a ≠ 0 := ne_of_gt hane_aux
  have hrec : t / a = t + φ * D := by
    have ha' : a = t / (t + φ * D) := by
      simpa [D] using ha
    rw [ha']
    field_simp [hden_ne]
  have ha1 : a ≤ 1 := by
    have ha' : a = t / (t + φ * D) := by
      simpa [D] using ha
    rw [ha']
    rw [div_le_iff₀ hden_pos]
    nlinarith only [hφ0, hDpos]
  have hr2pos : 0 < r ^ 2 := sq_pos_of_pos hr
  have hmain : (2 * ε + r ^ 2 * b) * a = t := by
    rw [hb]
    have hr2ne : r ^ 2 ≠ 0 := ne_of_gt hr2pos
    field_simp [hr2ne, hane]
    nlinarith only [hrec]
  have hphi : t * (1 - a) / (a * D) = φ := by
    have ha' : a = t / (t + φ * D) := by
      simpa [D] using ha
    have hDne : D ≠ 0 := ne_of_gt hDpos
    rw [ha']
    field_simp [hden_ne, hane_aux, hDne]
    nlinarith only [hDpos]
  have hbnonneg : 0 ≤ b := by
    rw [hb]
    rw [div_nonneg_iff]
    left
    constructor
    · dsimp [D] at hrec
      nlinarith only [hrec, hphiD]
    · exact le_of_lt hr2pos
  have hb1 : b ≤ 1 := by
    rw [hb]
    rw [div_le_iff₀ hr2pos]
    have hrec' : t / a - 2 * ε = φ * D + t - 2 * ε := by nlinarith only [hrec]
    rw [hrec']
    dsimp [D]
    nlinarith only [hφ1, htr, hε, hr]
  exact ⟨hmain, hphi, hane_aux, ha1, hbnonneg, hb1⟩

theorem modelRoundCapQ_le_smoothCap {ε r δ θ a b t : ℝ} (hδ : 0 < δ) (hθ : 0 < θ)
    (hδr : δ < r ^ 2) (hφ1 : modelRoundCapInterp ε r a b ≤ 1)
    (ht : t = (2 * ε + r ^ 2 * b) * a) :
    modelRoundCapQ ε r δ θ a b ≤ smoothCap ε r δ t := by
  dsimp [modelRoundCapQ]
  have hsc : modelLowerRoundBound ε r δ θ t ≤ smoothCap ε r δ t := by
    by_cases ht0 : 2 * ε < t
    · exact modelLowerRoundBound_le_smoothCap hδ hθ hδr ht0
    · have ht' : t ≤ 2 * ε := le_of_not_gt ht0
      have hb0' : modelLowerRoundBound ε r δ θ t ≤ 0 := by
        dsimp [modelLowerRoundBound]
        exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (by nlinarith only [ht'])
      exact le_trans hb0' (smoothCap_nonneg hδ hδr)
  have hmul : (1 - modelRoundCapInterp ε r a b) *
      (modelLowerRoundBound ε r δ θ t - smoothCap ε r δ t) ≤ 0 := by
    nlinarith only [hφ1, hsc]
  rw [← ht]
  nlinarith only [hmul]

theorem modelRoundCapQ_le_rSq {ε r δ θ a b : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (hθ : 0 < θ)
    (hδr : δ < r ^ 2) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    modelRoundCapQ ε r δ θ a b ≤ r ^ 2 := by
  have hφ1 : modelRoundCapInterp ε r a b ≤ 1 := modelRoundCapInterp_le_one hε ha1 hb0 hb1
  have hq : modelRoundCapQ ε r δ θ a b ≤ smoothCap ε r δ ((2 * ε + r ^ 2 * b) * a) :=
    modelRoundCapQ_le_smoothCap hδ hθ hδr hφ1 rfl
  have hsmooth : smoothCap ε r δ ((2 * ε + r ^ 2 * b) * a) ≤ r ^ 2 := by
    dsimp [smoothCap]
    have hB : 2 * ε + r ^ 2 * b ≤ 2 * ε + r ^ 2 := by nlinarith only [hb1]
    have hB0 : 0 ≤ 2 * ε + r ^ 2 * b := by nlinarith only [hε, hb0, sq_nonneg r]
    have hmul : (2 * ε + r ^ 2 * b) * a ≤ 2 * ε + r ^ 2 * b :=
      by simpa using (mul_le_mul_of_nonneg_left ha1 hB0 : (2 * ε + r ^ 2 * b) * a ≤
        (2 * ε + r ^ 2 * b) * 1)
    have hcoef : (2 * ε + r ^ 2 * b) * a - 2 * ε - r ^ 2 ≤ 0 := by nlinarith only [hmul, hB]
    have hτ : 0 ≤ Real.smoothTransition (((2 * ε + r ^ 2 * b) * a - (r ^ 2 + 2 * ε - δ)) / (2 * δ)) :=
      Real.smoothTransition.nonneg _
    nlinarith only [hcoef, hτ]
  exact le_trans hq hsmooth

/-! ## The rounded handle and its attaching region -/

noncomputable def modelHandleRoundMap {n k : ℕ} (hk : k ≤ n) (ε r δ θ : ℝ)
    (p : StandardHandle k (n - k)) : MorseModel n :=
  recombine hk
    (Real.sqrt (2 * ε + r ^ 2 * ‖(p.2 : EuclideanSpace ℝ (Fin (n - k)))‖ ^ 2) •
      (p.1 : EuclideanSpace ℝ (Fin k)))
    ((Real.sqrt (modelRoundCapQ ε r δ θ (‖(p.1 : EuclideanSpace ℝ (Fin k))‖ ^ 2)
        (‖(p.2 : EuclideanSpace ℝ (Fin (n - k)))‖ ^ 2)) / ‖(p.2 : EuclideanSpace ℝ (Fin (n - k)))‖) •
      (p.2 : EuclideanSpace ℝ (Fin (n - k))))

theorem modelHandleRoundMap_negPart {n k : ℕ} (hk : k ≤ n) (ε r δ θ : ℝ)
    (p : StandardHandle k (n - k)) :
    negPart hk (modelHandleRoundMap hk ε r δ θ p) =
      (Real.sqrt (2 * ε + r ^ 2 * ‖(p.2 : EuclideanSpace ℝ (Fin (n - k)))‖ ^ 2) •
        (p.1 : EuclideanSpace ℝ (Fin k))) := by
  dsimp [modelHandleRoundMap]
  rw [negPart_recombine]

theorem modelHandleRoundMap_posPart {n k : ℕ} (hk : k ≤ n) (ε r δ θ : ℝ)
    (p : StandardHandle k (n - k)) :
    posPart hk (modelHandleRoundMap hk ε r δ θ p) =
      ((Real.sqrt (modelRoundCapQ ε r δ θ (‖(p.1 : EuclideanSpace ℝ (Fin k))‖ ^ 2)
        (‖(p.2 : EuclideanSpace ℝ (Fin (n - k)))‖ ^ 2)) / ‖(p.2 : EuclideanSpace ℝ (Fin (n - k)))‖) •
        (p.2 : EuclideanSpace ℝ (Fin (n - k)))) := by
  dsimp [modelHandleRoundMap]
  rw [posPart_recombine]

theorem norm_smul_div_norm_sq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (q : ℝ) (w : E) (hw : w ≠ 0) :
    ‖((Real.sqrt q / ‖w‖) • w : E)‖ ^ 2 = (Real.sqrt q) ^ 2 := by
  have hw' : ‖w‖ ≠ 0 := by
    intro h
    exact hw (norm_eq_zero.mp h)
  rw [norm_smul]
  rw [Real.norm_eq_abs]
  rw [abs_of_nonneg (div_nonneg (Real.sqrt_nonneg q) (norm_nonneg w))]
  rw [mul_pow]
  rw [div_pow]
  rw [div_mul_cancel₀ _ (pow_ne_zero 2 hw')]

theorem modelHandleRoundMap_mem_attached {n k : ℕ} (hk : k ≤ n) (ε r δ θ : ℝ)
    (hε : 0 < ε) (hδ : 0 < δ) (hθ : 0 < θ) (hδr : δ < r ^ 2)
    (p : StandardHandle k (n - k)) :
    modelHandleRoundMap hk ε r δ θ p ∈ modelAttachedRegion hk ε r δ := by
  dsimp [modelAttachedRegion]
  rw [modelHandleRoundMap_posPart]
  rw [modelHandleRoundMap_negPart]
  let a : ℝ := ‖(p.1 : EuclideanSpace ℝ (Fin k))‖ ^ 2
  let b : ℝ := ‖(p.2 : EuclideanSpace ℝ (Fin (n - k)))‖ ^ 2
  let t : ℝ := (2 * ε + r ^ 2 * b) * a
  have ha1 : a ≤ 1 := by
    dsimp [a]
    nlinarith only [norm_nonneg (p.1 : EuclideanSpace ℝ (Fin k)), p.1.2]
  have hb0 : 0 ≤ b := by
    dsimp [b]
    exact sq_nonneg _
  have hb1 : b ≤ 1 := by
    dsimp [b]
    have hnon : 0 ≤ ‖(p.2 : EuclideanSpace ℝ (Fin (n - k)))‖ := norm_nonneg _
    have hle := sq_le_sq' (by linarith [hnon]) p.2.2
    simpa using hle
  have hφ0 : 0 ≤ modelRoundCapInterp ε r a b := by
    exact modelRoundCapInterp_nonneg hε ha1 hb0 hb1
  have hφ1 : modelRoundCapInterp ε r a b ≤ 1 := by
    exact modelRoundCapInterp_le_one hε ha1 hb0 hb1
  have hq_le : modelRoundCapQ ε r δ θ a b ≤ smoothCap ε r δ t := by
    dsimp [modelRoundCapQ]
    have hsc : modelLowerRoundBound ε r δ θ t ≤ smoothCap ε r δ t := by
      by_cases ht : 2 * ε < t
      · exact modelLowerRoundBound_le_smoothCap hδ hθ hδr ht
      · have ht' : t ≤ 2 * ε := le_of_not_gt ht
        have hb0' : modelLowerRoundBound ε r δ θ t ≤ 0 := by
          dsimp [modelLowerRoundBound]
          exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (by nlinarith only [ht'])
        exact le_trans hb0' (smoothCap_nonneg hδ hδr)
    have hmul : (1 - modelRoundCapInterp ε r a b) *
        (modelLowerRoundBound ε r δ θ t - smoothCap ε r δ t) ≤ 0 := by
      nlinarith only [hφ1, hsc]
    nlinarith only [hmul]
  by_cases hw : (p.2 : EuclideanSpace ℝ (Fin (n - k))) = 0
  · have hzero : ((Real.sqrt (modelRoundCapQ ε r δ θ a b) / ‖(p.2 : EuclideanSpace ℝ (Fin (n - k)))‖) •
        (p.2 : EuclideanSpace ℝ (Fin (n - k))) : EuclideanSpace ℝ (Fin (n - k))) = 0 := by
      rw [hw]
      simp
    rw [hzero]
    norm_num
    exact smoothCap_nonneg hδ hδr
  · have hnorm' := norm_smul_div_norm_sq (modelRoundCapQ ε r δ θ a b)
      (p.2 : EuclideanSpace ℝ (Fin (n - k))) hw
    have hsq : (Real.sqrt (modelRoundCapQ ε r δ θ a b)) ^ 2 ≤ smoothCap ε r δ t := by
      by_cases hq0 : 0 ≤ modelRoundCapQ ε r δ θ a b
      · rw [Real.sq_sqrt hq0]
        exact hq_le
      · have hsqrt : Real.sqrt (modelRoundCapQ ε r δ θ a b) = 0 :=
          Real.sqrt_eq_zero_of_nonpos (le_of_not_ge hq0)
        rw [hsqrt]
        norm_num
        exact smoothCap_nonneg hδ hδr
    have hnorm : ‖((Real.sqrt (modelRoundCapQ ε r δ θ a b) / ‖(p.2 : EuclideanSpace ℝ (Fin (n - k)))‖) •
        (p.2 : EuclideanSpace ℝ (Fin (n - k))) : EuclideanSpace ℝ (Fin (n - k)))‖ ^ 2 ≤
        smoothCap ε r δ t := by
      rw [hnorm']
      exact hsq
    have hneg : ‖(Real.sqrt (2 * ε + r ^ 2 * ‖(p.2 : EuclideanSpace ℝ (Fin (n - k)))‖ ^ 2) •
        (p.1 : EuclideanSpace ℝ (Fin k)) : EuclideanSpace ℝ (Fin k))‖ ^ 2 = t := by
      dsimp [t, b]
      rw [norm_smul]
      rw [Real.norm_eq_abs]
      rw [abs_of_nonneg (Real.sqrt_nonneg _)]
      rw [mul_pow]
      have harg : 0 ≤ 2 * ε + r ^ 2 * ‖(p.2 : EuclideanSpace ℝ (Fin (n - k)))‖ ^ 2 := by
        nlinarith only [hε, sq_nonneg (‖(p.2 : EuclideanSpace ℝ (Fin (n - k)))‖ : ℝ)]
      rw [Real.sq_sqrt harg]
    simpa [a, b, t, hneg] using hnorm

theorem modelHandleRoundMap_attaching_eq_lower {n k : ℕ} (hk : k ≤ n) (ε r δ θ : ℝ)
    (hε : 0 < ε) (hδ : 0 < δ) (hθ : 0 < θ) (hδr : δ < r ^ 2) (hr : 0 < r)
    (p : StandardHandle k (n - k)) (hp : ‖(p.1 : EuclideanSpace ℝ (Fin k))‖ = 1) :
    modelHandleRoundMap hk ε r δ θ p =
      modelLowerRoundMap hk ε r δ θ (modelHandleMap hk ε r p) := by
  rw [← recombine_decompose hk (modelHandleRoundMap hk ε r δ θ p)]
  rw [← recombine_decompose hk (modelLowerRoundMap hk ε r δ θ (modelHandleMap hk ε r p))]
  have hneg : negPart hk (modelHandleRoundMap hk ε r δ θ p) =
      negPart hk (modelLowerRoundMap hk ε r δ θ (modelHandleMap hk ε r p)) := by
    rw [modelHandleRoundMap_negPart]
    rw [modelLowerRoundMap_negPart]
    rw [modelHandleMap_negPart]
  have hpos : posPart hk (modelHandleRoundMap hk ε r δ θ p) =
      posPart hk (modelLowerRoundMap hk ε r δ θ (modelHandleMap hk ε r p)) := by
    rw [modelHandleRoundMap_posPart]
    rw [modelLowerRoundMap_posPart]
    rw [modelHandleMap_posPart]
    let w : EuclideanSpace ℝ (Fin (n - k)) := p.2
    let t : ℝ := 2 * ε + r ^ 2 * ‖w‖ ^ 2
    have hq0 : modelRoundCapQ ε r δ θ (‖(p.1 : EuclideanSpace ℝ (Fin k))‖ ^ 2) (‖w‖ ^ 2) =
        modelRoundScale ε r δ θ t ^ 2 * (t - 2 * ε) := by
      have hq' := modelRoundCapQ_eq_lowerBound_of_eq_one (ε := ε) (r := r) (δ := δ) (θ := θ)
        (a := ‖(p.1 : EuclideanSpace ℝ (Fin k))‖ ^ 2) (b := ‖w‖ ^ 2) (by
          have hnon : 0 ≤ ‖(p.1 : EuclideanSpace ℝ (Fin k))‖ := norm_nonneg _
          nlinarith only [hp])
      dsimp [modelLowerRoundBound] at hq'
      simpa [t] using hq'
    by_cases hw : w = 0
    · simp [w, hw]
    · have hwn : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw
      have hwpos : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg w) (Ne.symm hwn)
      have ht : 2 * ε < t := by
        have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
        have hw2 : 0 < ‖w‖ ^ 2 := sq_pos_of_pos hwpos
        have hprod : 0 < r ^ 2 * ‖w‖ ^ 2 := mul_pos hr2 hw2
        dsimp [t]
        nlinarith only [hprod]
      have hsc_nonneg : 0 ≤ modelRoundScale ε r δ θ t := modelRoundScale_nonneg hδ hθ hδr ht
      have hsc_eq : Real.sqrt (modelRoundCapQ ε r δ θ (‖(p.1 : EuclideanSpace ℝ (Fin k))‖ ^ 2)
          (‖w‖ ^ 2)) / ‖w‖ = modelRoundScale ε r δ θ t * r := by
        rw [hq0]
        have hte : t - 2 * ε = r ^ 2 * ‖w‖ ^ 2 := by
          dsimp [t]
          ring
        rw [hte]
        have hprod : modelRoundScale ε r δ θ t ^ 2 * (r ^ 2 * ‖w‖ ^ 2) =
            (modelRoundScale ε r δ θ t * r * ‖w‖) ^ 2 := by
          ring
        rw [hprod]
        rw [Real.sqrt_sq_eq_abs]
        rw [abs_of_nonneg (mul_nonneg (mul_nonneg hsc_nonneg (le_of_lt hr)) (norm_nonneg w))]
        field_simp [hwn]
      rw [hsc_eq]
      rw [smul_smul]
      congr 1
      have harg2 : 0 ≤ 2 * ε + r ^ 2 * ‖w‖ ^ 2 := by
        nlinarith only [hε, sq_nonneg ‖w‖]
      have hneg_norm : ‖negPart hk (modelHandleMap hk ε r p)‖ ^ 2 = t := by
        rw [modelHandleMap_negPart]
        rw [norm_smul]
        rw [Real.norm_eq_abs]
        rw [abs_of_nonneg (Real.sqrt_nonneg _)]
        rw [mul_pow]
        rw [Real.sq_sqrt harg2]
        have hu : ‖(p.1 : EuclideanSpace ℝ (Fin k))‖ ^ 2 = 1 := by
          have hnon : 0 ≤ ‖(p.1 : EuclideanSpace ℝ (Fin k))‖ := norm_nonneg _
          nlinarith only [hp, hnon]
        dsimp [t]
        rw [hu, mul_one]
      rw [hneg_norm]
  have hpairs : (negPart hk (modelHandleRoundMap hk ε r δ θ p),
      posPart hk (modelHandleRoundMap hk ε r δ θ p)) =
      (negPart hk (modelLowerRoundMap hk ε r δ θ (modelHandleMap hk ε r p)),
        posPart hk (modelLowerRoundMap hk ε r δ θ (modelHandleMap hk ε r p))) := by
    apply Prod.ext
    · exact hneg
    · exact hpos
  exact congrArg (fun q : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (n - k)) =>
    recombine hk q.1 q.2) hpairs

theorem modelRoundCapQ_ge_lowerBound {ε r δ θ a b : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hθ : 0 < θ) (hδr : δ < r ^ 2) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (ht : 2 * ε < (2 * ε + r ^ 2 * b) * a) :
    modelLowerRoundBound ε r δ θ ((2 * ε + r ^ 2 * b) * a) ≤ modelRoundCapQ ε r δ θ a b := by
  let t : ℝ := (2 * ε + r ^ 2 * b) * a
  have hφ0 : 0 ≤ modelRoundCapInterp ε r a b := modelRoundCapInterp_nonneg hε ha1 hb0 hb1
  have hφ1 : modelRoundCapInterp ε r a b ≤ 1 := modelRoundCapInterp_le_one hε ha1 hb0 hb1
  have hsc : modelLowerRoundBound ε r δ θ t ≤ smoothCap ε r δ t :=
    modelLowerRoundBound_le_smoothCap hδ hθ hδr ht
  dsimp [modelRoundCapQ]
  have hmul : 0 ≤ modelRoundCapInterp ε r a b *
      (smoothCap ε r δ t - modelLowerRoundBound ε r δ θ t) := by
    nlinarith only [hφ0, hsc]
  nlinarith only [hmul]

theorem modelRoundGap_lt_zero_of_lt {ε r δ t : ℝ} (hδ : 0 < δ) (ht : t < r ^ 2 + 2 * ε) :
    modelRoundGap ε r δ t < 0 := by
  dsimp [modelRoundGap]
  have hcoef : t - 2 * ε - r ^ 2 < 0 := by nlinarith only [ht]
  have hτ1 : Real.smoothTransition ((t - (r ^ 2 + 2 * ε - δ)) / (2 * δ)) < 1 := by
    have harg : (t - (r ^ 2 + 2 * ε - δ)) / (2 * δ) < 1 := by
      have hden : 0 < 2 * δ := by positivity
      exact (div_lt_iff₀ hden).2 (by nlinarith only [hδ, ht])
    exact Real.smoothTransition.lt_one_of_lt_one harg
  have hmul : (t - 2 * ε - r ^ 2) *
      (1 - Real.smoothTransition ((t - (r ^ 2 + 2 * ε - δ)) / (2 * δ))) < 0 := by
    nlinarith only [hcoef, hτ1]
  change t - 2 * ε - (r ^ 2 + (t - 2 * ε - r ^ 2) *
    Real.smoothTransition ((t - (r ^ 2 + 2 * ε - δ)) / (2 * δ))) < 0
  nlinarith only [hmul]

theorem modelRoundRatio_gt_one_of_lt {ε r δ t : ℝ} (hδ : 0 < δ) (ht : 2 * ε < t)
    (ht0 : t < r ^ 2 + 2 * ε) :
    1 < modelRoundRatio ε r δ t := by
  have hgap : modelRoundGap ε r δ t < 0 := modelRoundGap_lt_zero_of_lt hδ ht0
  dsimp [modelRoundRatio, modelRoundGap] at hgap ⊢
  have hden : 0 < t - 2 * ε := by linarith [ht]
  rw [one_lt_div₀ hden]
  nlinarith only [hgap]

theorem modelRoundScale_sq_lt_ratio {ε r δ θ t : ℝ} (hδ : 0 < δ) (hθ : 0 < θ)
    (hδr : δ < r ^ 2) (ht : 2 * ε < t) (ht0 : t < r ^ 2 + 2 * ε) :
    modelRoundScale ε r δ θ t ^ 2 < modelRoundRatio ε r δ t := by
  have hratio1 : 1 < Real.sqrt (modelRoundRatio ε r δ t) := by
    have hratio : 1 < modelRoundRatio ε r δ t := modelRoundRatio_gt_one_of_lt hδ ht ht0
    have hratio0 : 0 ≤ modelRoundRatio ε r δ t := by nlinarith only [hratio]
    have hsq : 1 < (Real.sqrt (modelRoundRatio ε r δ t)) ^ 2 := by
      rw [Real.sq_sqrt hratio0]
      exact hratio
    have hnon : 0 ≤ Real.sqrt (modelRoundRatio ε r δ t) := Real.sqrt_nonneg _
    nlinarith only [hsq, hnon]
  have hτ1 : Real.smoothTransition ((t - (r ^ 2 + 2 * ε - θ)) / θ) < 1 := by
    have harg : (t - (r ^ 2 + 2 * ε - θ)) / θ < 1 := by
      have hden : 0 < θ := hθ
      exact (div_lt_iff₀ hden).2 (by nlinarith only [ht0])
    exact Real.smoothTransition.lt_one_of_lt_one harg
  have hscale : modelRoundScale ε r δ θ t < Real.sqrt (modelRoundRatio ε r δ t) := by
    dsimp [modelRoundScale]
    have hmul : (1 - Real.smoothTransition ((t - (r ^ 2 + 2 * ε - θ)) / θ)) *
        (1 - Real.sqrt (modelRoundRatio ε r δ t)) < 0 := by
      nlinarith only [hτ1, hratio1]
    have hring : 1 - Real.smoothTransition ((t - (r ^ 2 + 2 * ε - θ)) / θ) *
          (1 - Real.sqrt (modelRoundRatio ε r δ t)) -
        Real.sqrt (modelRoundRatio ε r δ t) =
        (1 - Real.smoothTransition ((t - (r ^ 2 + 2 * ε - θ)) / θ)) *
          (1 - Real.sqrt (modelRoundRatio ε r δ t)) := by
      ring
    have hsub : 1 - Real.smoothTransition ((t - (r ^ 2 + 2 * ε - θ)) / θ) *
          (1 - Real.sqrt (modelRoundRatio ε r δ t)) -
        Real.sqrt (modelRoundRatio ε r δ t) < 0 := by
      rw [hring]
      exact hmul
    linarith
  have hnon : 0 ≤ modelRoundScale ε r δ θ t := modelRoundScale_nonneg hδ hθ hδr ht
  have hsqrt : 0 ≤ Real.sqrt (modelRoundRatio ε r δ t) := Real.sqrt_nonneg _
  have habs : |modelRoundScale ε r δ θ t| < |Real.sqrt (modelRoundRatio ε r δ t)| := by
    rw [abs_of_nonneg hnon, abs_of_nonneg hsqrt]
    exact hscale
  have hsq' : modelRoundScale ε r δ θ t ^ 2 < (Real.sqrt (modelRoundRatio ε r δ t)) ^ 2 := by
    exact (sq_lt_sq.mpr habs)
  have hratio0 : 0 ≤ modelRoundRatio ε r δ t := by
    have hratio : 1 < modelRoundRatio ε r δ t := modelRoundRatio_gt_one_of_lt hδ ht ht0
    nlinarith only [hratio]
  rw [Real.sq_sqrt hratio0] at hsq'
  exact hsq'

noncomputable def modelCapRoundedLowerFunctionInner {n k : ℕ} (hk : k ≤ n)
    (c ε r δ θ : ℝ) (y : MorseModel n) : ℝ :=
  c + (1 / 2) *
    (‖posPart hk y‖ ^ (2 : ℕ) - modelLowerRoundBound ε r δ θ (‖negPart hk y‖ ^ (2 : ℕ)))

theorem contDiff_modelCapRoundedLowerFunctionInner {n k : ℕ} (hk : k ≤ n)
    (c ε r δ θ : ℝ) (hθ : 0 < θ) (hδ : 0 < δ) (hδr : δ < r ^ 2) (hθr : θ < r ^ 2) :
    ContDiff ℝ (⊤ : ℕ∞) (modelCapRoundedLowerFunctionInner hk c ε r δ θ) := by
  have hneg : ContDiff ℝ (⊤ : ℕ∞) (fun y : MorseModel n => ‖negPart hk y‖ ^ 2) := by
    rw [show (fun y : MorseModel n => ‖negPart hk y‖ ^ 2) =
        fun y : MorseModel n => ∑ i : Fin k, (negPart hk y i) ^ 2 by
      funext y
      exact EuclideanSpace.real_norm_sq_eq (negPart hk y)]
    fun_prop
  have hpos : ContDiff ℝ (⊤ : ℕ∞) (fun y : MorseModel n => ‖posPart hk y‖ ^ 2) := by
    rw [show (fun y : MorseModel n => ‖posPart hk y‖ ^ 2) =
        fun y : MorseModel n => ∑ j : Fin (n - k), (posPart hk y j) ^ 2 by
      funext y
      exact EuclideanSpace.real_norm_sq_eq (posPart hk y)]
    fun_prop
  have hbound : ContDiff ℝ (⊤ : ℕ∞)
      (fun y : MorseModel n => modelLowerRoundBound ε r δ θ (‖negPart hk y‖ ^ 2)) :=
    (contDiff_modelLowerRoundBound hθ hδ hδr hθr).comp hneg
  change ContDiff ℝ (⊤ : ℕ∞) (fun y : MorseModel n =>
    c + (1 / 2) * (‖posPart hk y‖ ^ 2 - modelLowerRoundBound ε r δ θ (‖negPart hk y‖ ^ 2)))
  exact (contDiff_const : ContDiff ℝ (⊤ : ℕ∞) (fun _ : MorseModel n => c)).add
    (((contDiff_const : ContDiff ℝ (⊤ : ℕ∞) (fun _ : MorseModel n => (1 / 2 : ℝ))).mul
      (hpos.sub hbound)))

theorem modelCapRoundedLowerFunctionInner_le_c_iff {n k : ℕ} (hk : k ≤ n)
    (c ε r δ θ : ℝ) (hθ : 0 < θ) (hδ : 0 < δ) (hδr : δ < r ^ 2) (hθr : θ < r ^ 2)
    (y : MorseModel n) :
    modelCapRoundedLowerFunctionInner hk c ε r δ θ y ≤ c ↔
      y ∈ modelLowerRoundMap hk ε r δ θ '' (sublevel (morseNormalForm hk c) (c - ε)) := by
  let t : ℝ := ‖negPart hk y‖ ^ 2
  have hscale_pos : 0 < modelRoundScale ε r δ θ t := by
    exact modelRoundScale_pos hδ hθ hδr hθr
  have hscale_ne : modelRoundScale ε r δ θ t ≠ 0 := ne_of_gt hscale_pos
  constructor
  · intro hy
    let z : MorseModel n := recombine hk (negPart hk y)
      ((modelRoundScale ε r δ θ t)⁻¹ • posPart hk y)
    have hround : modelLowerRoundMap hk ε r δ θ z = y := by
      have hneg : negPart hk (modelLowerRoundMap hk ε r δ θ z) = negPart hk y := by
        dsimp [modelLowerRoundMap, z]
        rw [negPart_recombine, negPart_recombine]
      have hpos : posPart hk (modelLowerRoundMap hk ε r δ θ z) = posPart hk y := by
        dsimp [modelLowerRoundMap, z]
        rw [posPart_recombine, negPart_recombine, posPart_recombine]
        change (modelRoundScale ε r δ θ t) • ((modelRoundScale ε r δ θ t)⁻¹ • posPart hk y) = posPart hk y
        rw [smul_smul]
        rw [mul_inv_cancel₀ hscale_ne]
        simp
      rw [← recombine_decompose hk (modelLowerRoundMap hk ε r δ θ z)]
      rw [hneg, hpos]
      exact recombine_decompose hk y
    refine ⟨z, ?_, hround⟩
    change morseNormalForm hk c z ≤ c - ε
    rw [morseNormalForm_split hk c z]
    dsimp [z]
    rw [negPart_recombine, posPart_recombine]
    have hpos' : ‖(modelRoundScale ε r δ θ t)⁻¹ • posPart hk y‖ ^ 2 =
        ((modelRoundScale ε r δ θ t)⁻¹) ^ 2 * ‖posPart hk y‖ ^ 2 := by
      rw [norm_smul]
      rw [Real.norm_eq_abs]
      rw [mul_pow]
      rw [sq_abs]
    have hinner : ‖posPart hk y‖ ^ 2 ≤ modelLowerRoundBound ε r δ θ t := by
      have hy' : c + (1 / 2) *
          (‖posPart hk y‖ ^ 2 - modelLowerRoundBound ε r δ θ (‖negPart hk y‖ ^ 2)) ≤ c := by
        simpa [modelCapRoundedLowerFunctionInner] using hy
      nlinarith
    have hinner' : ((modelRoundScale ε r δ θ t)⁻¹) ^ 2 * ‖posPart hk y‖ ^ 2 ≤
        t - 2 * ε := by
      have hsq : ((modelRoundScale ε r δ θ t)⁻¹) ^ 2 * modelLowerRoundBound ε r δ θ t = t - 2 * ε := by
        dsimp [modelLowerRoundBound]
        have hden : modelRoundScale ε r δ θ t ^ 2 ≠ 0 := pow_ne_zero 2 hscale_ne
        field_simp [hden]
      nlinarith only [hinner, hsq]
    have hz : c + (1 / 2) * (((modelRoundScale ε r δ θ t)⁻¹) ^ 2 * ‖posPart hk y‖ ^ 2 - t) ≤ c - ε := by
      nlinarith only [hinner']
    simpa [hpos', t] using hz
  · intro hy
    rcases hy with ⟨z, hz, hzr⟩
    rw [← hzr]
    dsimp [modelCapRoundedLowerFunctionInner]
    rw [modelLowerRoundMap_posPart, modelLowerRoundMap_negPart]
    rw [norm_smul]
    rw [Real.norm_eq_abs]
    rw [mul_pow, sq_abs]
    have hle : ‖posPart hk z‖ ^ 2 ≤ ‖negPart hk z‖ ^ 2 - 2 * ε := by
      have hsplit := morseNormalForm_split hk c z
      change morseNormalForm hk c z ≤ c - ε at hz
      nlinarith only [hsplit, hz]
    have hmain : modelRoundScale ε r δ θ (‖negPart hk z‖ ^ 2) ^ 2 *
        ‖posPart hk z‖ ^ 2 ≤
        modelLowerRoundBound ε r δ θ (‖negPart hk z‖ ^ 2) := by
      dsimp [modelLowerRoundBound]
      exact mul_le_mul_of_nonneg_left hle (sq_nonneg (modelRoundScale ε r δ θ (‖negPart hk z‖ ^ 2)))
    nlinarith only [hmain]

theorem modelLowerRoundBound_lt_smoothCap {ε r δ θ t : ℝ} (hδ : 0 < δ) (hθ : 0 < θ)
    (hδr : δ < r ^ 2) (ht : 2 * ε < t) (ht0 : t < r ^ 2 + 2 * ε) :
    modelLowerRoundBound ε r δ θ t < smoothCap ε r δ t := by
  dsimp [modelLowerRoundBound]
  have hsc := modelRoundScale_sq_lt_ratio hδ hθ hδr ht ht0
  have hden : 0 < t - 2 * ε := by linarith [ht]
  have hratio : modelRoundRatio ε r δ t * (t - 2 * ε) = smoothCap ε r δ t := by
    dsimp [modelRoundRatio]
    have hne : t - 2 * ε ≠ 0 := ne_of_gt hden
    rw [div_mul_cancel₀ _ hne]
  have hmul : modelRoundScale ε r δ θ t ^ 2 * (t - 2 * ε) <
      modelRoundRatio ε r δ t * (t - 2 * ε) := by
    exact mul_lt_mul_of_pos_right hsc hden
  nlinarith only [hmul, hratio]

theorem modelLowerRoundBound_lt_smoothCap_of_lt {ε r δ θ t : ℝ} (hδ : 0 < δ) (hθ : 0 < θ)
    (hδr : δ < r ^ 2) (ht0 : t < r ^ 2 + 2 * ε) :
    modelLowerRoundBound ε r δ θ t < smoothCap ε r δ t := by
  by_cases ht2 : 2 * ε < t
  · exact modelLowerRoundBound_lt_smoothCap hδ hθ hδr ht2 ht0
  · have htle : t ≤ 2 * ε := le_of_not_gt ht2
    have hbnd : modelLowerRoundBound ε r δ θ t ≤ 0 := by
      dsimp [modelLowerRoundBound]
      exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (by nlinarith only [htle])
    have hsm : 0 < smoothCap ε r δ t := smoothCap_pos hδ hδr
    nlinarith only [hbnd, hsm]

theorem modelRoundCapQ_eq_lowerBound_imp_eq_one {ε r δ θ a b : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hθ : 0 < θ) (hδr : δ < r ^ 2) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (ht : 2 * ε < (2 * ε + r ^ 2 * b) * a)
    (hq : modelRoundCapQ ε r δ θ a b =
      modelLowerRoundBound ε r δ θ ((2 * ε + r ^ 2 * b) * a)) :
    a = 1 := by
  let t : ℝ := (2 * ε + r ^ 2 * b) * a
  by_cases ht0 : t < r ^ 2 + 2 * ε
  · have hlt : modelLowerRoundBound ε r δ θ t < smoothCap ε r δ t :=
      modelLowerRoundBound_lt_smoothCap hδ hθ hδr ht ht0
    have hφ0 : modelRoundCapInterp ε r a b = 0 := by
      have hq' : (1 - modelRoundCapInterp ε r a b) * modelLowerRoundBound ε r δ θ t +
          modelRoundCapInterp ε r a b * smoothCap ε r δ t =
          modelLowerRoundBound ε r δ θ t := by
        simpa [modelRoundCapQ, t] using hq
      have hmul : modelRoundCapInterp ε r a b *
          (smoothCap ε r δ t - modelLowerRoundBound ε r δ θ t) = 0 := by
        nlinarith only [hq']
      have hdiff : smoothCap ε r δ t - modelLowerRoundBound ε r δ θ t ≠ 0 := by linarith [hlt]
      exact (mul_eq_zero.mp hmul).resolve_right hdiff
    have h1 : 0 < r ^ 2 * b + 2 * ε := by nlinarith only [hε, hb0, sq_nonneg r]
    have h2 : 0 ≤ (1 - b) * (r ^ 2 / (r ^ 2 * b + 2 * ε)) := by
      exact mul_nonneg (by nlinarith only [hb1]) (div_nonneg (sq_nonneg r) (le_of_lt h1))
    by_cases ha1' : a = 1
    · exact ha1'
    · have ha : 0 < 1 - a := by
        have ha_lt : a < 1 := lt_of_le_of_ne ha1 ha1'
        linarith
      have hden : (1 - a) + (1 - b) * (r ^ 2 / (r ^ 2 * b + 2 * ε)) ≠ 0 := by
        nlinarith only [ha, h2]
      have hnum : 1 - a = 0 := by
        dsimp [modelRoundCapInterp] at hφ0
        exact (div_eq_zero_iff.mp hφ0).resolve_right hden
      nlinarith only [hnum]
  · have ht0' : r ^ 2 + 2 * ε ≤ t := le_of_not_gt ht0
    have h1 : 0 ≤ 2 * ε + r ^ 2 * b := by nlinarith only [hε, hb0, sq_nonneg r]
    have h2 : 2 * ε + r ^ 2 * b ≤ 2 * ε + r ^ 2 := by nlinarith only [hb1]
    have h3 : (2 * ε + r ^ 2 * b) * a ≤ (2 * ε + r ^ 2) * a :=
      mul_le_mul_of_nonneg_right h2 ha0
    have h5 : 0 ≤ 2 * ε + r ^ 2 := by nlinarith only [hε]
    have h4 : (2 * ε + r ^ 2) * a ≤ 2 * ε + r ^ 2 :=
      mul_le_of_le_one_right h5 ha1
    have hle : t ≤ r ^ 2 + 2 * ε := by
      dsimp [t]
      nlinarith only [h3, h4]
    have heq : t = r ^ 2 + 2 * ε := le_antisymm hle ht0'
    have hden : 2 * ε + r ^ 2 * b ≠ 0 := ne_of_gt (by nlinarith only [hε, hb0, sq_nonneg r])
    have hdiv : (2 * ε + r ^ 2) / (2 * ε + r ^ 2 * b) ≤ a := by
      have hmain : 2 * ε + r ^ 2 ≤ a * (2 * ε + r ^ 2 * b) := by
        dsimp [t] at heq
        nlinarith only [heq]
      exact (div_le_iff₀ (by nlinarith only [hε, hb0, sq_nonneg r])).2 hmain
    have hdiv1 : 1 ≤ (2 * ε + r ^ 2) / (2 * ε + r ^ 2 * b) := by
      rw [one_le_div₀ (by nlinarith only [hε, hb0, sq_nonneg r])]
      exact h2
    have ha_ge : 1 ≤ a := le_trans hdiv1 hdiv
    exact le_antisymm ha1 ha_ge

theorem modelRoundScale_pos_of_ge {ε r δ θ t : ℝ} (hδ : 0 < δ) (hθ : 0 < θ) (hδr : δ < r ^ 2)
    (hθr : θ < r ^ 2) (ht : 2 * ε ≤ t) :
    0 < modelRoundScale ε r δ θ t := by
  by_cases ht0 : 2 * ε < t
  · by_cases ht1 : t ≤ r ^ 2 + 2 * ε
    · have hratio1 : 1 ≤ Real.sqrt (modelRoundRatio ε r δ t) := by
        by_cases ht2 : t < r ^ 2 + 2 * ε
        · have hgt : 1 < modelRoundRatio ε r δ t := modelRoundRatio_gt_one_of_lt hδ ht0 ht2
          have hratio0 : 0 ≤ modelRoundRatio ε r δ t := by nlinarith only [hgt]
          have hsq : 1 < (Real.sqrt (modelRoundRatio ε r δ t)) ^ 2 := by
            rw [Real.sq_sqrt hratio0]
            exact hgt
          have hnon : 0 ≤ Real.sqrt (modelRoundRatio ε r δ t) := Real.sqrt_nonneg _
          nlinarith only [hsq, hnon]
        · have ht2' : r ^ 2 + 2 * ε ≤ t := le_of_not_gt ht2
          have heq : t = r ^ 2 + 2 * ε := le_antisymm ht1 ht2'
          have hcap : smoothCap ε r δ t = t - 2 * ε := by
            subst t
            dsimp [smoothCap]
            ring
          dsimp [modelRoundRatio]
          rw [hcap]
          have hdiv : (t - 2 * ε) / (t - 2 * ε) = 1 := div_self (by
            have hpos : 0 < t - 2 * ε := by linarith [ht0]
            linarith)
          rw [hdiv]
          rw [Real.sqrt_one]
      have hτ0 : 0 ≤ Real.smoothTransition ((t - (r ^ 2 + 2 * ε - θ)) / θ) :=
        Real.smoothTransition.nonneg _
      have hle : 1 - Real.sqrt (modelRoundRatio ε r δ t) ≤ 0 := by nlinarith only [hratio1]
      have hmul : Real.smoothTransition ((t - (r ^ 2 + 2 * ε - θ)) / θ) *
          (1 - Real.sqrt (modelRoundRatio ε r δ t)) ≤ 0 := by
        nlinarith only [hτ0, hle]
      dsimp [modelRoundScale]
      nlinarith only [hmul]
    · have ht1' : r ^ 2 + 2 * ε < t := lt_of_not_ge ht1
      have hτ1 : 1 ≤ (t - (r ^ 2 + 2 * ε - θ)) / θ := by
        have hden : 0 < θ := hθ
        exact (le_div_iff₀ hden).2 (by nlinarith only [ht1'])
      dsimp [modelRoundScale]
      rw [Real.smoothTransition.one_of_one_le hτ1]
      have hden : 0 < t - 2 * ε := by linarith [ht0]
      have hnum : 0 < smoothCap ε r δ t := smoothCap_pos hδ hδr
      have hratio : 0 < smoothCap ε r δ t / (t - 2 * ε) := div_pos hnum hden
      have hsqrt : 0 < Real.sqrt (smoothCap ε r δ t / (t - 2 * ε)) := Real.sqrt_pos.2 hratio
      dsimp [modelRoundRatio]
      nlinarith only [hsqrt]
  · have ht' : t = 2 * ε := le_antisymm (le_of_not_gt ht0) ht
    have hsc : modelRoundScale ε r δ θ (2 * ε) = 1 := by
      dsimp [modelRoundScale]
      have harg : (2 * ε - (r ^ 2 + 2 * ε - θ)) / θ ≤ 0 := by
        have hden : 0 < θ := hθ
        exact (div_le_iff₀ hden).2 (by nlinarith only [hθr])
      rw [Real.smoothTransition.zero_of_nonpos harg]
      simp [modelRoundRatio]
    rw [ht', hsc]
    norm_num

theorem modelLowerRoundMap_injective {n k : ℕ} (hk : k ≤ n) (c ε r δ θ : ℝ)
    (hδ : 0 < δ) (hθ : 0 < θ) (hδr : δ < r ^ 2) (hθr : θ < r ^ 2)
    {y z : MorseModel n} (hy : y ∈ sublevel (morseNormalForm hk c) (c - ε))
    (h : modelLowerRoundMap hk ε r δ θ y = modelLowerRoundMap hk ε r δ θ z) : y = z := by
  have hneg : negPart hk y = negPart hk z := by
    have hneg' := congrArg (negPart hk) h
    simpa [modelLowerRoundMap_negPart] using hneg'
  have hpos : posPart hk y = posPart hk z := by
    have hpos' := congrArg (posPart hk) h
    rw [modelLowerRoundMap_posPart, modelLowerRoundMap_posPart] at hpos'
    have ht : ‖negPart hk y‖ ^ 2 = ‖negPart hk z‖ ^ 2 := by
      exact congrArg (fun v : EuclideanSpace ℝ (Fin k) => ‖v‖ ^ 2) hneg
    have hsc : modelRoundScale ε r δ θ (‖negPart hk y‖ ^ 2) =
        modelRoundScale ε r δ θ (‖negPart hk z‖ ^ 2) := by
      rw [ht]
    have hsc_pos : 0 < modelRoundScale ε r δ θ (‖negPart hk y‖ ^ 2) := by
      have hle : 2 * ε ≤ ‖negPart hk y‖ ^ 2 := by
        have hsplit := morseNormalForm_split hk c y
        change morseNormalForm hk c y ≤ c - ε at hy
        have hpos0 : 0 ≤ ‖posPart hk y‖ ^ 2 := sq_nonneg _
        nlinarith only [hsplit, hy, hpos0]
      exact modelRoundScale_pos_of_ge hδ hθ hδr hθr hle
    have hsmul : (modelRoundScale ε r δ θ (‖negPart hk y‖ ^ 2) •
        posPart hk y : EuclideanSpace ℝ (Fin (n - k))) =
        modelRoundScale ε r δ θ (‖negPart hk z‖ ^ 2) • posPart hk z := hpos'
    rw [← hsc] at hsmul
    exact (smul_right_injective (EuclideanSpace ℝ (Fin (n - k))) (r :=
      modelRoundScale ε r δ θ (‖negPart hk y‖ ^ 2)) (ne_of_gt hsc_pos)) hsmul
  rw [← recombine_decompose hk y, ← recombine_decompose hk z]
  have hpairs : (negPart hk y, posPart hk y) = (negPart hk z, posPart hk z) := by
    apply Prod.ext
    · exact hneg
    · exact hpos
  exact congrArg (fun q : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (n - k)) =>
    recombine hk q.1 q.2) hpairs

noncomputable def modelLowerRoundMapUnround {n k : ℕ} (hk : k ≤ n) (ε r δ θ : ℝ)
    (y : MorseModel n) : MorseModel n :=
  recombine hk (negPart hk y)
    ((modelRoundScale ε r δ θ (‖negPart hk y‖ ^ 2))⁻¹ • posPart hk y)

theorem modelLowerRoundMapUnround_negPart {n k : ℕ} (hk : k ≤ n) (ε r δ θ : ℝ)
    (y : MorseModel n) :
    negPart hk (modelLowerRoundMapUnround hk ε r δ θ y) = negPart hk y := by
  dsimp [modelLowerRoundMapUnround]
  rw [negPart_recombine]

theorem modelLowerRoundMapUnround_posPart {n k : ℕ} (hk : k ≤ n) (ε r δ θ : ℝ)
    (y : MorseModel n) :
    posPart hk (modelLowerRoundMapUnround hk ε r δ θ y) =
      (modelRoundScale ε r δ θ (‖negPart hk y‖ ^ 2))⁻¹ • posPart hk y := by
  dsimp [modelLowerRoundMapUnround]
  rw [posPart_recombine]

theorem contDiff_modelLowerRoundMapUnround {n k : ℕ} (hk : k ≤ n) (ε r δ θ : ℝ)
    (hθ : 0 < θ) (hδ : 0 < δ) (hδr : δ < r ^ 2) (hθr : θ < r ^ 2) :
    ContDiff ℝ (⊤ : ℕ∞) (modelLowerRoundMapUnround hk ε r δ θ) := by
  have hsc : ContDiff ℝ (⊤ : ℕ∞)
      (fun y : MorseModel n => modelRoundScale ε r δ θ (‖negPart hk y‖ ^ 2)) :=
    (contDiff_modelRoundScale hθ hδ hδr hθr).comp (contDiff_negPart_normSq hk)
  have hsc_inv : ContDiff ℝ (⊤ : ℕ∞)
      (fun y : MorseModel n => (modelRoundScale ε r δ θ (‖negPart hk y‖ ^ 2))⁻¹) :=
    hsc.inv (fun y => ne_of_gt (modelRoundScale_pos hδ hθ hδr hθr))
  rw [contDiff_pi]
  intro i
  by_cases hi : i.val < k
  · have hcoord : (fun y : MorseModel n => modelLowerRoundMapUnround hk ε r δ θ y i) =
        fun y : MorseModel n => (negPart hk y) ⟨i.val, hi⟩ := by
      funext y
      have hneq : i = negIdx hk ⟨i.val, hi⟩ := by
        apply Fin.ext
        rfl
      conv_lhs => rw [hneq]
      rw [← recombine_decompose hk (modelLowerRoundMapUnround hk ε r δ θ y)]
      rw [recombine_negPart hk (negPart hk (modelLowerRoundMapUnround hk ε r δ θ y))
        (posPart hk (modelLowerRoundMapUnround hk ε r δ θ y)) ⟨i.val, hi⟩]
      rw [modelLowerRoundMapUnround_negPart]
    rw [hcoord]
    fun_prop
  · have hi' : i.val - k < n - k := by
      omega
    have hcoord : (fun y : MorseModel n => modelLowerRoundMapUnround hk ε r δ θ y i) =
        fun y : MorseModel n =>
          (modelRoundScale ε r δ θ (‖negPart hk y‖ ^ 2))⁻¹ * (posPart hk y) ⟨i.val - k, hi'⟩ := by
      funext y
      have hneq : i = posIdx hk ⟨i.val - k, hi'⟩ := by
        apply Fin.ext
        dsimp [posIdx]
        omega
      conv_lhs => rw [hneq]
      rw [← recombine_decompose hk (modelLowerRoundMapUnround hk ε r δ θ y)]
      rw [recombine_posPart hk (negPart hk (modelLowerRoundMapUnround hk ε r δ θ y))
        (posPart hk (modelLowerRoundMapUnround hk ε r δ θ y)) ⟨i.val - k, hi'⟩]
      rw [modelLowerRoundMapUnround_posPart]
      simp
    rw [hcoord]
    fun_prop

theorem contMDiff_modelLowerRoundMapUnround {n k : ℕ} (hk : k ≤ n) (ε r δ θ : ℝ)
    (hθ : 0 < θ) (hδ : 0 < δ) (hδr : δ < r ^ 2) (hθr : θ < r ^ 2) :
    ContMDiff (modelWithCornersSelf ℝ (MorseModel n)) (modelWithCornersSelf ℝ (MorseModel n)) (⊤ : ℕ∞)
      (modelLowerRoundMapUnround hk ε r δ θ) :=
  contMDiff_iff_contDiff.mpr (contDiff_modelLowerRoundMapUnround hk ε r δ θ hθ hδ hδr hθr)

theorem modelLowerRoundMapUnround_round {n k : ℕ} (hk : k ≤ n) (ε r δ θ : ℝ)
    (hθ : 0 < θ) (hδ : 0 < δ) (hδr : δ < r ^ 2) (hθr : θ < r ^ 2) (z : MorseModel n) :
    modelLowerRoundMapUnround hk ε r δ θ (modelLowerRoundMap hk ε r δ θ z) = z := by
  let t : ℝ := ‖negPart hk z‖ ^ 2
  have hscale_pos : 0 < modelRoundScale ε r δ θ t := modelRoundScale_pos hδ hθ hδr hθr
  have hscale_ne : modelRoundScale ε r δ θ t ≠ 0 := ne_of_gt hscale_pos
  have hneg : negPart hk (modelLowerRoundMapUnround hk ε r δ θ (modelLowerRoundMap hk ε r δ θ z)) =
      negPart hk z := by
    dsimp [modelLowerRoundMapUnround, modelLowerRoundMap]
    rw [negPart_recombine, negPart_recombine]
  have hpos : posPart hk (modelLowerRoundMapUnround hk ε r δ θ (modelLowerRoundMap hk ε r δ θ z)) =
      posPart hk z := by
    dsimp [modelLowerRoundMapUnround, modelLowerRoundMap]
    rw [posPart_recombine, negPart_recombine, posPart_recombine]
    change (modelRoundScale ε r δ θ t)⁻¹ • (modelRoundScale ε r δ θ t • posPart hk z) = posPart hk z
    rw [smul_smul]
    rw [inv_mul_cancel₀ hscale_ne]
    simp
  rw [← recombine_decompose hk (modelLowerRoundMapUnround hk ε r δ θ (modelLowerRoundMap hk ε r δ θ z))]
  rw [hneg, hpos]
  exact recombine_decompose hk z

theorem modelLowerRoundMap_unround {n k : ℕ} (hk : k ≤ n) (c ε r δ θ : ℝ)
    (hθ : 0 < θ) (hδ : 0 < δ) (hδr : δ < r ^ 2) (hθr : θ < r ^ 2) {y : MorseModel n}
    (hy : y ∈ modelLowerRoundMap hk ε r δ θ '' (sublevel (morseNormalForm hk c) (c - ε))) :
    modelLowerRoundMap hk ε r δ θ (modelLowerRoundMapUnround hk ε r δ θ y) = y := by
  rcases hy with ⟨z, hz, hzr⟩
  rw [← hzr]
  rw [modelLowerRoundMapUnround_round hk ε r δ θ hθ hδ hδr hθr z]

theorem modelLowerRoundMapUnround_mem_sublevel {n k : ℕ} (hk : k ≤ n) (c ε r δ θ : ℝ)
    (hθ : 0 < θ) (hδ : 0 < δ) (hδr : δ < r ^ 2) (hθr : θ < r ^ 2) {y : MorseModel n}
    (hy : y ∈ modelLowerRoundMap hk ε r δ θ '' (sublevel (morseNormalForm hk c) (c - ε))) :
    modelLowerRoundMapUnround hk ε r δ θ y ∈ sublevel (morseNormalForm hk c) (c - ε) := by
  let t : ℝ := ‖negPart hk y‖ ^ 2
  have hscale_pos : 0 < modelRoundScale ε r δ θ t := modelRoundScale_pos hδ hθ hδr hθr
  have hscale_ne : modelRoundScale ε r δ θ t ≠ 0 := ne_of_gt hscale_pos
  have hinner : modelCapRoundedLowerFunctionInner hk c ε r δ θ y ≤ c :=
    (modelCapRoundedLowerFunctionInner_le_c_iff hk c ε r δ θ hθ hδ hδr hθr y).mpr hy
  change morseNormalForm hk c (modelLowerRoundMapUnround hk ε r δ θ y) ≤ c - ε
  dsimp [modelLowerRoundMapUnround]
  rw [morseNormalForm_split]
  rw [negPart_recombine, posPart_recombine]
  have hpos' : ‖(modelRoundScale ε r δ θ t)⁻¹ • posPart hk y‖ ^ 2 =
      ((modelRoundScale ε r δ θ t)⁻¹) ^ 2 * ‖posPart hk y‖ ^ 2 := by
    rw [norm_smul]
    rw [Real.norm_eq_abs]
    rw [mul_pow]
    rw [sq_abs]
  have hinner_ineq : ‖posPart hk y‖ ^ 2 ≤ modelLowerRoundBound ε r δ θ t := by
    change c + (1 / 2) * (‖posPart hk y‖ ^ 2 - modelLowerRoundBound ε r δ θ (‖negPart hk y‖ ^ 2)) ≤ c at hinner
    nlinarith
  have hinner' : ((modelRoundScale ε r δ θ t)⁻¹) ^ 2 * ‖posPart hk y‖ ^ 2 ≤
      t - 2 * ε := by
    have hsq : ((modelRoundScale ε r δ θ t)⁻¹) ^ 2 * modelLowerRoundBound ε r δ θ t = t - 2 * ε := by
      dsimp [modelLowerRoundBound]
      have hden : modelRoundScale ε r δ θ t ^ 2 ≠ 0 := pow_ne_zero 2 hscale_ne
      field_simp [hden]
    nlinarith only [hinner_ineq, hsq]
  have hz : c + (1 / 2) * (((modelRoundScale ε r δ θ t)⁻¹) ^ 2 * ‖posPart hk y‖ ^ 2 - t) ≤ c - ε := by
    nlinarith only [hinner']
  simpa [hpos', t] using hz

theorem modelLowerRoundMap_norm_sq_le {n k : ℕ} (hk : k ≤ n) (c ε r δ θ : ℝ)
    (hδ : 0 < δ) (hθ : 0 < θ) (hδr : δ < r ^ 2)
    {y : MorseModel n} (hy : y ∈ sublevel (morseNormalForm hk c) (c - ε)) :
    morseNorm n (modelLowerRoundMap hk ε r δ θ y) ^ 2 ≤
      ‖negPart hk y‖ ^ 2 + smoothCap ε r δ (‖negPart hk y‖ ^ 2) := by
  have hatt : ‖posPart hk (modelLowerRoundMap hk ε r δ θ y)‖ ^ 2 ≤
      smoothCap ε r δ (‖negPart hk (modelLowerRoundMap hk ε r δ θ y)‖ ^ 2) := by
    simpa [modelAttachedRegion] using
      (modelLowerRoundMap_mem_attached hk c ε r δ θ hδ hθ hδr y hy)
  rw [modelLowerRoundMap_negPart] at hatt
  rw [morseNorm_sq_eq_negPart_add_posPart hk (modelLowerRoundMap hk ε r δ θ y)]
  rw [modelLowerRoundMap_negPart]
  nlinarith only [hatt]

theorem modelLowerRoundMapUnround_norm_sq_le {n k : ℕ} (hk : k ≤ n) (c ε r δ θ : ℝ)
    (hθ : 0 < θ) (hδ : 0 < δ) (hδr : δ < r ^ 2) (hθr : θ < r ^ 2) {y : MorseModel n}
    (hy : y ∈ modelLowerRoundMap hk ε r δ θ '' (sublevel (morseNormalForm hk c) (c - ε))) :
    morseNorm n (modelLowerRoundMapUnround hk ε r δ θ y) ^ 2 ≤
      2 * ‖negPart hk y‖ ^ 2 - 2 * ε := by
  have hsub := modelLowerRoundMapUnround_mem_sublevel hk c ε r δ θ hθ hδ hδr hθr hy
  have hneg : negPart hk (modelLowerRoundMapUnround hk ε r δ θ y) = negPart hk y := by
    dsimp [modelLowerRoundMapUnround]
    rw [negPart_recombine]
  rw [morseNorm_sq_eq_negPart_add_posPart hk (modelLowerRoundMapUnround hk ε r δ θ y)]
  rw [hneg]
  have hle : ‖posPart hk (modelLowerRoundMapUnround hk ε r δ θ y)‖ ^ 2 ≤
      ‖negPart hk y‖ ^ 2 - 2 * ε := by
    have hsplit := morseNormalForm_split hk c (modelLowerRoundMapUnround hk ε r δ θ y)
    rw [hneg] at hsplit
    change morseNormalForm hk c (modelLowerRoundMapUnround hk ε r δ θ y) ≤ c - ε at hsub
    nlinarith only [hsplit, hsub]
  nlinarith only [hle]

theorem modelLowerRoundMap_norm_sq_le_of_negPart_le {n k : ℕ} (hk : k ≤ n) (c ε r δ θ : ℝ)
    (hε : 0 ≤ ε) (hδ : 0 < δ) (hθ : 0 < θ) (hδr : δ < r ^ 2) {y : MorseModel n}
    (hy : y ∈ sublevel (morseNormalForm hk c) (c - ε))
    (ht : ‖negPart hk y‖ ^ 2 ≤ r ^ 2 + 2 * ε + δ) :
    morseNorm n (modelLowerRoundMap hk ε r δ θ y) ^ 2 ≤ 2 * (r ^ 2 + 2 * ε + δ) := by
  have hle := modelLowerRoundMap_norm_sq_le hk c ε r δ θ hδ hθ hδr hy
  have hcap : smoothCap ε r δ (‖negPart hk y‖ ^ 2) ≤ r ^ 2 + 2 * ε + δ := by
    have hr : r ^ 2 ≤ r ^ 2 + 2 * ε + δ := by nlinarith only [hε, hδ]
    exact le_trans (smoothCap_le_max hε hδ (t := ‖negPart hk y‖ ^ 2)) (max_le hr ht)
  nlinarith only [hle, hcap, ht]

theorem modelLowerRoundMapUnround_norm_sq_le_of_negPart_le {n k : ℕ} (hk : k ≤ n)
    (c ε r δ θ : ℝ) (hε : 0 ≤ ε) (hθ : 0 < θ) (hδ : 0 < δ) (hδr : δ < r ^ 2)
    (hθr : θ < r ^ 2) {y : MorseModel n}
    (hy : y ∈ modelLowerRoundMap hk ε r δ θ '' (sublevel (morseNormalForm hk c) (c - ε)))
    (ht : ‖negPart hk y‖ ^ 2 ≤ r ^ 2 + 2 * ε + δ) :
    morseNorm n (modelLowerRoundMapUnround hk ε r δ θ y) ^ 2 ≤ 2 * (r ^ 2 + 2 * ε + δ) := by
  have hle := modelLowerRoundMapUnround_norm_sq_le hk c ε r δ θ hθ hδ hδr hθr hy
  nlinarith only [hε, hle, ht]

theorem modelLowerRoundMapUnround_eq_self_of_ge {n k : ℕ} (hk : k ≤ n) (ε r δ θ : ℝ)
    (hθ : 0 < θ) (hδ : 0 < δ) {y : MorseModel n}
    (ht : r ^ 2 + 2 * ε + δ ≤ ‖negPart hk y‖ ^ 2) :
    modelLowerRoundMapUnround hk ε r δ θ y = y := by
  rw [← recombine_decompose hk y]
  dsimp [modelLowerRoundMapUnround]
  rw [negPart_recombine, posPart_recombine]
  rw [modelRoundScale_eq_one_of_ge hθ hδ ht]
  simp

theorem modelLowerRoundMap_morseNorm_le_max {n k : ℕ} (hk : k ≤ n) (c ε r δ θ R₀ : ℝ)
    (hε : 0 ≤ ε) (hδ : 0 < δ) (hθ : 0 < θ) (hδr : δ < r ^ 2) (hR0 : 0 ≤ R₀)
    (hbig : 2 * (r ^ 2 + 2 * ε + δ) ≤ R₀ ^ 2) {y : MorseModel n}
    (hy : y ∈ sublevel (morseNormalForm hk c) (c - ε)) :
    morseNorm n (modelLowerRoundMap hk ε r δ θ y) ≤ max R₀ (morseNorm n y) := by
  by_cases hle : ‖negPart hk y‖ ^ 2 ≤ r ^ 2 + 2 * ε + δ
  · have hnormle := modelLowerRoundMap_norm_sq_le_of_negPart_le hk c ε r δ θ hε hδ hθ hδr hy hle
    have hsq : morseNorm n (modelLowerRoundMap hk ε r δ θ y) ^ 2 ≤ R₀ ^ 2 := by
      nlinarith only [hnormle, hbig]
    have habs := sq_le_sq.mp hsq
    have hnonneg : 0 ≤ morseNorm n (modelLowerRoundMap hk ε r δ θ y) := norm_nonneg _
    rw [abs_of_nonneg hnonneg, abs_of_nonneg hR0] at habs
    exact le_trans habs (le_max_left _ _)
  · have hgt : r ^ 2 + 2 * ε + δ ≤ ‖negPart hk y‖ ^ 2 := le_of_not_ge hle
    have hself := modelLowerRoundMap_eq_self_of_ge hk ε r δ θ hθ hδ y hgt
    rw [hself]
    exact le_max_right _ _

theorem modelLowerRoundMapGlobal_morseNorm_le_max {n k : ℕ} (hk : k ≤ n) (c ε r δ θ η R₀ : ℝ)
    (hε : 0 ≤ ε) (hδ : 0 < δ) (hθ : 0 < θ) (hδr : δ < r ^ 2) (hη : 0 < η) (hR0 : 0 ≤ R₀)
    (hbig : 2 * (r ^ 2 + 2 * ε + δ) ≤ R₀ ^ 2) {y : MorseModel n}
    (hy : y ∈ sublevel (morseNormalForm hk c) (c - ε)) :
    morseNorm n (modelLowerRoundMapGlobal hk c ε r δ θ η y) ≤ max R₀ (morseNorm n y) := by
  rw [modelLowerRoundMapGlobal_eq_modelLowerRoundMap_of_sublevel hk c ε r δ θ η hη hy]
  exact modelLowerRoundMap_morseNorm_le_max hk c ε r δ θ R₀ hε hδ hθ hδr hR0 hbig hy

theorem modelLowerRoundMap_morseNorm_le_max_two_of_near_sublevel {n k : ℕ} (hk : k ≤ n)
    (c ε r δ θ η R₀ : ℝ) (hε : 0 ≤ ε) (hδ : 0 < δ) (hθ : 0 < θ) (hδr : δ < r ^ 2)
    (hη : 0 < η) (hηθ : 2 * η ≤ r ^ 2 - θ) (hR0 : 0 ≤ R₀)
    (hbig : 2 * (r ^ 2 + 2 * ε + δ) ≤ R₀ ^ 2) (y : MorseModel n)
    (hy : morseNormalForm hk c y < c - ε + η) :
    morseNorm n (modelLowerRoundMap hk ε r δ θ y) ≤ max (2 * R₀) (morseNorm n y) := by
  by_cases hneg : r ^ 2 + 2 * ε + δ ≤ ‖negPart hk y‖ ^ 2
  · have hself := modelLowerRoundMap_eq_self_of_ge hk ε r δ θ hθ hδ y hneg
    rw [hself]
    exact le_max_right _ _
  · have hneg_lt : ‖negPart hk y‖ ^ 2 < r ^ 2 + 2 * ε + δ := lt_of_not_ge hneg
    by_cases hsmall : ‖negPart hk y‖ ^ 2 ≤ r ^ 2 + 2 * ε - θ
    · have hscale1 : modelRoundScale ε r δ θ (‖negPart hk y‖ ^ 2) = 1 :=
        modelRoundScale_eq_one_of_le hθ hsmall
      have hself : modelLowerRoundMap hk ε r δ θ y = y := by
        dsimp [modelLowerRoundMap]
        rw [hscale1]
        simp only [one_smul]
        exact recombine_decompose hk y
      rw [hself]
      exact le_max_right _ _
    · have hmid : r ^ 2 + 2 * ε - θ < ‖negPart hk y‖ ^ 2 := lt_of_not_ge hsmall
      have hθr : θ < r ^ 2 := by nlinarith only [hηθ, hη]
      have h2ε : 2 * ε < ‖negPart hk y‖ ^ 2 := by nlinarith only [hmid, hθr]
      have hden_pos : 0 < ‖negPart hk y‖ ^ 2 - 2 * ε := by nlinarith only [h2ε]
      have hden_ge : r ^ 2 - θ ≤ ‖negPart hk y‖ ^ 2 - 2 * ε := by nlinarith only [hmid]
      have hpos_lt : ‖posPart hk y‖ ^ 2 < ‖negPart hk y‖ ^ 2 - 2 * ε + 2 * η := by
        rw [morseNormalForm_split hk c y] at hy
        nlinarith only [hy]
      have hpos_le : ‖posPart hk y‖ ^ 2 ≤ ‖negPart hk y‖ ^ 2 - 2 * ε + 2 * η := le_of_lt hpos_lt
      have hratio2 : modelRoundScale ε r δ θ (‖negPart hk y‖ ^ 2) ^ 2 ≤
          smoothCap ε r δ (‖negPart hk y‖ ^ 2) / (‖negPart hk y‖ ^ 2 - 2 * ε) :=
        modelRoundScale_sq_le_ratio hδ hθ hδr h2ε
      have hηden : 2 * η ≤ ‖negPart hk y‖ ^ 2 - 2 * ε := le_trans hηθ hden_ge
      have hpos_ratio : ‖posPart hk y‖ ^ 2 / (‖negPart hk y‖ ^ 2 - 2 * ε) ≤ 2 := by
        rw [div_le_iff₀ hden_pos]
        nlinarith only [hpos_le, hηden]
      have hcapmul : smoothCap ε r δ (‖negPart hk y‖ ^ 2) * (‖posPart hk y‖ ^ 2 /
          (‖negPart hk y‖ ^ 2 - 2 * ε)) ≤ R₀ ^ 2 := by
        have hcaple : smoothCap ε r δ (‖negPart hk y‖ ^ 2) ≤ r ^ 2 + 2 * ε + δ := by
          have hmax := smoothCap_le_max (ε := ε) (r := r) (δ := δ) (t := ‖negPart hk y‖ ^ 2) hε hδ
          have hmax2 : max (r ^ 2) (‖negPart hk y‖ ^ 2) ≤ r ^ 2 + 2 * ε + δ :=
            max_le (by nlinarith only [hε, hδ]) (le_of_lt hneg_lt)
          exact le_trans hmax hmax2
        have hcapnonneg : 0 ≤ smoothCap ε r δ (‖negPart hk y‖ ^ 2) := smoothCap_nonneg hδ hδr
        have hpos_ratio_nonneg : 0 ≤ ‖posPart hk y‖ ^ 2 / (‖negPart hk y‖ ^ 2 - 2 * ε) :=
          div_nonneg (sq_nonneg _) (le_of_lt hden_pos)
        have hle1 := mul_le_mul_of_nonneg_left hpos_ratio hcapnonneg
        have hle2 := mul_le_mul_of_nonneg_right hcaple hpos_ratio_nonneg
        nlinarith only [hle1, hle2, hbig]
      have hround_pos : ‖modelRoundScale ε r δ θ (‖negPart hk y‖ ^ 2) • posPart hk y‖ ^ 2 ≤ R₀ ^ 2 := by
        rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
        have hle := mul_le_mul_of_nonneg_right hratio2 (sq_nonneg ‖posPart hk y‖)
        have hrew : (smoothCap ε r δ (‖negPart hk y‖ ^ 2) / (‖negPart hk y‖ ^ 2 - 2 * ε)) *
            ‖posPart hk y‖ ^ 2 =
            smoothCap ε r δ (‖negPart hk y‖ ^ 2) * (‖posPart hk y‖ ^ 2 /
              (‖negPart hk y‖ ^ 2 - 2 * ε)) := by
          field_simp [ne_of_gt hden_pos]
        nlinarith only [hle, hrew, hcapmul]
      have hround_norm_sq : morseNorm n (modelLowerRoundMap hk ε r δ θ y) ^ 2 ≤ (2 * R₀) ^ 2 := by
        rw [morseNorm_sq_eq_negPart_add_posPart hk (modelLowerRoundMap hk ε r δ θ y)]
        rw [modelLowerRoundMap_negPart, modelLowerRoundMap_posPart]
        nlinarith only [hround_pos, hneg_lt, hbig]
      have hnon : 0 ≤ morseNorm n (modelLowerRoundMap hk ε r δ θ y) := norm_nonneg _
      have hmaxnon : 0 ≤ 2 * R₀ := by nlinarith only [hR0]
      have habs := sq_le_sq.mp hround_norm_sq
      rw [abs_of_nonneg hnon, abs_of_nonneg hmaxnon] at habs
      exact le_trans habs (le_max_left _ _)

theorem modelLowerRoundMapGlobal_morseNorm_le_max_two {n k : ℕ} (hk : k ≤ n) (c ε r δ θ η R₀ : ℝ)
    (hε : 0 ≤ ε) (hδ : 0 < δ) (hθ : 0 < θ) (hδr : δ < r ^ 2) (hη : 0 < η)
    (hηθ : 2 * η ≤ r ^ 2 - θ) (hR0 : 0 ≤ R₀) (hbig : 2 * (r ^ 2 + 2 * ε + δ) ≤ R₀ ^ 2)
    (y : MorseModel n) :
    morseNorm n (modelLowerRoundMapGlobal hk c ε r δ θ η y) ≤ max (2 * R₀) (morseNorm n y) := by
  by_cases habove : c - ε + η ≤ morseNormalForm hk c y
  · rw [modelLowerRoundMapGlobal_eq_self_of_above hk c ε r δ θ η hη habove]
    exact le_max_right _ _
  · have hbelow : morseNormalForm hk c y < c - ε + η := lt_of_not_ge habove
    have hscale_le : modelLowerRoundScaleGlobal hk c ε r δ θ η y ^ 2 ≤
        max (modelRoundScale ε r δ θ (‖negPart hk y‖ ^ 2) ^ 2) (1 : ℝ) := by
      let a : ℝ := modelRoundScale ε r δ θ (‖negPart hk y‖ ^ 2)
      let s : ℝ := Real.smoothTransition ((morseNormalForm hk c y - (c - ε)) / η)
      dsimp [modelLowerRoundScaleGlobal, a, s]
      have hs0 : 0 ≤ s := Real.smoothTransition.nonneg _
      have hs1 : s ≤ 1 := Real.smoothTransition.le_one _
      have hs10 : 0 ≤ 1 - s := by nlinarith only [hs1]
      have hjensen : (a + s * (1 - a)) ^ 2 ≤ (1 - s) * a ^ 2 + s * (1 : ℝ) ^ 2 := by
        have h : 0 ≤ s * (1 - s) * (a - 1) ^ 2 := by positivity
        nlinarith only [h]
      have hweighted : (1 - s) * a ^ 2 + s * (1 : ℝ) ^ 2 ≤ max (a ^ 2) (1 : ℝ) := by
        rw [one_pow, mul_one]
        have h1 : (1 - s) * a ^ 2 ≤ (1 - s) * max (a ^ 2) (1 : ℝ) :=
          mul_le_mul_of_nonneg_left (le_max_left (a ^ 2) (1 : ℝ)) hs10
        have h2 : s * 1 ≤ s * max (a ^ 2) (1 : ℝ) :=
          mul_le_mul_of_nonneg_left (le_max_right (a ^ 2) (1 : ℝ)) hs0
        nlinarith only [h1, h2]
      exact le_trans hjensen hweighted
    have hround_bound := modelLowerRoundMap_morseNorm_le_max_two_of_near_sublevel hk c ε r δ θ η R₀
      hε hδ hθ hδr hη hηθ hR0 hbig y hbelow
    have hnorm : morseNorm n (modelLowerRoundMapGlobal hk c ε r δ θ η y) ^ 2 ≤
        max (morseNorm n (modelLowerRoundMap hk ε r δ θ y) ^ 2) (morseNorm n y ^ 2) := by
      have hsmul_global : ‖modelLowerRoundScaleGlobal hk c ε r δ θ η y • posPart hk y‖ ^ 2 =
          modelLowerRoundScaleGlobal hk c ε r δ θ η y ^ 2 * ‖posPart hk y‖ ^ 2 := by
        rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      have hsmul_round : ‖modelRoundScale ε r δ θ (‖negPart hk y‖ ^ 2) • posPart hk y‖ ^ 2 =
          modelRoundScale ε r δ θ (‖negPart hk y‖ ^ 2) ^ 2 * ‖posPart hk y‖ ^ 2 := by
        rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      rw [morseNorm_sq_eq_negPart_add_posPart hk (modelLowerRoundMapGlobal hk c ε r δ θ η y)]
      rw [modelLowerRoundMapGlobal_negPart, modelLowerRoundMapGlobal_posPart]
      rw [hsmul_global]
      rw [morseNorm_sq_eq_negPart_add_posPart hk (modelLowerRoundMap hk ε r δ θ y)]
      rw [modelLowerRoundMap_negPart, modelLowerRoundMap_posPart]
      rw [hsmul_round]
      rw [morseNorm_sq_eq_negPart_add_posPart hk y]
      have hpos : 0 ≤ ‖posPart hk y‖ ^ 2 := sq_nonneg _
      by_cases hle : modelRoundScale ε r δ θ (‖negPart hk y‖ ^ 2) ^ 2 ≤ 1
      · have hσ_le : modelLowerRoundScaleGlobal hk c ε r δ θ η y ^ 2 ≤ 1 := by
          simpa [hle] using hscale_le
        have hmul : modelLowerRoundScaleGlobal hk c ε r δ θ η y ^ 2 * ‖posPart hk y‖ ^ 2 ≤
            ‖posPart hk y‖ ^ 2 := by
          simpa [mul_comm, mul_left_comm, mul_assoc] using mul_le_mul_of_nonneg_left hσ_le hpos
        have hmax : ‖negPart hk y‖ ^ 2 + ‖posPart hk y‖ ^ 2 ≤
            max (‖negPart hk y‖ ^ 2 + modelRoundScale ε r δ θ (‖negPart hk y‖ ^ 2) ^ 2 * ‖posPart hk y‖ ^ 2)
              (‖negPart hk y‖ ^ 2 + ‖posPart hk y‖ ^ 2) :=
          le_max_right _ _
        nlinarith only [hmul, hmax]
      · have hge : 1 ≤ modelRoundScale ε r δ θ (‖negPart hk y‖ ^ 2) ^ 2 := le_of_not_ge hle
        have hσ_le : modelLowerRoundScaleGlobal hk c ε r δ θ η y ^ 2 ≤
            modelRoundScale ε r δ θ (‖negPart hk y‖ ^ 2) ^ 2 := by
          simpa [hge] using hscale_le
        have hmul : modelLowerRoundScaleGlobal hk c ε r δ θ η y ^ 2 * ‖posPart hk y‖ ^ 2 ≤
            modelRoundScale ε r δ θ (‖negPart hk y‖ ^ 2) ^ 2 * ‖posPart hk y‖ ^ 2 := by
          simpa [mul_comm, mul_left_comm, mul_assoc] using mul_le_mul_of_nonneg_left hσ_le hpos
        have hmax : ‖negPart hk y‖ ^ 2 + modelRoundScale ε r δ θ (‖negPart hk y‖ ^ 2) ^ 2 * ‖posPart hk y‖ ^ 2 ≤
            max (‖negPart hk y‖ ^ 2 + modelRoundScale ε r δ θ (‖negPart hk y‖ ^ 2) ^ 2 * ‖posPart hk y‖ ^ 2)
              (‖negPart hk y‖ ^ 2 + ‖posPart hk y‖ ^ 2) :=
          le_max_left _ _
        nlinarith only [hmul, hmax]
    have hmax_le : max (morseNorm n (modelLowerRoundMap hk ε r δ θ y) ^ 2) (morseNorm n y ^ 2) ≤
        max (2 * R₀) (morseNorm n y) ^ 2 := by
      have h1 : morseNorm n (modelLowerRoundMap hk ε r δ θ y) ^ 2 ≤ max (2 * R₀) (morseNorm n y) ^ 2 := by
        have hnon : 0 ≤ morseNorm n (modelLowerRoundMap hk ε r δ θ y) := norm_nonneg _
        have hmaxnon : 0 ≤ max (2 * R₀) (morseNorm n y) := by
          exact le_trans (by nlinarith only [hR0]) (le_max_left _ _)
        exact sq_le_sq.mpr (by
          rw [abs_of_nonneg hnon, abs_of_nonneg hmaxnon]
          exact hround_bound)
      have h2 : morseNorm n y ^ 2 ≤ max (2 * R₀) (morseNorm n y) ^ 2 := by
        have hnon : 0 ≤ morseNorm n y := norm_nonneg _
        have hmaxnon : 0 ≤ max (2 * R₀) (morseNorm n y) := by
          exact le_trans (by nlinarith only [hR0]) (le_max_left _ _)
        exact sq_le_sq.mpr (by
          rw [abs_of_nonneg hnon, abs_of_nonneg hmaxnon]
          exact le_max_right _ _)
      exact max_le h1 h2
    have hsq := le_trans hnorm hmax_le
    have habs := sq_le_sq.mp hsq
    have hnon : 0 ≤ morseNorm n (modelLowerRoundMapGlobal hk c ε r δ θ η y) := norm_nonneg _
    have hmaxnon : 0 ≤ max (2 * R₀) (morseNorm n y) := by
      exact le_trans (by nlinarith only [hR0]) (le_max_left _ _)
    rw [abs_of_nonneg hnon, abs_of_nonneg hmaxnon] at habs
    exact habs

theorem modelLowerRoundMapUnround_morseNorm_le_max {n k : ℕ} (hk : k ≤ n) (c ε r δ θ R₀ : ℝ)
    (hε : 0 ≤ ε) (hθ : 0 < θ) (hδ : 0 < δ) (hδr : δ < r ^ 2) (hθr : θ < r ^ 2)
    (hR0 : 0 ≤ R₀) (hbig : 2 * (r ^ 2 + 2 * ε + δ) ≤ R₀ ^ 2) {y : MorseModel n}
    (hy : y ∈ modelLowerRoundMap hk ε r δ θ '' (sublevel (morseNormalForm hk c) (c - ε))) :
    morseNorm n (modelLowerRoundMapUnround hk ε r δ θ y) ≤ max R₀ (morseNorm n y) := by
  by_cases hle : ‖negPart hk y‖ ^ 2 ≤ r ^ 2 + 2 * ε + δ
  · have hnormle := modelLowerRoundMapUnround_norm_sq_le_of_negPart_le hk c ε r δ θ hε hθ hδ hδr hθr hy hle
    have hsq : morseNorm n (modelLowerRoundMapUnround hk ε r δ θ y) ^ 2 ≤ R₀ ^ 2 := by
      nlinarith only [hnormle, hbig]
    have habs := sq_le_sq.mp hsq
    have hnonneg : 0 ≤ morseNorm n (modelLowerRoundMapUnround hk ε r δ θ y) := norm_nonneg _
    rw [abs_of_nonneg hnonneg, abs_of_nonneg hR0] at habs
    exact le_trans habs (le_max_left _ _)
  · have hgt : r ^ 2 + 2 * ε + δ ≤ ‖negPart hk y‖ ^ 2 := le_of_not_ge hle
    have hself := modelLowerRoundMapUnround_eq_self_of_ge hk ε r δ θ hθ hδ hgt
    rw [hself]
    exact le_max_right _ _

theorem modelLowerRoundMap_image_norm_sq_le {n k : ℕ} (hk : k ≤ n) (c ε r δ θ : ℝ)
    (hδ : 0 < δ) (hθ : 0 < θ) (hδr : δ < r ^ 2) {y : MorseModel n}
    (hy : y ∈ modelLowerRoundMap hk ε r δ θ '' (sublevel (morseNormalForm hk c) (c - ε))) :
    morseNorm n y ^ 2 ≤ ‖negPart hk y‖ ^ 2 + smoothCap ε r δ (‖negPart hk y‖ ^ 2) := by
  rcases hy with ⟨z, hz, hzy⟩
  have hle := modelLowerRoundMap_norm_sq_le hk c ε r δ θ hδ hθ hδr hz
  have hneg : negPart hk y = negPart hk z := by
    rw [← hzy]
    exact modelLowerRoundMap_negPart hk ε r δ θ z
  rw [hzy] at hle
  rw [hneg.symm] at hle
  exact hle

theorem modelLowerRoundMap_image_norm_sq_le_of_negPart_le {n k : ℕ} (hk : k ≤ n)
    (c ε r δ θ : ℝ) (hε : 0 ≤ ε) (hδ : 0 < δ) (hθ : 0 < θ) (hδr : δ < r ^ 2) {y : MorseModel n}
    (hy : y ∈ modelLowerRoundMap hk ε r δ θ '' (sublevel (morseNormalForm hk c) (c - ε)))
    (ht : ‖negPart hk y‖ ^ 2 ≤ r ^ 2 + 2 * ε + δ) :
    morseNorm n y ^ 2 ≤ 2 * (r ^ 2 + 2 * ε + δ) := by
  have hle := modelLowerRoundMap_image_norm_sq_le hk c ε r δ θ hδ hθ hδr hy
  have hcap : smoothCap ε r δ (‖negPart hk y‖ ^ 2) ≤ r ^ 2 + 2 * ε + δ := by
    have hr : r ^ 2 ≤ r ^ 2 + 2 * ε + δ := by nlinarith only [hε, hδ]
    exact le_trans (smoothCap_le_max hε hδ (t := ‖negPart hk y‖ ^ 2)) (max_le hr ht)
  nlinarith only [hle, hcap, ht]

theorem modelRoundCapInterp_eq {ε r a b t : ℝ} (hε : 0 < ε) (hr : 0 < r) (ha0 : 0 < a)
    (hb0 : 0 ≤ b) (ht0 : t < r ^ 2 + 2 * ε) (htpos : 0 < t)
    (ht : t = (2 * ε + r ^ 2 * b) * a) :
    modelRoundCapInterp ε r a b = t * (1 - a) / (a * (r ^ 2 + 2 * ε - t)) := by
  have h1 : 0 < r ^ 2 * b + 2 * ε := by nlinarith only [hε, hb0, sq_nonneg r]
  have hta : t / a = 2 * ε + r ^ 2 * b := by
    field_simp [ne_of_gt ha0]
    nlinarith only [ht]
  have h1mb : 1 - b = ((r ^ 2 + 2 * ε) * a - t) / (r ^ 2 * a) := by
    have hrb : r ^ 2 * a * b = t - 2 * ε * a := by
      have hmain : t = 2 * ε * a + r ^ 2 * a * b := by nlinarith only [ht]
      nlinarith only [hmain]
    have hden : r ^ 2 * a ≠ 0 := by
      have hr2 : r ^ 2 ≠ 0 := by
        intro h
        have hsq : r ^ 2 = 0 := h
        nlinarith only [sq_pos_of_pos hr, hsq]
      exact mul_ne_zero hr2 (ne_of_gt ha0)
    rw [eq_div_iff hden]
    ring_nf
    nlinarith only [hrb]
  have hden : (1 - a) + (1 - b) * (r ^ 2 / (r ^ 2 * b + 2 * ε)) =
      a * (r ^ 2 + 2 * ε - t) / t := by
    rw [h1mb]
    have h2 : r ^ 2 * b + 2 * ε = t / a := by nlinarith only [hta]
    rw [h2]
    field_simp [ne_of_gt ha0, ne_of_gt htpos,
      (mul_ne_zero (by
        intro h
        have hsq : r ^ 2 = 0 := h
        nlinarith only [sq_pos_of_pos hr, hsq]) (ne_of_gt ha0))]
    ring
  dsimp [modelRoundCapInterp]
  rw [hden]
  have h8 : a * (r ^ 2 + 2 * ε - t) / t ≠ 0 := by
    have h9 : 0 < a * (r ^ 2 + 2 * ε - t) := by
      have h10 : 0 < r ^ 2 + 2 * ε - t := by nlinarith only [ht0]
      nlinarith only [ha0, h10]
    exact ne_of_gt (div_pos h9 htpos)
  field_simp [ne_of_gt ha0, ne_of_gt htpos, h8]

theorem modelRoundCapInterp_injective_fixed_t {ε r a₁ a₂ b₁ b₂ t : ℝ} (hε : 0 < ε)
    (hr : 0 < r) (ha1₀ : 0 < a₁) (ha2₀ : 0 < a₂) (hb1₀ : 0 ≤ b₁) (hb2₀ : 0 ≤ b₂)
    (ht0 : t < r ^ 2 + 2 * ε) (htpos : 0 < t)
    (ht₁ : t = (2 * ε + r ^ 2 * b₁) * a₁) (ht₂ : t = (2 * ε + r ^ 2 * b₂) * a₂)
    (hφ : modelRoundCapInterp ε r a₁ b₁ = modelRoundCapInterp ε r a₂ b₂) :
    a₁ = a₂ := by
  have hφ1 := modelRoundCapInterp_eq hε hr ha1₀ hb1₀ ht0 htpos ht₁
  have hφ2 := modelRoundCapInterp_eq hε hr ha2₀ hb2₀ ht0 htpos ht₂
  have hD : r ^ 2 + 2 * ε - t ≠ 0 := by
    have hDpos : 0 < r ^ 2 + 2 * ε - t := by nlinarith only [ht0]
    linarith
  have hq : t / (r ^ 2 + 2 * ε - t) ≠ 0 := div_ne_zero (ne_of_gt htpos) hD
  have hmul : t * (1 - a₁) / (a₁ * (r ^ 2 + 2 * ε - t)) =
      t * (1 - a₂) / (a₂ * (r ^ 2 + 2 * ε - t)) := by
    rw [← hφ1, ← hφ2]
    exact hφ
  have hsplit₁ : t * (1 - a₁) / (a₁ * (r ^ 2 + 2 * ε - t)) =
      (1 - a₁) / a₁ * (t / (r ^ 2 + 2 * ε - t)) := by
    field_simp [ne_of_gt ha1₀, hD, ne_of_gt htpos]
  have hsplit₂ : t * (1 - a₂) / (a₂ * (r ^ 2 + 2 * ε - t)) =
      (1 - a₂) / a₂ * (t / (r ^ 2 + 2 * ε - t)) := by
    field_simp [ne_of_gt ha2₀, hD, ne_of_gt htpos]
  have hmul' : (1 - a₁) / a₁ * (t / (r ^ 2 + 2 * ε - t)) =
      (1 - a₂) / a₂ * (t / (r ^ 2 + 2 * ε - t)) := by
    rw [← hsplit₁, ← hsplit₂]
    exact hmul
  have hmain : (1 - a₁) / a₁ = (1 - a₂) / a₂ := by
    exact mul_right_cancel₀ hq hmul'
  have h1 : (1 - a₁) / a₁ = a₁⁻¹ - 1 := by
    field_simp [ne_of_gt ha1₀]
  have h2 : (1 - a₂) / a₂ = a₂⁻¹ - 1 := by
    field_simp [ne_of_gt ha2₀]
  have hrecip : a₁⁻¹ = a₂⁻¹ := by
    have hm : a₁⁻¹ - 1 = a₂⁻¹ - 1 := by
      rw [← h1, ← h2]
      exact hmain
    linarith
  have hinv : (a₁⁻¹)⁻¹ = (a₂⁻¹)⁻¹ := congrArg Inv.inv hrecip
  simpa using hinv

theorem modelRoundCapQ_eq_zero_of_b_eq_zero {ε r δ θ a : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hθ : 0 < θ) (hδr : δ < r ^ 2) (hθr : θ < r ^ 2) (hr : 0 < r) (ha : a ≤ 1) :
    modelRoundCapQ ε r δ θ a 0 = 0 := by
  by_cases ha1 : a = 1
  · have hq' := modelRoundCapQ_eq_lowerBound_of_eq_one (ε := ε) (r := r) (δ := δ) (θ := θ)
      (a := a) (b := 0) ha1
    rw [hq']
    dsimp [modelLowerRoundBound]
    have hsc : modelRoundScale ε r δ θ (2 * ε + r ^ 2 * 0) = 1 := by
      have hle : 2 * ε + r ^ 2 * 0 ≤ r ^ 2 + 2 * ε - θ := by nlinarith only [hθr]
      exact modelRoundScale_eq_one_of_le hθ hle
    rw [hsc]
    ring_nf
  · have hsc : modelRoundScale ε r δ θ (2 * ε * a) = 1 := by
      have hle : 2 * ε * a ≤ r ^ 2 + 2 * ε - θ := by
        nlinarith only [hε, hθr, ha]
      exact modelRoundScale_eq_one_of_le hθ hle
    have hcap : smoothCap ε r δ (2 * ε * a) = r ^ 2 := by
      have hle : 2 * ε * a ≤ r ^ 2 + 2 * ε - δ := by
        nlinarith only [hε, hδr, ha]
      exact smoothCap_lower hδ hle
    have hlt : a < 1 := lt_of_le_of_ne ha ha1
    have h1 : 0 < 1 - a := by linarith [hlt]
    have h2 : 0 < r ^ 2 / (2 * ε) := div_pos (sq_pos_of_pos hr) (by positivity)
    have hsum : 0 < (1 - a) + r ^ 2 / (2 * ε) := by nlinarith only [h1, h2]
    dsimp [modelRoundCapQ, modelLowerRoundBound, modelRoundCapInterp]
    simp only [sub_zero, add_zero, mul_zero, zero_add, one_mul]
    rw [hsc, hcap]
    have hden2 : (1 - a) * (2 * ε) + r ^ 2 ≠ 0 := by
      have hmul : 2 * ε * ((1 - a) + r ^ 2 / (2 * ε)) = (1 - a) * (2 * ε) + r ^ 2 := by
        field_simp [hε.ne']
      have hprod : 0 < 2 * ε * ((1 - a) + r ^ 2 / (2 * ε)) := mul_pos (by positivity) hsum
      have hpos : 0 < (1 - a) * (2 * ε) + r ^ 2 := by
        rwa [hmul] at hprod
      exact ne_of_gt hpos
    field_simp [hden2]
    ring

theorem modelRoundCapQ_eq_cocore {ε r δ θ b : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (hθ : 0 < θ)
    (hδr : δ < r ^ 2) (hθr : θ < r ^ 2) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    modelRoundCapQ ε r δ θ 0 b = r ^ 2 * b := by
  have hsc : modelRoundScale ε r δ θ 0 = 1 := by
    have hle : 0 ≤ r ^ 2 + 2 * ε - θ := by nlinarith only [hε, hθr]
    exact modelRoundScale_eq_one_of_le hθ hle
  have hcap : smoothCap ε r δ 0 = r ^ 2 := by
    have hle : 0 ≤ r ^ 2 + 2 * ε - δ := by nlinarith only [hε, hδr]
    exact smoothCap_lower hδ hle
  have hφ : modelRoundCapInterp ε r 0 b = (r ^ 2 * b + 2 * ε) / (r ^ 2 + 2 * ε) :=
    modelRoundCapInterp_eq_cocore rfl hε hb0 hb1
  dsimp [modelRoundCapQ, modelLowerRoundBound]
  simp only [mul_zero]
  rw [hφ, hsc, hcap]
  field_simp [hε.ne']
  ring

theorem modelRoundCapQ_algebra_low {ε r a b t : ℝ} (hapos : 0 < a)
    (ht0 : t < r ^ 2 + 2 * ε) (ht : t = (2 * ε + r ^ 2 * b) * a) :
    (1 - t * (1 - a) / (a * (r ^ 2 + 2 * ε - t))) * (t - 2 * ε) +
        t * (1 - a) / (a * (r ^ 2 + 2 * ε - t)) * r ^ 2 = r ^ 2 * b := by
  have hden : a * (r ^ 2 + 2 * ε - t) ≠ 0 := by
    have hd1 : 0 < r ^ 2 + 2 * ε - t := by nlinarith only [ht0]
    have hd : 0 < a * (r ^ 2 + 2 * ε - t) := by nlinarith only [hapos, hd1]
    exact ne_of_gt hd
  have hden2 : a * (r ^ 2 + 2 * ε - (2 * ε + r ^ 2 * b) * a) ≠ 0 := by
    rw [ht] at hden
    exact hden
  rw [ht]
  have hD : r ^ 2 + 2 * ε - (2 * ε + r ^ 2 * b) * a ≠ 0 := by
    have hd : 0 < r ^ 2 + 2 * ε - (2 * ε + r ^ 2 * b) * a := by nlinarith only [ht0, ht]
    exact ne_of_gt hd
  field_simp [hden2, hD]
  ring

theorem modelRoundCapQ_nonneg {ε r δ θ a b : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (hθ : 0 < θ)
    (hδr : δ < r ^ 2) (hθr : θ < r ^ 2) (hr : 0 < r) (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    0 ≤ modelRoundCapQ ε r δ θ a b := by
  let t : ℝ := (2 * ε + r ^ 2 * b) * a
  by_cases ht : 2 * ε ≤ t
  · have hb0' : 0 ≤ modelLowerRoundBound ε r δ θ t := by
      dsimp [modelLowerRoundBound]
      exact mul_nonneg (sq_nonneg _) (by nlinarith only [ht])
    have hφ0 : 0 ≤ modelRoundCapInterp ε r a b := modelRoundCapInterp_nonneg hε ha1 hb0 hb1
    have hφ1 : modelRoundCapInterp ε r a b ≤ 1 := modelRoundCapInterp_le_one hε ha1 hb0 hb1
    have hsc : 0 ≤ smoothCap ε r δ t := smoothCap_nonneg hδ hδr
    have hmul : modelRoundCapInterp ε r a b * smoothCap ε r δ t ≥ 0 := by nlinarith only [hφ0, hsc]
    have hq' : 0 ≤ (1 - modelRoundCapInterp ε r a b) * modelLowerRoundBound ε r δ θ t +
        modelRoundCapInterp ε r a b * smoothCap ε r δ t := by
      nlinarith only [hb0', hφ1, hmul]
    dsimp [modelRoundCapQ]
    simpa [t] using hq'
  · have ht' : t < 2 * ε := lt_of_not_ge ht
    by_cases ha : a = 0
    · have hq0 := modelRoundCapQ_eq_cocore hε hδ hθ hδr hθr hb0 hb1
      rw [ha, hq0]
      exact mul_nonneg (sq_nonneg r) hb0
    · have hapos : 0 < a := by
        by_contra h
        have hle : a ≤ 0 := le_of_not_gt h
        exact ha (le_antisymm hle ha0)
      have h1 : 0 < 2 * ε + r ^ 2 * b := by nlinarith only [hε, hb0, sq_nonneg r]
      have htpos : 0 < t := by
        dsimp [t]
        exact mul_pos h1 hapos
      have ht0 : t < r ^ 2 + 2 * ε := by
        dsimp [t]
        nlinarith only [ht']
      have hφ := modelRoundCapInterp_eq hε hr hapos hb0 ht0 htpos (by dsimp [t])
      have hbound : modelLowerRoundBound ε r δ θ t = t - 2 * ε := by
        have hle : t ≤ r ^ 2 + 2 * ε - θ := by nlinarith only [ht', hθr]
        exact modelLowerRoundBound_eq_self_of_le hθ hle
      have hsm : smoothCap ε r δ t = r ^ 2 := by
        have hle : t ≤ r ^ 2 + 2 * ε - δ := by nlinarith only [ht', hδr]
        exact smoothCap_lower hδ hle
      have hq : modelRoundCapQ ε r δ θ a b = r ^ 2 * b := by
        dsimp [modelRoundCapQ]
        rw [hφ, hbound, hsm]
        exact modelRoundCapQ_algebra_low hapos ht0 (by dsimp [t])
      rw [hq]
      exact mul_nonneg (sq_nonneg r) hb0

theorem modelHandleRoundMap_posPart_norm_sq {n k : ℕ} (hk : k ≤ n) (ε r δ θ : ℝ)
    (hε : 0 < ε) (hδ : 0 < δ) (hθ : 0 < θ) (hδr : δ < r ^ 2) (hθr : θ < r ^ 2) (hr : 0 < r)
    (p : StandardHandle k (n - k)) :
    ‖posPart hk (modelHandleRoundMap hk ε r δ θ p)‖ ^ 2 =
      modelRoundCapQ ε r δ θ (‖(p.1 : EuclideanSpace ℝ (Fin k))‖ ^ 2)
        (‖(p.2 : EuclideanSpace ℝ (Fin (n - k)))‖ ^ 2) := by
  rw [modelHandleRoundMap_posPart]
  let a : ℝ := ‖(p.1 : EuclideanSpace ℝ (Fin k))‖ ^ 2
  let b : ℝ := ‖(p.2 : EuclideanSpace ℝ (Fin (n - k)))‖ ^ 2
  have ha0 : 0 ≤ a := by dsimp [a]; exact sq_nonneg _
  have ha1 : a ≤ 1 := by
    dsimp [a]
    nlinarith only [norm_nonneg (p.1 : EuclideanSpace ℝ (Fin k)), p.1.2]
  have hb0 : 0 ≤ b := by dsimp [b]; exact sq_nonneg _
  have hb1 : b ≤ 1 := by
    dsimp [b]
    have hnon : 0 ≤ ‖(p.2 : EuclideanSpace ℝ (Fin (n - k)))‖ := norm_nonneg _
    have hle := sq_le_sq' (by linarith [hnon]) p.2.2
    simpa using hle
  have hq0 : 0 ≤ modelRoundCapQ ε r δ θ a b :=
    modelRoundCapQ_nonneg hε hδ hθ hδr hθr hr ha0 ha1 hb0 hb1
  by_cases hw : (p.2 : EuclideanSpace ℝ (Fin (n - k))) = 0
  · have hzero : ((Real.sqrt (modelRoundCapQ ε r δ θ a b) / ‖(p.2 : EuclideanSpace ℝ (Fin (n - k)))‖) •
        (p.2 : EuclideanSpace ℝ (Fin (n - k))) : EuclideanSpace ℝ (Fin (n - k))) = 0 := by
      rw [hw]
      simp
    rw [hzero]
    have hq0' : modelRoundCapQ ε r δ θ a b = 0 := by
      have hqz := modelRoundCapQ_eq_zero_of_b_eq_zero hε hδ hθ hδr hθr hr ha1
      simpa [a, b, hw] using hqz
    rw [hq0']
    norm_num
  · have hnorm' := norm_smul_div_norm_sq (modelRoundCapQ ε r δ θ a b)
      (p.2 : EuclideanSpace ℝ (Fin (n - k))) hw
    have hsq : (Real.sqrt (modelRoundCapQ ε r δ θ a b)) ^ 2 = modelRoundCapQ ε r δ θ a b :=
      Real.sq_sqrt hq0
    rw [hnorm', hsq]

theorem modelHandleRoundMap_negPart_norm_sq {n k : ℕ} (hk : k ≤ n) (ε r δ θ : ℝ)
    (hε : 0 ≤ ε) (p : StandardHandle k (n - k)) :
    ‖negPart hk (modelHandleRoundMap hk ε r δ θ p)‖ ^ 2 =
      (2 * ε + r ^ 2 * ‖(p.2 : EuclideanSpace ℝ (Fin (n - k)))‖ ^ 2) *
        ‖(p.1 : EuclideanSpace ℝ (Fin k))‖ ^ 2 := by
  rw [modelHandleRoundMap_negPart]
  rw [norm_smul]
  rw [Real.norm_eq_abs]
  rw [abs_of_nonneg (Real.sqrt_nonneg _)]
  rw [mul_pow]
  rw [Real.sq_sqrt (by nlinarith only [hε, sq_nonneg (‖(p.2 : EuclideanSpace ℝ (Fin (n - k)))‖ : ℝ)])]

theorem modelHandleRoundMap_norm_le {n k : ℕ} (hk : k ≤ n) (ε r δ θ : ℝ)
    (hε : 0 < ε) (hδ : 0 < δ) (hθ : 0 < θ) (hδr : δ < r ^ 2) (hθr : θ < r ^ 2) (hr : 0 < r)
    (p : StandardHandle k (n - k)) :
    morseNorm n (modelHandleRoundMap hk ε r δ θ p) ≤ Real.sqrt (2 * ε + 2 * r ^ 2) := by
  apply le_of_sq_le_sq
  · rw [morseNorm_sq_eq_negPart_add_posPart hk]
    rw [modelHandleRoundMap_negPart_norm_sq hk ε r δ θ (le_of_lt hε) p]
    rw [modelHandleRoundMap_posPart_norm_sq hk ε r δ θ hε hδ hθ hδr hθr hr p]
    have hsqrt : (Real.sqrt (2 * ε + 2 * r ^ 2)) ^ 2 = 2 * ε + 2 * r ^ 2 :=
      Real.sq_sqrt (by nlinarith only [hε, sq_nonneg r])
    have ha1 : ‖(p.1 : EuclideanSpace ℝ (Fin k))‖ ^ 2 ≤ 1 := by
      have hnon : 0 ≤ ‖(p.1 : EuclideanSpace ℝ (Fin k))‖ := norm_nonneg _
      have hle : ‖(p.1 : EuclideanSpace ℝ (Fin k))‖ ≤ 1 := p.1.2
      simpa using sq_le_sq' (by linarith [hnon]) hle
    have hb1 : ‖(p.2 : EuclideanSpace ℝ (Fin (n - k)))‖ ^ 2 ≤ 1 := by
      have hnon : 0 ≤ ‖(p.2 : EuclideanSpace ℝ (Fin (n - k)))‖ := norm_nonneg _
      have hle : ‖(p.2 : EuclideanSpace ℝ (Fin (n - k)))‖ ≤ 1 := p.2.2
      simpa using sq_le_sq' (by linarith [hnon]) hle
    have hneg : (2 * ε + r ^ 2 * ‖(p.2 : EuclideanSpace ℝ (Fin (n - k)))‖ ^ 2) *
        ‖(p.1 : EuclideanSpace ℝ (Fin k))‖ ^ 2 ≤ 2 * ε + r ^ 2 := by
      have hb : r ^ 2 * ‖(p.2 : EuclideanSpace ℝ (Fin (n - k)))‖ ^ 2 ≤ r ^ 2 :=
        by simpa using (mul_le_mul_of_nonneg_left hb1 (sq_nonneg r) :
          r ^ 2 * ‖(p.2 : EuclideanSpace ℝ (Fin (n - k)))‖ ^ 2 ≤ r ^ 2 * 1)
      have hB : 2 * ε + r ^ 2 * ‖(p.2 : EuclideanSpace ℝ (Fin (n - k)))‖ ^ 2 ≤ 2 * ε + r ^ 2 := by
        nlinarith only [hb]
      have hB0 : 0 ≤ 2 * ε + r ^ 2 * ‖(p.2 : EuclideanSpace ℝ (Fin (n - k)))‖ ^ 2 := by
        nlinarith only [hε, sq_nonneg (‖(p.2 : EuclideanSpace ℝ (Fin (n - k)))‖ : ℝ)]
      calc
        (2 * ε + r ^ 2 * ‖(p.2 : EuclideanSpace ℝ (Fin (n - k)))‖ ^ 2) *
            ‖(p.1 : EuclideanSpace ℝ (Fin k))‖ ^ 2
            ≤ (2 * ε + r ^ 2 * ‖(p.2 : EuclideanSpace ℝ (Fin (n - k)))‖ ^ 2) * 1 :=
              mul_le_mul_of_nonneg_left ha1 hB0
        _ = 2 * ε + r ^ 2 * ‖(p.2 : EuclideanSpace ℝ (Fin (n - k)))‖ ^ 2 := by ring
        _ ≤ 2 * ε + r ^ 2 := hB
    have hpos : modelRoundCapQ ε r δ θ (‖(p.1 : EuclideanSpace ℝ (Fin k))‖ ^ 2)
        (‖(p.2 : EuclideanSpace ℝ (Fin (n - k)))‖ ^ 2) ≤ r ^ 2 :=
      modelRoundCapQ_le_rSq hε hδ hθ hδr ha1 (sq_nonneg _) hb1
    nlinarith only [hneg, hpos, hsqrt]
  · positivity

theorem modelHandleRoundMap_f_sub {n k : ℕ} (hk : k ≤ n) (c ε r δ θ : ℝ)
    (hε : 0 < ε) (hδ : 0 < δ) (hθ : 0 < θ) (hδr : δ < r ^ 2) (hθr : θ < r ^ 2) (hr : 0 < r)
    (p : StandardHandle k (n - k)) :
    morseNormalForm hk c (modelHandleRoundMap hk ε r δ θ p) - (c - ε) =
      (1 / 2) * (modelRoundCapQ ε r δ θ (‖(p.1 : EuclideanSpace ℝ (Fin k))‖ ^ 2)
          (‖(p.2 : EuclideanSpace ℝ (Fin (n - k)))‖ ^ 2) -
        (2 * ε + r ^ 2 * ‖(p.2 : EuclideanSpace ℝ (Fin (n - k)))‖ ^ 2) *
          ‖(p.1 : EuclideanSpace ℝ (Fin k))‖ ^ 2 + 2 * ε) := by
  rw [morseNormalForm_split hk c (modelHandleRoundMap hk ε r δ θ p)]
  rw [modelHandleRoundMap_posPart_norm_sq hk ε r δ θ hε hδ hθ hδr hθr hr p]
  rw [modelHandleRoundMap_negPart_norm_sq hk ε r δ θ (le_of_lt hε) p]
  ring

theorem modelHandleRoundMap_attachedFunction_eq_c_of_cocore_eq_one {n k : ℕ} (hk : k ≤ n)
    (c ε r δ θ : ℝ) (hε : 0 < ε) (hδ : 0 < δ) (hθ : 0 < θ) (hδr : δ < r ^ 2)
    (hθr : θ < r ^ 2) (hr : 0 < r) (p : StandardHandle k (n - k))
    (hp : ‖(p.2 : EuclideanSpace ℝ (Fin (n - k)))‖ = 1) :
    modelAttachedFunction hk c ε r δ (modelHandleRoundMap hk ε r δ θ p) = c := by
  dsimp [modelAttachedFunction]
  rw [modelHandleRoundMap_posPart_norm_sq hk ε r δ θ hε hδ hθ hδr hθr hr p]
  rw [modelHandleRoundMap_negPart_norm_sq hk ε r δ θ (le_of_lt hε) p]
  let a : ℝ := ‖(p.1 : EuclideanSpace ℝ (Fin k))‖ ^ 2
  let b : ℝ := ‖(p.2 : EuclideanSpace ℝ (Fin (n - k)))‖ ^ 2
  have hb : b = 1 := by
    dsimp [b]
    rw [hp]
    simp
  have hq : modelRoundCapQ ε r δ θ a b = smoothCap ε r δ ((2 * ε + r ^ 2 * b) * a) := by
    by_cases ha : a = 1
    · rw [modelRoundCapQ_eq_lowerBound_of_eq_one (ε := ε) (r := r) (δ := δ) (θ := θ) (a := a) (b := b) ha]
      rw [ha]
      have hlb : modelLowerRoundBound ε r δ θ (2 * ε + r ^ 2) = r ^ 2 := by
        simpa [add_comm] using (modelLowerRoundBound_eq_rSq_of_vertex (ε := ε) (r := r) (δ := δ)
          (θ := θ) hθ (ne_of_gt hr) : modelLowerRoundBound ε r δ θ (r ^ 2 + 2 * ε) = r ^ 2)
      have hsm : smoothCap ε r δ (2 * ε + r ^ 2) = r ^ 2 := by
        simpa [add_comm] using (smoothCap_eq_rSq_of_vertex (ε := ε) (r := r) (δ := δ) :
          smoothCap ε r δ (r ^ 2 + 2 * ε) = r ^ 2)
      simpa [hb, mul_one] using (hlb.trans hsm.symm)
    · have hq' : modelRoundCapQ ε r δ θ a b = smoothCap ε r δ ((2 * ε + r ^ 2) * a) :=
        modelRoundCapQ_eq_smoothCap_of_eq_one (ε := ε) (r := r) (δ := δ) (θ := θ) (a := a) (b := b)
          hb ha
      simpa [hb] using hq'
  rw [hq]
  ring

theorem modelHandleRoundMap_attachedFunction_lt_c_of_cocore_lt_one {n k : ℕ} (hk : k ≤ n)
    (c ε r δ θ : ℝ) (hε : 0 < ε) (hδ : 0 < δ) (hθ : 0 < θ) (hδr : δ < r ^ 2)
    (hθr : θ < r ^ 2) (hr : 0 < r) (p : StandardHandle k (n - k))
    (hp : ‖(p.2 : EuclideanSpace ℝ (Fin (n - k)))‖ < 1) :
    modelAttachedFunction hk c ε r δ (modelHandleRoundMap hk ε r δ θ p) < c := by
  let a : ℝ := ‖(p.1 : EuclideanSpace ℝ (Fin k))‖ ^ 2
  let b : ℝ := ‖(p.2 : EuclideanSpace ℝ (Fin (n - k)))‖ ^ 2
  let t : ℝ := (2 * ε + r ^ 2 * b) * a
  have ha0 : 0 ≤ a := by dsimp [a]; exact sq_nonneg _
  have ha1 : a ≤ 1 := by
    dsimp [a]
    have hnon : 0 ≤ ‖(p.1 : EuclideanSpace ℝ (Fin k))‖ := norm_nonneg _
    have hle := sq_le_sq' (by linarith [hnon]) p.1.2
    simpa using hle
  have hb0 : 0 ≤ b := by dsimp [b]; exact sq_nonneg _
  have hb_lt : b < 1 := by
    dsimp [b]
    have hnon : 0 ≤ ‖(p.2 : EuclideanSpace ℝ (Fin (n - k)))‖ := norm_nonneg _
    have hsq := sq_lt_sq' (by linarith [hnon]) hp
    simpa using hsq
  have ht_le : t ≤ 2 * ε + r ^ 2 * b := by
    dsimp [t]
    have hnonneg : 0 ≤ 2 * ε + r ^ 2 * b := by nlinarith only [hε, hb0, sq_nonneg r]
    nlinarith only [ha1, hnonneg]
  have ht_lt : t < r ^ 2 + 2 * ε := by
    have hr2b : r ^ 2 * b < r ^ 2 := by
      simpa [mul_one] using mul_lt_mul_of_pos_left hb_lt (sq_pos_of_pos hr)
    nlinarith only [ht_le, hr2b]
  have hφ_lt : modelRoundCapInterp ε r a b < 1 := by
    by_cases ha : a = 1
    · rw [modelRoundCapInterp_eq_zero_of_eq_one ha]
      norm_num
    · have ha_lt : a < 1 := lt_of_le_of_ne ha1 ha
      have h1a : 0 < 1 - a := by linarith
      have h1b : 0 < 1 - b := by linarith [hb_lt]
      have hc : 0 < r ^ 2 / (r ^ 2 * b + 2 * ε) :=
        div_pos (sq_pos_of_pos hr) (by nlinarith only [hε, hb0, sq_nonneg r])
      dsimp [modelRoundCapInterp]
      have hden : 0 < (1 - a) + (1 - b) * (r ^ 2 / (r ^ 2 * b + 2 * ε)) :=
        add_pos h1a (mul_pos h1b hc)
      rw [div_lt_one hden]
      nlinarith only [h1b, hc]
  have hgap : modelLowerRoundBound ε r δ θ t < smoothCap ε r δ t :=
    modelLowerRoundBound_lt_smoothCap_of_lt hδ hθ hδr ht_lt
  have hq : modelRoundCapQ ε r δ θ a b < smoothCap ε r δ t := by
    dsimp [modelRoundCapQ]
    have h1φ : 0 < 1 - modelRoundCapInterp ε r a b := by linarith [hφ_lt]
    have hgap' : 0 < smoothCap ε r δ t - modelLowerRoundBound ε r δ θ t := by linarith [hgap]
    have hprod : 0 < (1 - modelRoundCapInterp ε r a b) *
        (smoothCap ε r δ t - modelLowerRoundBound ε r δ θ t) := mul_pos h1φ hgap'
    nlinarith
  dsimp [modelAttachedFunction]
  rw [modelHandleRoundMap_posPart_norm_sq hk ε r δ θ hε hδ hθ hδr hθr hr p]
  rw [modelHandleRoundMap_negPart_norm_sq hk ε r δ θ (le_of_lt hε) p]
  change c + (1 / 2) * (modelRoundCapQ ε r δ θ a b - smoothCap ε r δ t) < c
  nlinarith only [hq]

theorem modelRoundCapQ_eq_r2b_of_t_lt {ε r δ θ a b t : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hθ : 0 < θ) (hδr : δ < r ^ 2) (hθr : θ < r ^ 2) (hr : 0 < r) (hapos : 0 < a)
    (hb0 : 0 ≤ b) (ht0 : t < r ^ 2 + 2 * ε) (htpos : 0 < t)
    (ht : t ≤ 2 * ε) (hteq : t = (2 * ε + r ^ 2 * b) * a) :
    modelRoundCapQ ε r δ θ a b = r ^ 2 * b := by
  have hφ := modelRoundCapInterp_eq hε hr hapos hb0 ht0 htpos hteq
  have hbound : modelLowerRoundBound ε r δ θ t = t - 2 * ε := by
    have hle : t ≤ r ^ 2 + 2 * ε - θ := by nlinarith only [ht, hθr]
    exact modelLowerRoundBound_eq_self_of_le hθ hle
  have hsm : smoothCap ε r δ t = r ^ 2 := by
    have hle : t ≤ r ^ 2 + 2 * ε - δ := by nlinarith only [ht, hδr]
    exact smoothCap_lower hδ hle
  dsimp [modelRoundCapQ]
  rw [hteq] at hbound hsm
  rw [hφ, hbound, hsm]
  rw [hteq]
  have hden2 : a * (r ^ 2 + 2 * ε - (2 * ε + r ^ 2 * b) * a) ≠ 0 := by
    have hd1 : 0 < r ^ 2 + 2 * ε - (2 * ε + r ^ 2 * b) * a := by nlinarith only [ht0, hteq]
    have hd : 0 < a * (r ^ 2 + 2 * ε - (2 * ε + r ^ 2 * b) * a) := by nlinarith only [hapos, hd1]
    exact ne_of_gt hd
  have hD : r ^ 2 + 2 * ε - (2 * ε + r ^ 2 * b) * a ≠ 0 := by
    have hd : 0 < r ^ 2 + 2 * ε - (2 * ε + r ^ 2 * b) * a := by nlinarith only [ht0, hteq]
    exact ne_of_gt hd
  field_simp [hden2, hD]
  ring

theorem modelRoundCapQ_eq_r2b_of_flat {ε r δ θ a b : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hθ : 0 < θ) (hr : 0 < r) (ha1 : a ≤ 1)
    (hb0 : 0 ≤ b) (hb1 : b < 1 - δ / r ^ 2) (hb2 : b < 1 - θ / r ^ 2) :
    modelRoundCapQ ε r δ θ a b = r ^ 2 * b := by
  let t : ℝ := (2 * ε + r ^ 2 * b) * a
  have htδ : t ≤ r ^ 2 + 2 * ε - δ := by
    have h1 : 2 * ε + r ^ 2 * b ≤ 2 * ε + r ^ 2 - δ := by
      have hdiv : b * r ^ 2 < (1 - δ / r ^ 2) * r ^ 2 :=
        mul_lt_mul_of_pos_right hb1 (sq_pos_of_pos hr)
      have hmain : r ^ 2 * b < r ^ 2 - δ := by
        calc
          r ^ 2 * b = b * r ^ 2 := by ring
          _ < (1 - δ / r ^ 2) * r ^ 2 := hdiv
          _ = r ^ 2 - δ := by
            have hr2ne : r ^ 2 ≠ 0 := by
              intro hz
              nlinarith only [sq_pos_of_pos hr, hz]
            field_simp [hr2ne]
      nlinarith only [hmain]
    have h2 : 0 ≤ 2 * ε + r ^ 2 * b := by nlinarith only [hε, hb0, sq_nonneg r]
    nlinarith only [mul_le_of_le_one_right h2 ha1, h1]
  have htθ : t ≤ r ^ 2 + 2 * ε - θ := by
    have h1 : 2 * ε + r ^ 2 * b ≤ 2 * ε + r ^ 2 - θ := by
      have hdiv : b * r ^ 2 < (1 - θ / r ^ 2) * r ^ 2 :=
        mul_lt_mul_of_pos_right hb2 (sq_pos_of_pos hr)
      have hmain : r ^ 2 * b < r ^ 2 - θ := by
        calc
          r ^ 2 * b = b * r ^ 2 := by ring
          _ < (1 - θ / r ^ 2) * r ^ 2 := hdiv
          _ = r ^ 2 - θ := by
            have hr2ne : r ^ 2 ≠ 0 := by
              intro hz
              nlinarith only [sq_pos_of_pos hr, hz]
            field_simp [hr2ne]
      nlinarith only [hmain]
    have h2 : 0 ≤ 2 * ε + r ^ 2 * b := by nlinarith only [hε, hb0, sq_nonneg r]
    nlinarith only [mul_le_of_le_one_right h2 ha1, h1]
  have hbound : modelLowerRoundBound ε r δ θ t = t - 2 * ε :=
    modelLowerRoundBound_eq_self_of_le hθ htθ
  have hsm : smoothCap ε r δ t = r ^ 2 := smoothCap_lower hδ htδ
  have hbden : r ^ 2 * b + 2 * ε ≠ 0 := by
    have hpos : 0 < r ^ 2 * b + 2 * ε := by nlinarith only [hε, hb0, sq_nonneg r]
    exact ne_of_gt hpos
  have hb1' : b < 1 := lt_of_lt_of_le hb1 (by
    have hd : 0 ≤ δ / r ^ 2 := div_nonneg (le_of_lt hδ) (le_of_lt (sq_pos_of_pos hr))
    nlinarith)
  have hD : (1 - a) + (1 - b) * (r ^ 2 / (r ^ 2 * b + 2 * ε)) ≠ 0 := by
    have h₁ : 0 ≤ 1 - a := by linarith [ha1]
    have h₂ : 0 < 1 - b := by linarith [hb1']
    have h₃ : 0 < r ^ 2 / (r ^ 2 * b + 2 * ε) :=
      div_pos (sq_pos_of_pos hr) (by nlinarith only [hε, hb0, sq_nonneg r])
    have hpos : 0 < (1 - a) + (1 - b) * (r ^ 2 / (r ^ 2 * b + 2 * ε)) := by
      nlinarith only [h₁, h₂, h₃]
    exact ne_of_gt hpos
  have hDcl : (1 - a) * (r ^ 2 * b + 2 * ε) + (1 - b) * r ^ 2 ≠ 0 := by
    by_contra hz
    apply hD
    have hmain : (1 - a) + (1 - b) * (r ^ 2 / (r ^ 2 * b + 2 * ε)) =
        ((1 - a) * (r ^ 2 * b + 2 * ε) + (1 - b) * r ^ 2) / (r ^ 2 * b + 2 * ε) := by
      field_simp [hbden]
    rw [hmain, hz]
    simp
  have hDcl' : -(a * r ^ 2 * b) - a * ε * 2 + r ^ 2 + ε * 2 ≠ 0 := by
    have hmain : (1 - a) * (r ^ 2 * b + 2 * ε) + (1 - b) * r ^ 2 =
        -(a * r ^ 2 * b) - a * ε * 2 + r ^ 2 + ε * 2 := by
      ring
    rwa [hmain] at hDcl
  have hφ : modelRoundCapInterp ε r a b =
      (1 - a) * (r ^ 2 * b + 2 * ε) /
        ((1 - a) * (r ^ 2 * b + 2 * ε) + (1 - b) * r ^ 2) := by
    dsimp [modelRoundCapInterp]
    field_simp [hbden, hD]
  let N : ℝ := (1 - a) * (r ^ 2 * b + 2 * ε)
  let Dcl : ℝ := N + (1 - b) * r ^ 2
  have hφ' : modelRoundCapInterp ε r a b = N / Dcl := by
    dsimp [N, Dcl]
    exact hφ
  have hDcl'' : Dcl ≠ 0 := by
    dsimp [Dcl]
    exact hDcl
  have hφD : modelRoundCapInterp ε r a b * Dcl = N := by
    rw [hφ']
    exact div_mul_cancel₀ (b := Dcl) N hDcl''
  have hq : (1 - modelRoundCapInterp ε r a b) * (t - 2 * ε) +
        modelRoundCapInterp ε r a b * r ^ 2 = r ^ 2 * b := by
    apply (mul_right_cancel₀ hDcl'')
    have hmain : ((1 - modelRoundCapInterp ε r a b) * (t - 2 * ε) +
          modelRoundCapInterp ε r a b * r ^ 2) * Dcl = r ^ 2 * b * Dcl := by
      calc
        ((1 - modelRoundCapInterp ε r a b) * (t - 2 * ε) +
            modelRoundCapInterp ε r a b * r ^ 2) * Dcl =
            (t - 2 * ε) * Dcl -
              (t - 2 * ε) * (modelRoundCapInterp ε r a b * Dcl) +
                r ^ 2 * (modelRoundCapInterp ε r a b * Dcl) := by
          ring
        _ = (t - 2 * ε) * Dcl - (t - 2 * ε) * N + r ^ 2 * N := by rw [hφD]
        _ = r ^ 2 * b * Dcl := by
          dsimp [t, N, Dcl]
          ring
    exact hmain
  dsimp [modelRoundCapQ]
  rw [hbound, hsm]
  change (1 - modelRoundCapInterp ε r a b) * (t - 2 * ε) +
      modelRoundCapInterp ε r a b * r ^ 2 = r ^ 2 * b
  exact hq

theorem modelRoundCapQ_pos_of_b_pos {ε r δ θ a b : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (hθ : 0 < θ)
    (hδr : δ < r ^ 2) (hθr : θ < r ^ 2) (hr : 0 < r) (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (hb : 0 < b) :
    0 < modelRoundCapQ ε r δ θ a b := by
  let t : ℝ := (2 * ε + r ^ 2 * b) * a
  by_cases ht : 2 * ε ≤ t
  · by_cases ht' : t = 2 * ε
    · have ha_lt : a < 1 := by
        have hmain : (2 * ε + r ^ 2 * b) * a = 2 * ε := by simpa [t] using ht'
        have h1 : 0 < 2 * ε + r ^ 2 * b := by nlinarith only [hε, hb0, sq_nonneg r]
        have h2 : a = 2 * ε / (2 * ε + r ^ 2 * b) := by
          have h3 : (2 * ε + r ^ 2 * b) * (2 * ε / (2 * ε + r ^ 2 * b)) = 2 * ε :=
            mul_div_cancel₀ _ (ne_of_gt h1)
          nlinarith only [h1, hmain, h3]
        have hden : 2 * ε < 2 * ε + r ^ 2 * b := by
          nlinarith only [mul_pos (sq_pos_of_pos hr) hb]
        have h4 : 2 * ε / (2 * ε + r ^ 2 * b) < 1 := by
          rw [div_lt_one₀ (by nlinarith only [hε, hb0, sq_nonneg r] : 0 < 2 * ε + r ^ 2 * b)]
          exact hden
        rw [h2]
        exact h4
      have hφ_pos : 0 < modelRoundCapInterp ε r a b := by
        have hpos : 0 < 1 - a := by nlinarith only [ha_lt]
        dsimp [modelRoundCapInterp]
        have h1 : 0 < r ^ 2 * b + 2 * ε := by nlinarith only [hε, hb0, sq_nonneg r]
        have h2 : 0 ≤ (1 - b) * (r ^ 2 / (r ^ 2 * b + 2 * ε)) := by
          exact mul_nonneg (by nlinarith only [hb1]) (div_nonneg (sq_nonneg r) (le_of_lt h1))
        have hden : 0 < (1 - a) + (1 - b) * (r ^ 2 / (r ^ 2 * b + 2 * ε)) := by
          nlinarith only [hpos, h2]
        exact div_pos hpos hden
      have hsc : 0 < smoothCap ε r δ t := smoothCap_pos hδ hδr
      have hbnd : modelLowerRoundBound ε r δ θ t = 0 := by
        have hsc_eq : modelRoundScale ε r δ θ t = 1 := by
          have hle : t ≤ r ^ 2 + 2 * ε - θ := by nlinarith only [ht', hθr]
          exact modelRoundScale_eq_one_of_le hθ hle
        dsimp [modelLowerRoundBound]
        rw [hsc_eq, ht']
        ring
      dsimp [modelRoundCapQ]
      rw [hbnd]
      have hφ0 : 0 ≤ modelRoundCapInterp ε r a b := le_of_lt hφ_pos
      nlinarith only [mul_pos hφ_pos hsc]
    · have ht2 : 2 * ε < t := lt_of_le_of_ne ht (by
        intro h
        exact ht' h.symm)
      have hbnd_pos : 0 < modelLowerRoundBound ε r δ θ t := by
        have hsc_pos : 0 < modelRoundScale ε r δ θ t := modelRoundScale_pos_of_ge hδ hθ hδr hθr ht
        dsimp [modelLowerRoundBound]
        exact mul_pos (sq_pos_of_pos hsc_pos) (by nlinarith only [ht2])
      have hge : modelLowerRoundBound ε r δ θ t ≤ modelRoundCapQ ε r δ θ a b :=
        modelRoundCapQ_ge_lowerBound hε hδ hθ hδr ha1 hb0 hb1 ht2
      exact lt_of_lt_of_le hbnd_pos hge
  · have ht_lt : t < 2 * ε := lt_of_not_ge ht
    by_cases ha0' : a = 0
    · have hq0 := modelRoundCapQ_eq_cocore hε hδ hθ hδr hθr hb0 hb1
      rw [ha0', hq0]
      exact mul_pos (sq_pos_of_pos hr) hb
    · have ha_pos : 0 < a := by
        by_contra hzero
        have hle : a ≤ 0 := le_of_not_gt hzero
        have : a = 0 := le_antisymm hle ha0
        exact ha0' this
      have ht0 : t < r ^ 2 + 2 * ε := by
        nlinarith only [ht_lt, hr]
      have htpos : 0 < t := by
        have h1 : 0 < 2 * ε + r ^ 2 * b := by nlinarith only [hε, hb0, sq_nonneg r]
        dsimp [t]
        exact mul_pos h1 ha_pos
      have hq := modelRoundCapQ_eq_r2b_of_t_lt hε hδ hθ hδr hθr hr ha_pos hb0 ht0 htpos
        (le_of_lt ht_lt) (by dsimp [t])
      rw [hq]
      exact mul_pos (sq_pos_of_pos hr) hb

theorem modelRoundCapQ_ge_lowerBound_of_ge {ε r δ θ a b : ℝ} (hε : 0 < ε)
    (hδ : 0 < δ) (hθ : 0 < θ) (hδr : δ < r ^ 2) (hθr : θ < r ^ 2) (hr : 0 < r)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (ht : 2 * ε ≤ (2 * ε + r ^ 2 * b) * a) :
    modelLowerRoundBound ε r δ θ ((2 * ε + r ^ 2 * b) * a) ≤ modelRoundCapQ ε r δ θ a b := by
  let t : ℝ := (2 * ε + r ^ 2 * b) * a
  by_cases ht2 : 2 * ε < t
  · exact modelRoundCapQ_ge_lowerBound hε hδ hθ hδr ha1 hb0 hb1 ht2
  · have hteq : t = 2 * ε := le_antisymm (le_of_not_gt ht2) ht
    have hL : modelLowerRoundBound ε r δ θ t = 0 := by
      have hsc : modelRoundScale ε r δ θ t = 1 := by
        have hle : t ≤ r ^ 2 + 2 * ε - θ := by nlinarith only [hteq, hθr]
        exact modelRoundScale_eq_one_of_le hθ hle
      dsimp [modelLowerRoundBound]
      rw [hsc, hteq]
      ring
    have hq : 0 ≤ modelRoundCapQ ε r δ θ a b :=
      modelRoundCapQ_nonneg hε hδ hθ hδr hθr hr ha0 ha1 hb0 hb1
    rwa [hL]

theorem modelRoundCapQ_eq_lowerBound_imp_eq_one_of_ge {ε r δ θ a b : ℝ} (hε : 0 < ε)
    (hδ : 0 < δ) (hθ : 0 < θ) (hδr : δ < r ^ 2) (hθr : θ < r ^ 2) (hr : 0 < r)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (ht : 2 * ε ≤ (2 * ε + r ^ 2 * b) * a)
    (hq : modelRoundCapQ ε r δ θ a b =
      modelLowerRoundBound ε r δ θ ((2 * ε + r ^ 2 * b) * a)) :
    a = 1 := by
  let t : ℝ := (2 * ε + r ^ 2 * b) * a
  by_cases ht2 : 2 * ε < t
  · exact modelRoundCapQ_eq_lowerBound_imp_eq_one hε hδ hθ hδr ha0 ha1 hb0 hb1 ht2 hq
  · have hteq : t = 2 * ε := le_antisymm (le_of_not_gt ht2) ht
    have hL : modelLowerRoundBound ε r δ θ t = 0 := by
      have hsc : modelRoundScale ε r δ θ t = 1 := by
        have hle : t ≤ r ^ 2 + 2 * ε - θ := by nlinarith only [hteq, hθr]
        exact modelRoundScale_eq_one_of_le hθ hle
      dsimp [modelLowerRoundBound]
      rw [hsc, hteq]
      ring
    have hq0 : modelRoundCapQ ε r δ θ a b = 0 := by
      rw [hq, hL]
    by_cases ha : a = 1
    · exact ha
    · have ha_lt : a < 1 := lt_of_le_of_ne ha1 ha
      by_cases hb0' : b = 0
      · have ht' : t = 2 * ε * a := by
          dsimp [t]
          rw [hb0']
          ring
        have hmain : 2 * ε * a = 2 * ε := by
          have h1 : (2 * ε + r ^ 2 * b) * a = 2 * ε := by
            simpa [t] using hteq
          rw [hb0'] at h1
          simpa using h1
        nlinarith only [hε, ha_lt, hmain]
      · have hb_pos : 0 < b := lt_of_le_of_ne hb0 (Ne.symm hb0')
        have hqpos : 0 < modelRoundCapQ ε r δ θ a b :=
          modelRoundCapQ_pos_of_b_pos hε hδ hθ hδr hθr hr ha0 ha1 hb0 hb1 hb_pos
        nlinarith only [hq0, hqpos]

theorem modelHandleRoundMap_mem_lowerRound_iff {n k : ℕ} (hk : k ≤ n)
    (c ε r δ θ : ℝ) (hε : 0 < ε) (hδ : 0 < δ) (hθ : 0 < θ)
    (hδr : δ < r ^ 2) (hθr : θ < r ^ 2) (hr : 0 < r) (p : StandardHandle k (n - k)) :
    modelHandleRoundMap hk ε r δ θ p ∈
        modelLowerRoundMap hk ε r δ θ '' (sublevel (morseNormalForm hk c) (c - ε)) ↔
      ‖(p.1 : EuclideanSpace ℝ (Fin k))‖ = 1 := by
  let a : ℝ := ‖(p.1 : EuclideanSpace ℝ (Fin k))‖ ^ 2
  let b : ℝ := ‖(p.2 : EuclideanSpace ℝ (Fin (n - k)))‖ ^ 2
  let t : ℝ := (2 * ε + r ^ 2 * b) * a
  have ha0 : 0 ≤ a := by dsimp [a]; exact sq_nonneg _
  have ha1 : a ≤ 1 := by
    dsimp [a]
    have hnon : 0 ≤ ‖(p.1 : EuclideanSpace ℝ (Fin k))‖ := norm_nonneg _
    have hle := sq_le_sq' (by linarith [hnon]) p.1.2
    simpa using hle
  have hb0 : 0 ≤ b := by dsimp [b]; exact sq_nonneg _
  have hb1 : b ≤ 1 := by
    dsimp [b]
    have hnon : 0 ≤ ‖(p.2 : EuclideanSpace ℝ (Fin (n - k)))‖ := norm_nonneg _
    have hle := sq_le_sq' (by linarith [hnon]) p.2.2
    simpa using hle
  constructor
  · intro hy
    have hinner : modelCapRoundedLowerFunctionInner hk c ε r δ θ
        (modelHandleRoundMap hk ε r δ θ p) ≤ c :=
      (modelCapRoundedLowerFunctionInner_le_c_iff hk c ε r δ θ hθ hδ hδr hθr
        (modelHandleRoundMap hk ε r δ θ p)).mpr hy
    have hinner' : c + (1 / 2) *
        (modelRoundCapQ ε r δ θ a b - modelLowerRoundBound ε r δ θ t) ≤ c := by
      have hpos := modelHandleRoundMap_posPart_norm_sq hk ε r δ θ hε hδ hθ hδr hθr hr p
      have hneg := modelHandleRoundMap_negPart_norm_sq hk ε r δ θ (le_of_lt hε) p
      simpa [modelCapRoundedLowerFunctionInner, a, b, t, hpos, hneg] using hinner
    have hq_le : modelRoundCapQ ε r δ θ a b ≤ modelLowerRoundBound ε r δ θ t := by
      nlinarith
    have ht : 2 * ε ≤ t := by
      have hq_nonneg : 0 ≤ modelRoundCapQ ε r δ θ a b :=
        modelRoundCapQ_nonneg hε hδ hθ hδr hθr hr ha0 ha1 hb0 hb1
      have hL_nonneg : 0 ≤ modelLowerRoundBound ε r δ θ t := by nlinarith only [hq_le, hq_nonneg]
      have hsc_pos : 0 < modelRoundScale ε r δ θ t := modelRoundScale_pos hδ hθ hδr hθr
      have hsc_sq_pos : 0 < modelRoundScale ε r δ θ t ^ 2 := sq_pos_of_pos hsc_pos
      have hLprod : 0 ≤ modelRoundScale ε r δ θ t ^ 2 * (t - 2 * ε) := by
        simpa [modelLowerRoundBound] using hL_nonneg
      have hsub_nonneg : 0 ≤ t - 2 * ε := nonneg_of_mul_nonneg_right hLprod hsc_sq_pos
      nlinarith
    have hq_ge : modelLowerRoundBound ε r δ θ t ≤ modelRoundCapQ ε r δ θ a b :=
      modelRoundCapQ_ge_lowerBound_of_ge hε hδ hθ hδr hθr hr ha0 ha1 hb0 hb1 ht
    have hq_eq : modelRoundCapQ ε r δ θ a b = modelLowerRoundBound ε r δ θ t :=
      le_antisymm hq_le hq_ge
    have haeq : a = 1 :=
      modelRoundCapQ_eq_lowerBound_imp_eq_one_of_ge hε hδ hθ hδr hθr hr ha0 ha1 hb0 hb1 ht hq_eq
    have hsq : ‖(p.1 : EuclideanSpace ℝ (Fin k))‖ ^ 2 = 1 := by simpa [a] using haeq
    have hsqor : ‖(p.1 : EuclideanSpace ℝ (Fin k))‖ = 1 ∨
        ‖(p.1 : EuclideanSpace ℝ (Fin k))‖ = -1 := sq_eq_one_iff.mp hsq
    rcases hsqor with h | h
    · exact h
    · linarith [norm_nonneg (p.1 : EuclideanSpace ℝ (Fin k))]
  · intro hp
    rw [modelHandleRoundMap_attaching_eq_lower hk ε r δ θ hε hδ hθ hδr hr p hp]
    refine ⟨modelHandleMap hk ε r p, ?_, rfl⟩
    exact le_of_eq ((modelHandleMap_f_eq_lower_iff hk c ε r hε p).2 hp)

theorem lowerRound_union_handleRound_subset_modelAttachedRegion {n k : ℕ} (hk : k ≤ n)
    (c ε r δ θ : ℝ) (hε : 0 < ε) (hδ : 0 < δ) (hθ : 0 < θ) (hδr : δ < r ^ 2) :
    modelLowerRoundMap hk ε r δ θ '' (sublevel (morseNormalForm hk c) (c - ε)) ∪
        Set.range (modelHandleRoundMap hk ε r δ θ) ⊆ modelAttachedRegion hk ε r δ := by
  intro y hy
  rcases hy with hy | hy
  · rcases hy with ⟨z, hz, hzy⟩
    rw [← hzy]
    exact modelLowerRoundMap_mem_attached hk c ε r δ θ hδ hθ hδr z hz
  · rcases hy with ⟨p, hpy⟩
    rw [← hpy]
    exact modelHandleRoundMap_mem_attached hk ε r δ θ hε hδ hθ hδr p

theorem modelAttachedRegion_mem_handleRound_of_negPart_gt {n k : ℕ} (hk : k ≤ n)
    (ε r δ θ : ℝ) (hε : 0 < ε) (hδ : 0 < δ) (hθ : 0 < θ) (hδr : δ < r ^ 2)
    (hr : 0 < r) {y : MorseModel n} (hy : y ∈ modelAttachedRegion hk ε r δ)
    (hq_gt : modelLowerRoundBound ε r δ θ (‖negPart hk y‖ ^ 2) < ‖posPart hk y‖ ^ 2)
    (ht2 : 2 * ε < ‖negPart hk y‖ ^ 2) :
    y ∈ Set.range (modelHandleRoundMap hk ε r δ θ) := by
  let t : ℝ := ‖negPart hk y‖ ^ 2
  let q : ℝ := ‖posPart hk y‖ ^ 2
  let D : ℝ := r ^ 2 + 2 * ε - t
  have hq_le : q ≤ smoothCap ε r δ t := by
    simpa [modelAttachedRegion, t, q] using hy
  have ht_lt : t < r ^ 2 + 2 * ε := by
    by_contra h
    have hge : r ^ 2 + 2 * ε ≤ t := le_of_not_gt h
    have hB : modelLowerRoundBound ε r δ θ t = smoothCap ε r δ t :=
      modelLowerRoundBound_eq_smoothCap_of_ge hδ hθ hδr hge
    have hbad : q ≤ modelLowerRoundBound ε r δ θ t := by
      rw [hB]
      exact hq_le
    nlinarith only [hq_gt, hbad]
  have hDpos : 0 < D := by
    dsimp [D]
    nlinarith only [ht_lt]
  have hgap_pos : 0 < smoothCap ε r δ t - modelLowerRoundBound ε r δ θ t := by
    nlinarith only [hq_gt, hq_le]
  let φ : ℝ := (q - modelLowerRoundBound ε r δ θ t) / (smoothCap ε r δ t - modelLowerRoundBound ε r δ θ t)
  have hφ0 : 0 ≤ φ := by
    dsimp [φ]
    exact div_nonneg (by nlinarith only [hq_gt]) (le_of_lt hgap_pos)
  have hφ1 : φ ≤ 1 := by
    dsimp [φ]
    rw [div_le_iff₀ hgap_pos]
    nlinarith only [hq_le]
  have hφ_pos : 0 < φ := by
    dsimp [φ]
    exact div_pos (by nlinarith only [hq_gt]) hgap_pos
  have htpos : 0 < t := by nlinarith only [ht2, hε]
  let a : ℝ := t / (t + φ * D)
  let b : ℝ := (t / a - 2 * ε) / r ^ 2
  have hparams := modelRoundCapInverse_params (hε := hε) (hr := hr) (htpos := htpos) (htr := ht_lt)
    (hφ0 := hφ0) (hφ1 := hφ1) (hphiD := by nlinarith only [ht2, hφ0, hDpos]) (ha := by
      rfl) (hb := by
      rfl)
  have ht_eq : (2 * ε + r ^ 2 * b) * a = t := hparams.1
  have ha0 : 0 < a := hparams.2.2.1
  have ha1 : a ≤ 1 := hparams.2.2.2.1
  have hb0 : 0 ≤ b := hparams.2.2.2.2.1
  have hb1 : b ≤ 1 := hparams.2.2.2.2.2
  have hrec : t / a = t + φ * D := by
    have ha' : a = t / (t + φ * D) := by
      rfl
    rw [ha']
    rw [div_div_eq_mul_div]
    rw [mul_div_right_comm]
    rw [div_self (ne_of_gt htpos)]
    rw [one_mul]
  have hb_pos : 0 < b := by
    dsimp [b]
    have hnum : 0 < t / a - 2 * ε := by
      nlinarith only [hrec, hφ_pos, hDpos, ht2]
    exact div_pos hnum (sq_pos_of_pos hr)
  have hqpos : 0 < q := by
    have hB_nonneg : 0 ≤ modelLowerRoundBound ε r δ θ t := by
      dsimp [modelLowerRoundBound]
      exact mul_nonneg (sq_nonneg _) (by nlinarith only [ht2])
    nlinarith only [hq_gt, hB_nonneg]
  have hcpos : 0 < 2 * ε + r ^ 2 * b := by nlinarith only [hε, hb0, sq_nonneg r]
  have hinterp : modelRoundCapInterp ε r a b = φ := by
    have hieq := modelRoundCapInterp_eq hε hr ha0 hb0 ht_lt htpos ht_eq.symm
    rw [hieq]
    simpa [D] using hparams.2.1
  have hq_eq : modelRoundCapQ ε r δ θ a b = q := by
    dsimp [modelRoundCapQ]
    rw [show modelLowerRoundBound ε r δ θ ((2 * ε + r ^ 2 * b) * a) =
        modelLowerRoundBound ε r δ θ t by rw [ht_eq]]
    rw [show smoothCap ε r δ ((2 * ε + r ^ 2 * b) * a) = smoothCap ε r δ t by rw [ht_eq]]
    rw [hinterp]
    dsimp [φ]
    field_simp [ne_of_gt hgap_pos]
    ring
  let sx : ℝ := Real.sqrt (2 * ε + r ^ 2 * b)
  let sq : ℝ := Real.sqrt q
  let sb : ℝ := Real.sqrt b
  have hsx_pos : 0 < sx := by dsimp [sx]; exact Real.sqrt_pos.2 hcpos
  have hsq_pos : 0 < sq := by dsimp [sq]; exact Real.sqrt_pos.2 hqpos
  have hsb_pos : 0 < sb := by dsimp [sb]; exact Real.sqrt_pos.2 hb_pos
  let u : EuclideanSpace ℝ (Fin k) := sx⁻¹ • negPart hk y
  let w : EuclideanSpace ℝ (Fin (n - k)) := (sb / sq) • posPart hk y
  have hsq_u : ‖u‖ ^ 2 = a := by
    dsimp [u, sx]
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    rw [show ‖negPart hk y‖ ^ 2 = t by dsimp [t]]
    rw [← ht_eq]
    rw [show (Real.sqrt (2 * ε + r ^ 2 * b))⁻¹ ^ 2 = (2 * ε + r ^ 2 * b)⁻¹ by
      rw [inv_pow]
      rw [Real.sq_sqrt (le_of_lt hcpos)]]
    rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hcpos), one_mul]
  have hunorm_le : ‖u‖ ≤ 1 := by
    have hs : ‖u‖ ^ 2 ≤ 1 ^ 2 := by
      rw [hsq_u]
      rw [one_pow]
      exact ha1
    have habs := sq_le_sq.mp hs
    rwa [abs_of_nonneg (norm_nonneg u), abs_of_nonneg (by norm_num : 0 ≤ (1 : ℝ))] at habs
  have hwnorm_sq : ‖w‖ ^ 2 = b := by
    dsimp [w, sb, sq]
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    rw [show ‖posPart hk y‖ ^ 2 = q by dsimp [q]]
    rw [div_pow]
    rw [show Real.sqrt b ^ 2 = b by exact Real.sq_sqrt hb0]
    rw [show Real.sqrt q ^ 2 = q by exact Real.sq_sqrt (le_of_lt hqpos)]
    field_simp [ne_of_gt hqpos]
  have hwnorm_eq : ‖w‖ = sb := by
    calc
      ‖w‖ = Real.sqrt (‖w‖ ^ 2) := (Real.sqrt_sq (norm_nonneg w)).symm
      _ = Real.sqrt b := by rw [hwnorm_sq]
      _ = sb := rfl
  have hwnorm_le : ‖w‖ ≤ 1 := by
    rw [hwnorm_eq]
    dsimp [sb]
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hb1
  let p : StandardHandle k (n - k) := (⟨u, hunorm_le⟩, ⟨w, hwnorm_le⟩)
  refine ⟨p, ?_⟩
  have hneg : negPart hk (modelHandleRoundMap hk ε r δ θ p) = negPart hk y := by
    rw [modelHandleRoundMap_negPart]
    dsimp [p]
    rw [hwnorm_sq]
    dsimp [u, sx]
    rw [smul_smul]
    rw [mul_inv_cancel₀ (ne_of_gt hsx_pos)]
    rw [one_smul]
  have hpos : posPart hk (modelHandleRoundMap hk ε r δ θ p) = posPart hk y := by
    rw [modelHandleRoundMap_posPart]
    dsimp [p]
    rw [hwnorm_eq]
    rw [show modelRoundCapQ ε r δ θ (‖u‖ ^ 2) (sb ^ 2) = q by
      rw [hsq_u]
      rw [show sb ^ 2 = b by
        dsimp [sb]
        exact Real.sq_sqrt hb0]
      exact hq_eq]
    dsimp [w, sb, sq]
    rw [smul_smul]
    have hmain : (Real.sqrt q / Real.sqrt b) * (Real.sqrt b / Real.sqrt q) = 1 := by
      field_simp [ne_of_gt (Real.sqrt_pos.2 hqpos), ne_of_gt (Real.sqrt_pos.2 hb_pos)]
    rw [hmain]
    rw [one_smul]
  rw [← recombine_decompose hk y]
  rw [← recombine_decompose hk (modelHandleRoundMap hk ε r δ θ p)]
  rw [hneg, hpos]

theorem modelAttachedRegion_mem_handleRound_of_negPart_le {n k : ℕ} (hk : k ≤ n)
    (ε r δ θ : ℝ) (hε : 0 < ε) (hδ : 0 < δ) (hθ : 0 < θ) (hδr : δ < r ^ 2) (hθr : θ < r ^ 2)
    (hr : 0 < r) {y : MorseModel n} (hy : y ∈ modelAttachedRegion hk ε r δ)
    (hq_gt : modelLowerRoundBound ε r δ θ (‖negPart hk y‖ ^ 2) < ‖posPart hk y‖ ^ 2)
    (ht_le : ‖negPart hk y‖ ^ 2 ≤ 2 * ε) :
    y ∈ Set.range (modelHandleRoundMap hk ε r δ θ) := by
  let t : ℝ := ‖negPart hk y‖ ^ 2
  let q : ℝ := ‖posPart hk y‖ ^ 2
  have hq_le : q ≤ smoothCap ε r δ t := by
    simpa [modelAttachedRegion, t, q] using hy
  have hB : modelLowerRoundBound ε r δ θ t = t - 2 * ε := by
    have hle : t ≤ r ^ 2 + 2 * ε - θ := by nlinarith only [ht_le, hθr]
    exact modelLowerRoundBound_eq_self_of_le hθ hle
  have hS : smoothCap ε r δ t = r ^ 2 := by
    have hle : t ≤ r ^ 2 + 2 * ε - δ := by nlinarith only [ht_le, hδr]
    exact smoothCap_lower hδ hle
  have hq_gt' : t - 2 * ε < q := by
    rwa [hB] at hq_gt
  have hq_le_r2 : q ≤ r ^ 2 := by
    rwa [hS] at hq_le
  have hq_nonneg : 0 ≤ q := by
    dsimp [q]
    exact sq_nonneg _
  let b : ℝ := q / r ^ 2
  let a : ℝ := t / (2 * ε + r ^ 2 * b)
  have hb0 : 0 ≤ b := by
    dsimp [b]
    exact div_nonneg hq_nonneg (sq_nonneg r)
  have hb1 : b ≤ 1 := by
    dsimp [b]
    rw [div_le_iff₀ (sq_pos_of_pos hr)]
    nlinarith only [hq_le_r2]
  have hcpos : 0 < 2 * ε + r ^ 2 * b := by nlinarith only [hε, hb0, sq_nonneg r]
  have hteq : t = (2 * ε + r ^ 2 * b) * a := by
    dsimp [a]
    field_simp [ne_of_gt hcpos]
  have ha0 : 0 ≤ a := by
    dsimp [a]
    exact div_nonneg (by nlinarith only [ht_le, hε]) (le_of_lt hcpos)
  have ha1 : a ≤ 1 := by
    dsimp [a]
    rw [div_le_iff₀ hcpos]
    nlinarith only [ht_le, hb0, sq_nonneg r]
  have hq_eq : modelRoundCapQ ε r δ θ a b = q := by
    by_cases ht0 : t = 0
    · have ha0' : a = 0 := by
        dsimp [a]
        rw [ht0]
        norm_num
      rw [ha0']
      have hcq := modelRoundCapQ_eq_cocore hε hδ hθ hδr hθr hb0 hb1
      dsimp [b] at hcq ⊢
      rw [hcq]
      dsimp [q]
      field_simp [ne_of_gt (sq_pos_of_pos hr)]
    · have htpos : 0 < t := lt_of_le_of_ne (by
        dsimp [t]
        exact sq_nonneg _) (Ne.symm ht0)
      have hapos : 0 < a := by
        dsimp [a]
        exact div_pos htpos hcpos
      have hcq := modelRoundCapQ_eq_r2b_of_t_lt hε hδ hθ hδr hθr hr hapos hb0
        (by nlinarith only [ht_le, sq_pos_of_pos hr]) htpos ht_le hteq
      dsimp [b] at hcq ⊢
      rw [hcq]
      dsimp [q]
      field_simp [ne_of_gt (sq_pos_of_pos hr)]
  let sx : ℝ := Real.sqrt (2 * ε + r ^ 2 * b)
  let sb : ℝ := Real.sqrt b
  have hsx_pos : 0 < sx := by dsimp [sx]; exact Real.sqrt_pos.2 hcpos
  let u : EuclideanSpace ℝ (Fin k) := sx⁻¹ • negPart hk y
  let w : EuclideanSpace ℝ (Fin (n - k)) := (r⁻¹ : ℝ) • posPart hk y
  have hsq_u : ‖u‖ ^ 2 = a := by
    dsimp [u, sx]
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    rw [show ‖negPart hk y‖ ^ 2 = t by rfl]
    rw [hteq]
    rw [show (Real.sqrt (2 * ε + r ^ 2 * b))⁻¹ ^ 2 = (2 * ε + r ^ 2 * b)⁻¹ by
      rw [inv_pow]
      rw [Real.sq_sqrt (le_of_lt hcpos)]]
    rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hcpos), one_mul]
  have hunorm_le : ‖u‖ ≤ 1 := by
    have hs : ‖u‖ ^ 2 ≤ 1 ^ 2 := by
      rw [hsq_u]
      rw [one_pow]
      exact ha1
    have habs := sq_le_sq.mp hs
    rwa [abs_of_nonneg (norm_nonneg u), abs_of_nonneg (by norm_num : 0 ≤ (1 : ℝ))] at habs
  have hwnorm_sq : ‖w‖ ^ 2 = b := by
    dsimp [w, b, q]
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    field_simp [ne_of_gt (sq_pos_of_pos hr)]
  have hwnorm_eq : ‖w‖ = sb := by
    calc
      ‖w‖ = Real.sqrt (‖w‖ ^ 2) := (Real.sqrt_sq (norm_nonneg w)).symm
      _ = Real.sqrt b := by rw [hwnorm_sq]
      _ = sb := rfl
  have hwnorm_le : ‖w‖ ≤ 1 := by
    rw [hwnorm_eq]
    dsimp [sb]
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hb1
  let p : StandardHandle k (n - k) := (⟨u, hunorm_le⟩, ⟨w, hwnorm_le⟩)
  refine ⟨p, ?_⟩
  have hneg : negPart hk (modelHandleRoundMap hk ε r δ θ p) = negPart hk y := by
    rw [modelHandleRoundMap_negPart]
    dsimp [p]
    rw [hwnorm_sq]
    dsimp [u, sx]
    rw [smul_smul]
    rw [mul_inv_cancel₀ (ne_of_gt hsx_pos)]
    rw [one_smul]
  have hpos : posPart hk (modelHandleRoundMap hk ε r δ θ p) = posPart hk y := by
    by_cases hb0' : b = 0
    · have hq0 : q = 0 := by
        dsimp [b] at hb0'
        rcases (div_eq_zero_iff.mp hb0') with hq | hr2
        · exact hq
        · exact False.elim (ne_of_gt (sq_pos_of_pos hr) hr2)
      have hposy : posPart hk y = 0 := by
        have hsq0 : ‖posPart hk y‖ ^ 2 = 0 := by
          dsimp [q] at hq0
          exact hq0
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
      rw [modelHandleRoundMap_posPart]
      dsimp [p]
      rw [hwnorm_eq]
      dsimp [sb]
      have hsb0 : Real.sqrt b = 0 := by
        rw [hb0']
        rw [Real.sqrt_zero]
      rw [hsb0]
      rw [show (0 : ℝ) ^ 2 = 0 by norm_num]
      rw [show modelRoundCapQ ε r δ θ (‖u‖ ^ 2) 0 = 0 by
        exact modelRoundCapQ_eq_zero_of_b_eq_zero hε hδ hθ hδr hθr hr
          (by rw [hsq_u]; exact ha1)]
      dsimp [w]
      rw [hposy]
      simp
    · have hb_pos : 0 < b := lt_of_le_of_ne hb0 (Ne.symm hb0')
      rw [modelHandleRoundMap_posPart]
      dsimp [p]
      rw [hwnorm_eq]
      dsimp [w]
      rw [show modelRoundCapQ ε r δ θ (‖u‖ ^ 2) (sb ^ 2) = q by
        rw [hsq_u]
        rw [show sb ^ 2 = b by
          dsimp [sb]
          exact Real.sq_sqrt hb0]
        exact hq_eq]
      dsimp [sb]
      rw [show Real.sqrt q / Real.sqrt b = r by
        have hsqrt_q : Real.sqrt q = r * Real.sqrt b := by
          rw [show q = r ^ 2 * b by
            dsimp [b]
            field_simp [ne_of_gt (sq_pos_of_pos hr)]]
          rw [Real.sqrt_mul (sq_nonneg r) b]
          rw [Real.sqrt_sq_eq_abs, abs_of_nonneg (le_of_lt hr)]
        rw [hsqrt_q]
        field_simp [ne_of_gt (Real.sqrt_pos.2 hb_pos)]]
      rw [smul_smul]
      rw [mul_inv_cancel₀ (ne_of_gt hr)]
      rw [one_smul]
  rw [← recombine_decompose hk y]
  rw [← recombine_decompose hk (modelHandleRoundMap hk ε r δ θ p)]
  rw [hneg, hpos]

theorem modelAttachedRegion_subset_lowerRound_union_handleRound {n k : ℕ} (hk : k ≤ n)
    (c ε r δ θ : ℝ) (hε : 0 < ε) (hδ : 0 < δ) (hθ : 0 < θ) (hδr : δ < r ^ 2) (hθr : θ < r ^ 2)
    (hr : 0 < r) :
    modelAttachedRegion hk ε r δ ⊆
      modelLowerRoundMap hk ε r δ θ '' (sublevel (morseNormalForm hk c) (c - ε)) ∪
        Set.range (modelHandleRoundMap hk ε r δ θ) := by
  intro y hy
  by_cases hlower : modelCapRoundedLowerFunctionInner hk c ε r δ θ y ≤ c
  · left
    exact (modelCapRoundedLowerFunctionInner_le_c_iff hk c ε r δ θ hθ hδ hδr hθr y).mp hlower
  · right
    have hq_gt : modelLowerRoundBound ε r δ θ (‖negPart hk y‖ ^ 2) < ‖posPart hk y‖ ^ 2 := by
      have hinner_gt : c < modelCapRoundedLowerFunctionInner hk c ε r δ θ y := lt_of_not_ge hlower
      dsimp [modelCapRoundedLowerFunctionInner] at hinner_gt
      nlinarith
    by_cases ht2 : 2 * ε < ‖negPart hk y‖ ^ 2
    · exact modelAttachedRegion_mem_handleRound_of_negPart_gt hk ε r δ θ hε hδ hθ hδr hr hy hq_gt ht2
    · exact modelAttachedRegion_mem_handleRound_of_negPart_le hk ε r δ θ hε hδ hθ hδr hθr hr hy hq_gt (le_of_not_gt ht2)

theorem modelAttachedRegion_eq_lowerRound_union_handleRound {n k : ℕ} (hk : k ≤ n)
    (c ε r δ θ : ℝ) (hε : 0 < ε) (hδ : 0 < δ) (hθ : 0 < θ) (hδr : δ < r ^ 2) (hθr : θ < r ^ 2)
    (hr : 0 < r) :
    modelAttachedRegion hk ε r δ =
      modelLowerRoundMap hk ε r δ θ '' (sublevel (morseNormalForm hk c) (c - ε)) ∪
        Set.range (modelHandleRoundMap hk ε r δ θ) := by
  ext y
  constructor
  · intro hy
    exact modelAttachedRegion_subset_lowerRound_union_handleRound hk c ε r δ θ hε hδ hθ hδr hθr hr hy
  · intro hy
    exact lowerRound_union_handleRound_subset_modelAttachedRegion hk c ε r δ θ hε hδ hθ hδr hy

theorem modelHandleRoundMap_posPart_eq_of_scalar {n k : ℕ} (ε r δ θ : ℝ)
    (hε : 0 < ε) (hδ : 0 < δ) (hθ : 0 < θ) (hδr : δ < r ^ 2) (hθr : θ < r ^ 2) (hr : 0 < r)
    (p p' : StandardHandle k (n - k))
    (hw : (p.2 : EuclideanSpace ℝ (Fin (n - k))) ≠ 0)
    (hbb : ‖(p.2 : EuclideanSpace ℝ (Fin (n - k)))‖ ^ 2 =
      ‖(p'.2 : EuclideanSpace ℝ (Fin (n - k)))‖ ^ 2)
    (hqq : modelRoundCapQ ε r δ θ (‖(p.1 : EuclideanSpace ℝ (Fin k))‖ ^ 2)
        (‖(p.2 : EuclideanSpace ℝ (Fin (n - k)))‖ ^ 2) =
      modelRoundCapQ ε r δ θ (‖(p'.1 : EuclideanSpace ℝ (Fin k))‖ ^ 2)
        (‖(p'.2 : EuclideanSpace ℝ (Fin (n - k)))‖ ^ 2))
    (hpos : ((Real.sqrt (modelRoundCapQ ε r δ θ (‖(p.1 : EuclideanSpace ℝ (Fin k))‖ ^ 2)
        (‖(p.2 : EuclideanSpace ℝ (Fin (n - k)))‖ ^ 2)) / ‖(p.2 : EuclideanSpace ℝ (Fin (n - k)))‖) •
          (p.2 : EuclideanSpace ℝ (Fin (n - k))) : EuclideanSpace ℝ (Fin (n - k))) =
        (Real.sqrt (modelRoundCapQ ε r δ θ (‖(p'.1 : EuclideanSpace ℝ (Fin k))‖ ^ 2)
          (‖(p'.2 : EuclideanSpace ℝ (Fin (n - k)))‖ ^ 2)) / ‖(p'.2 : EuclideanSpace ℝ (Fin (n - k)))‖) •
            (p'.2 : EuclideanSpace ℝ (Fin (n - k)))) :
    (p.2 : EuclideanSpace ℝ (Fin (n - k))) = (p'.2 : EuclideanSpace ℝ (Fin (n - k))) := by
  let a : ℝ := ‖(p.1 : EuclideanSpace ℝ (Fin k))‖ ^ 2
  let a' : ℝ := ‖(p'.1 : EuclideanSpace ℝ (Fin k))‖ ^ 2
  let b : ℝ := ‖(p.2 : EuclideanSpace ℝ (Fin (n - k)))‖ ^ 2
  let b' : ℝ := ‖(p'.2 : EuclideanSpace ℝ (Fin (n - k)))‖ ^ 2
  have hb0 : 0 ≤ b := by dsimp [b]; exact sq_nonneg _
  have hb1 : b ≤ 1 := by
    dsimp [b]
    have hnon : 0 ≤ ‖(p.2 : EuclideanSpace ℝ (Fin (n - k)))‖ := norm_nonneg _
    have hle := sq_le_sq' (by linarith [hnon]) p.2.2
    simpa using hle
  have hb0' : 0 ≤ b' := by dsimp [b']; exact sq_nonneg _
  have hb1' : b' ≤ 1 := by
    dsimp [b']
    have hnon : 0 ≤ ‖(p'.2 : EuclideanSpace ℝ (Fin (n - k)))‖ := norm_nonneg _
    have hle := sq_le_sq' (by linarith [hnon]) p'.2.2
    simpa using hle
  have hb : 0 < b := by
    have hwpos : 0 < ‖(p.2 : EuclideanSpace ℝ (Fin (n - k)))‖ :=
      lt_of_le_of_ne (norm_nonneg _) (Ne.symm (norm_ne_zero_iff.mpr hw))
    dsimp [b]
    exact sq_pos_of_pos hwpos
  have hqpos : 0 < modelRoundCapQ ε r δ θ a b := by
    exact modelRoundCapQ_pos_of_b_pos hε hδ hθ hδr hθr hr (by dsimp [a]; exact sq_nonneg _)
      (by
        dsimp [a]
        have hnon : 0 ≤ ‖(p.1 : EuclideanSpace ℝ (Fin k))‖ := norm_nonneg _
        have hle := sq_le_sq' (by linarith [hnon]) p.1.2
        simpa using hle) hb0 hb1 hb
  have hnorm : ‖(p.2 : EuclideanSpace ℝ (Fin (n - k)))‖ = ‖(p'.2 : EuclideanSpace ℝ (Fin (n - k)))‖ := by
    have hnon : 0 ≤ ‖(p.2 : EuclideanSpace ℝ (Fin (n - k)))‖ := norm_nonneg _
    have hnon' : 0 ≤ ‖(p'.2 : EuclideanSpace ℝ (Fin (n - k)))‖ := norm_nonneg _
    have hsqrt : Real.sqrt (‖(p.2 : EuclideanSpace ℝ (Fin (n - k)))‖ ^ 2) =
        Real.sqrt (‖(p'.2 : EuclideanSpace ℝ (Fin (n - k)))‖ ^ 2) := by
      rw [hbb]
    rw [Real.sqrt_sq_eq_abs, Real.sqrt_sq_eq_abs] at hsqrt
    rw [abs_of_nonneg hnon, abs_of_nonneg hnon'] at hsqrt
    exact hsqrt
  have hscalar : Real.sqrt (modelRoundCapQ ε r δ θ a b) / ‖(p.2 : EuclideanSpace ℝ (Fin (n - k)))‖ =
      Real.sqrt (modelRoundCapQ ε r δ θ a' b') / ‖(p'.2 : EuclideanSpace ℝ (Fin (n - k)))‖ := by
    have hqeq : modelRoundCapQ ε r δ θ a b = modelRoundCapQ ε r δ θ a' b' := by
      simpa [a, a', b, b'] using hqq
    rw [hqeq, hnorm]
  have hscalar_ne : Real.sqrt (modelRoundCapQ ε r δ θ a b) / ‖(p.2 : EuclideanSpace ℝ (Fin (n - k)))‖ ≠ 0 := by
    have hsqrt_pos : 0 < Real.sqrt (modelRoundCapQ ε r δ θ a b) := Real.sqrt_pos.2 hqpos
    have hw_pos : 0 < ‖(p.2 : EuclideanSpace ℝ (Fin (n - k)))‖ :=
      lt_of_le_of_ne (norm_nonneg _) (Ne.symm (norm_ne_zero_iff.mpr hw))
    exact ne_of_gt (div_pos hsqrt_pos hw_pos)
  have hs_inj : (Real.sqrt (modelRoundCapQ ε r δ θ a b) / ‖(p.2 : EuclideanSpace ℝ (Fin (n - k)))‖) •
      (p.2 : EuclideanSpace ℝ (Fin (n - k))) =
      (Real.sqrt (modelRoundCapQ ε r δ θ a b) / ‖(p.2 : EuclideanSpace ℝ (Fin (n - k)))‖) •
        (p'.2 : EuclideanSpace ℝ (Fin (n - k))) := by
    have hpos' : ((Real.sqrt (modelRoundCapQ ε r δ θ a' b') / ‖(p'.2 : EuclideanSpace ℝ (Fin (n - k)))‖) •
        (p.2 : EuclideanSpace ℝ (Fin (n - k))) : EuclideanSpace ℝ (Fin (n - k))) =
        (Real.sqrt (modelRoundCapQ ε r δ θ a' b') / ‖(p'.2 : EuclideanSpace ℝ (Fin (n - k)))‖) •
          (p'.2 : EuclideanSpace ℝ (Fin (n - k))) := by
      have hpos'' : ((Real.sqrt (modelRoundCapQ ε r δ θ a b) / ‖(p.2 : EuclideanSpace ℝ (Fin (n - k)))‖) •
          (p.2 : EuclideanSpace ℝ (Fin (n - k))) : EuclideanSpace ℝ (Fin (n - k))) =
          (Real.sqrt (modelRoundCapQ ε r δ θ a' b') / ‖(p'.2 : EuclideanSpace ℝ (Fin (n - k)))‖) •
            (p'.2 : EuclideanSpace ℝ (Fin (n - k))) := by
        simpa [a, a', b, b'] using hpos
      rw [hscalar] at hpos''
      exact hpos''
    rw [hscalar]
    exact hpos'
  exact (smul_right_injective (EuclideanSpace ℝ (Fin (n - k))) (r :=
    Real.sqrt (modelRoundCapQ ε r δ θ a b) / ‖(p.2 : EuclideanSpace ℝ (Fin (n - k)))‖)
    hscalar_ne) hs_inj

theorem modelHandleRoundMap_negPart_eq_of_scalar {n k : ℕ} (ε r : ℝ)
    (hε : 0 < ε) (p p' : StandardHandle k (n - k))
    (hbb : ‖(p.2 : EuclideanSpace ℝ (Fin (n - k)))‖ ^ 2 =
      ‖(p'.2 : EuclideanSpace ℝ (Fin (n - k)))‖ ^ 2)
    (hneg : (Real.sqrt (2 * ε + r ^ 2 * ‖(p.2 : EuclideanSpace ℝ (Fin (n - k)))‖ ^ 2) •
        (p.1 : EuclideanSpace ℝ (Fin k)) : EuclideanSpace ℝ (Fin k)) =
      Real.sqrt (2 * ε + r ^ 2 * ‖(p'.2 : EuclideanSpace ℝ (Fin (n - k)))‖ ^ 2) •
        (p'.1 : EuclideanSpace ℝ (Fin k))) :
    (p.1 : EuclideanSpace ℝ (Fin k)) = (p'.1 : EuclideanSpace ℝ (Fin k)) := by
  have hsqrt_ne : Real.sqrt (2 * ε + r ^ 2 * ‖(p.2 : EuclideanSpace ℝ (Fin (n - k)))‖ ^ 2) ≠ 0 := by
    have hpos : 0 < 2 * ε + r ^ 2 * ‖(p.2 : EuclideanSpace ℝ (Fin (n - k)))‖ ^ 2 := by
      nlinarith only [hε, sq_nonneg (‖(p.2 : EuclideanSpace ℝ (Fin (n - k)))‖ : ℝ)]
    exact ne_of_gt (Real.sqrt_pos.2 hpos)
  have hs_inj : (Real.sqrt (2 * ε + r ^ 2 * ‖(p.2 : EuclideanSpace ℝ (Fin (n - k)))‖ ^ 2) •
      (p.1 : EuclideanSpace ℝ (Fin k)) : EuclideanSpace ℝ (Fin k)) =
      Real.sqrt (2 * ε + r ^ 2 * ‖(p.2 : EuclideanSpace ℝ (Fin (n - k)))‖ ^ 2) •
        (p'.1 : EuclideanSpace ℝ (Fin k)) := by
    rw [hbb]
    rw [hbb] at hneg
    exact hneg
  exact (smul_right_injective (EuclideanSpace ℝ (Fin k)) (r :=
    Real.sqrt (2 * ε + r ^ 2 * ‖(p.2 : EuclideanSpace ℝ (Fin (n - k)))‖ ^ 2))
    hsqrt_ne) hs_inj

theorem modelHandleRoundMap_injective_cocore {n k : ℕ} (hk : k ≤ n) (ε r δ θ : ℝ)
    (hε : 0 < ε) (hδ : 0 < δ) (hθ : 0 < θ) (hδr : δ < r ^ 2) (hθr : θ < r ^ 2) (hr : 0 < r)
    (p p' : StandardHandle k (n - k))
    (h : modelHandleRoundMap hk ε r δ θ p = modelHandleRoundMap hk ε r δ θ p')
    (ht0 : ‖(p.1 : EuclideanSpace ℝ (Fin k))‖ = 0) (ht0' : ‖(p'.1 : EuclideanSpace ℝ (Fin k))‖ = 0) :
    p = p' := by
  let b : ℝ := ‖(p.2 : EuclideanSpace ℝ (Fin (n - k)))‖ ^ 2
  let b' : ℝ := ‖(p'.2 : EuclideanSpace ℝ (Fin (n - k)))‖ ^ 2
  have hb0 : 0 ≤ b := by dsimp [b]; exact sq_nonneg _
  have hb1 : b ≤ 1 := by
    dsimp [b]
    have hnon : 0 ≤ ‖(p.2 : EuclideanSpace ℝ (Fin (n - k)))‖ := norm_nonneg _
    have hle := sq_le_sq' (by linarith [hnon]) p.2.2
    simpa using hle
  have hb0' : 0 ≤ b' := by dsimp [b']; exact sq_nonneg _
  have hb1' : b' ≤ 1 := by
    dsimp [b']
    have hnon : 0 ≤ ‖(p'.2 : EuclideanSpace ℝ (Fin (n - k)))‖ := norm_nonneg _
    have hle := sq_le_sq' (by linarith [hnon]) p'.2.2
    simpa using hle
  have hq : modelRoundCapQ ε r δ θ 0 b = modelRoundCapQ ε r δ θ 0 b' := by
    have hnorms : ‖posPart hk (modelHandleRoundMap hk ε r δ θ p)‖ ^ 2 =
        ‖posPart hk (modelHandleRoundMap hk ε r δ θ p')‖ ^ 2 := by
      exact congrArg (fun v : EuclideanSpace ℝ (Fin (n - k)) => ‖v‖ ^ 2) (congrArg (posPart hk) h)
    have hqn : ‖posPart hk (modelHandleRoundMap hk ε r δ θ p)‖ ^ 2 = modelRoundCapQ ε r δ θ 0 b := by
      have hqn0 := modelHandleRoundMap_posPart_norm_sq hk ε r δ θ hε hδ hθ hδr hθr hr p
      have hu : ‖(p.1 : EuclideanSpace ℝ (Fin k))‖ ^ 2 = 0 := by
        have hz : (p.1 : EuclideanSpace ℝ (Fin k)) = 0 := norm_eq_zero.mp ht0
        simp [hz]
      simpa [b, hu] using hqn0
    have hqn' : ‖posPart hk (modelHandleRoundMap hk ε r δ θ p')‖ ^ 2 =
        modelRoundCapQ ε r δ θ 0 b' := by
      have hqn0 := modelHandleRoundMap_posPart_norm_sq hk ε r δ θ hε hδ hθ hδr hθr hr p'
      have hu : ‖(p'.1 : EuclideanSpace ℝ (Fin k))‖ ^ 2 = 0 := by
        have hz : (p'.1 : EuclideanSpace ℝ (Fin k)) = 0 := norm_eq_zero.mp ht0'
        simp [hz]
      simpa [b', hu] using hqn0
    rw [hqn, hqn'] at hnorms
    exact hnorms
  have hb_eq : b = b' := by
    have hq0 := modelRoundCapQ_eq_cocore hε hδ hθ hδr hθr hb0 hb1
    have hq0' := modelRoundCapQ_eq_cocore hε hδ hθ hδr hθr hb0' hb1'
    have hmain : r ^ 2 * b = r ^ 2 * b' := by
      rw [← hq0, ← hq0']
      exact hq
    have hr2 : r ^ 2 ≠ 0 := by
      intro hz
      nlinarith only [sq_pos_of_pos hr, hz]
    exact (mul_left_cancel₀ hr2) hmain
  have hu : (p.1 : EuclideanSpace ℝ (Fin k)) = (p'.1 : EuclideanSpace ℝ (Fin k)) := by
    have hz : (p.1 : EuclideanSpace ℝ (Fin k)) = 0 := norm_eq_zero.mp ht0
    rw [hz]
    have hz' : (p'.1 : EuclideanSpace ℝ (Fin k)) = 0 := norm_eq_zero.mp ht0'
    rw [hz']
  have hw : (p.2 : EuclideanSpace ℝ (Fin (n - k))) = (p'.2 : EuclideanSpace ℝ (Fin (n - k))) := by
    by_cases hb0z : b = 0
    · have hw0 : (p.2 : EuclideanSpace ℝ (Fin (n - k))) = 0 := by
        have hsq : ‖(p.2 : EuclideanSpace ℝ (Fin (n - k)))‖ ^ 2 = 0 := by simpa [b] using hb0z
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
      rw [hw0]
      have hw0' : (p'.2 : EuclideanSpace ℝ (Fin (n - k))) = 0 := by
        have hsq : ‖(p'.2 : EuclideanSpace ℝ (Fin (n - k)))‖ ^ 2 = 0 := by
          have : b' = 0 := by simpa [hb_eq] using hb0z
          simpa [b'] using this
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
      rw [hw0']
    · have hbneq : (p.2 : EuclideanSpace ℝ (Fin (n - k))) ≠ 0 := by
        intro hz
        have hsq : ‖(p.2 : EuclideanSpace ℝ (Fin (n - k)))‖ ^ 2 = 0 := by
          have hsq1 : ‖(p.2 : EuclideanSpace ℝ (Fin (n - k)))‖ ^ 2 =
              ‖(0 : EuclideanSpace ℝ (Fin (n - k)))‖ ^ 2 :=
            congrArg (fun v : EuclideanSpace ℝ (Fin (n - k)) => ‖v‖ ^ 2) hz
          norm_num at hsq1
          simpa using hsq1
        have hb0sq : b = 0 := by
          change ‖(p.2 : EuclideanSpace ℝ (Fin (n - k)))‖ ^ 2 = 0
          exact hsq
        exact hb0z hb0sq
      have hbb' : ‖(p.2 : EuclideanSpace ℝ (Fin (n - k)))‖ ^ 2 =
          ‖(p'.2 : EuclideanSpace ℝ (Fin (n - k)))‖ ^ 2 := by
        simp [b, b', hb_eq]
      have hqq' : modelRoundCapQ ε r δ θ 0 (‖(p.2 : EuclideanSpace ℝ (Fin (n - k)))‖ ^ 2) =
          modelRoundCapQ ε r δ θ 0 (‖(p'.2 : EuclideanSpace ℝ (Fin (n - k)))‖ ^ 2) := by
        simpa [b, b'] using hq
      have hqq'' : modelRoundCapQ ε r δ θ (‖(p.1 : EuclideanSpace ℝ (Fin k))‖ ^ 2)
            (‖(p.2 : EuclideanSpace ℝ (Fin (n - k)))‖ ^ 2) =
          modelRoundCapQ ε r δ θ (‖(p'.1 : EuclideanSpace ℝ (Fin k))‖ ^ 2)
            (‖(p'.2 : EuclideanSpace ℝ (Fin (n - k)))‖ ^ 2) := by
        have hu0 : (p.1 : EuclideanSpace ℝ (Fin k)) = 0 := norm_eq_zero.mp ht0
        have hu0' : (p'.1 : EuclideanSpace ℝ (Fin k)) = 0 := norm_eq_zero.mp ht0'
        simpa [hu0, hu0', b, b'] using hq
      have hpos' : ((Real.sqrt (modelRoundCapQ ε r δ θ 0 (‖(p.2 : EuclideanSpace ℝ (Fin (n - k)))‖ ^ 2)) /
            ‖(p.2 : EuclideanSpace ℝ (Fin (n - k)))‖) •
              (p.2 : EuclideanSpace ℝ (Fin (n - k))) : EuclideanSpace ℝ (Fin (n - k))) =
          (Real.sqrt (modelRoundCapQ ε r δ θ 0 (‖(p'.2 : EuclideanSpace ℝ (Fin (n - k)))‖ ^ 2)) /
            ‖(p'.2 : EuclideanSpace ℝ (Fin (n - k)))‖) •
              (p'.2 : EuclideanSpace ℝ (Fin (n - k))) := by
        have hpos0 := congrArg (posPart hk) h
        rw [modelHandleRoundMap_posPart, modelHandleRoundMap_posPart] at hpos0
        have hu0 : (p.1 : EuclideanSpace ℝ (Fin k)) = 0 := norm_eq_zero.mp ht0
        have hu0' : (p'.1 : EuclideanSpace ℝ (Fin k)) = 0 := norm_eq_zero.mp ht0'
        simpa [hu0, hu0'] using hpos0
      have hpos'' : ((Real.sqrt (modelRoundCapQ ε r δ θ (‖(p.1 : EuclideanSpace ℝ (Fin k))‖ ^ 2)
              (‖(p.2 : EuclideanSpace ℝ (Fin (n - k)))‖ ^ 2)) / ‖(p.2 : EuclideanSpace ℝ (Fin (n - k)))‖) •
                (p.2 : EuclideanSpace ℝ (Fin (n - k))) : EuclideanSpace ℝ (Fin (n - k))) =
            (Real.sqrt (modelRoundCapQ ε r δ θ (‖(p'.1 : EuclideanSpace ℝ (Fin k))‖ ^ 2)
                (‖(p'.2 : EuclideanSpace ℝ (Fin (n - k)))‖ ^ 2)) / ‖(p'.2 : EuclideanSpace ℝ (Fin (n - k)))‖) •
                  (p'.2 : EuclideanSpace ℝ (Fin (n - k))) := by
        have hu0 : (p.1 : EuclideanSpace ℝ (Fin k)) = 0 := norm_eq_zero.mp ht0
        have hu0' : (p'.1 : EuclideanSpace ℝ (Fin k)) = 0 := norm_eq_zero.mp ht0'
        simpa [hu0, hu0'] using hpos'
      exact modelHandleRoundMap_posPart_eq_of_scalar ε r δ θ hε hδ hθ hδr hθr hr p p'
        hbneq hbb' hqq'' hpos''
  apply Prod.ext
  · apply Subtype.ext
    exact hu
  · apply Subtype.ext
    exact hw

theorem modelRoundCapInterp_eq_of_modelRoundCapQ_eq {ε r δ θ a₁ a₂ b₁ b₂ t : ℝ}
    (hδ : 0 < δ) (hθ : 0 < θ) (hδr : δ < r ^ 2) (ht0 : t < r ^ 2 + 2 * ε)
    (ht₁ : t = (2 * ε + r ^ 2 * b₁) * a₁)
    (ht₂ : t = (2 * ε + r ^ 2 * b₂) * a₂)
    (hq : modelRoundCapQ ε r δ θ a₁ b₁ = modelRoundCapQ ε r δ θ a₂ b₂) :
    modelRoundCapInterp ε r a₁ b₁ = modelRoundCapInterp ε r a₂ b₂ := by
  have hB₁ : modelLowerRoundBound ε r δ θ ((2 * ε + r ^ 2 * b₁) * a₁) =
      modelLowerRoundBound ε r δ θ t := by
    rw [← ht₁]
  have hB₂ : modelLowerRoundBound ε r δ θ ((2 * ε + r ^ 2 * b₂) * a₂) =
      modelLowerRoundBound ε r δ θ t := by
    rw [← ht₂]
  have hS₁ : smoothCap ε r δ ((2 * ε + r ^ 2 * b₁) * a₁) = smoothCap ε r δ t := by
    rw [← ht₁]
  have hS₂ : smoothCap ε r δ ((2 * ε + r ^ 2 * b₂) * a₂) = smoothCap ε r δ t := by
    rw [← ht₂]
  have hq₁ : modelRoundCapQ ε r δ θ a₁ b₁ =
      modelLowerRoundBound ε r δ θ t +
        modelRoundCapInterp ε r a₁ b₁ *
          (smoothCap ε r δ t - modelLowerRoundBound ε r δ θ t) := by
    dsimp [modelRoundCapQ]
    rw [hB₁, hS₁]
    ring
  have hq₂ : modelRoundCapQ ε r δ θ a₂ b₂ =
      modelLowerRoundBound ε r δ θ t +
        modelRoundCapInterp ε r a₂ b₂ *
          (smoothCap ε r δ t - modelLowerRoundBound ε r δ θ t) := by
    dsimp [modelRoundCapQ]
    rw [hB₂, hS₂]
    ring
  have hlt : modelLowerRoundBound ε r δ θ t < smoothCap ε r δ t :=
    modelLowerRoundBound_lt_smoothCap_of_lt hδ hθ hδr ht0
  have hdiff : smoothCap ε r δ t - modelLowerRoundBound ε r δ θ t ≠ 0 := by linarith
  have hmul : modelRoundCapInterp ε r a₁ b₁ *
        (smoothCap ε r δ t - modelLowerRoundBound ε r δ θ t) =
      modelRoundCapInterp ε r a₂ b₂ *
        (smoothCap ε r δ t - modelLowerRoundBound ε r δ θ t) := by
    calc
      modelRoundCapInterp ε r a₁ b₁ *
          (smoothCap ε r δ t - modelLowerRoundBound ε r δ θ t) =
          modelRoundCapQ ε r δ θ a₁ b₁ - modelLowerRoundBound ε r δ θ t := by
        rw [hq₁]
        ring
      _ = modelRoundCapQ ε r δ θ a₂ b₂ - modelLowerRoundBound ε r δ θ t := by rw [hq]
      _ = modelRoundCapInterp ε r a₂ b₂ *
          (smoothCap ε r δ t - modelLowerRoundBound ε r δ θ t) := by
        rw [hq₂]
        ring
  exact (mul_right_cancel₀ hdiff) hmul

theorem modelHandleRoundMap_injective_of_eq {n k : ℕ} (hk : k ≤ n) (ε r δ θ : ℝ)
    (hε : 0 < ε) (hδ : 0 < δ) (hθ : 0 < θ) (hδr : δ < r ^ 2) (hθr : θ < r ^ 2) (hr : 0 < r)
    (p p' : StandardHandle k (n - k))
    (h : modelHandleRoundMap hk ε r δ θ p = modelHandleRoundMap hk ε r δ θ p')
    (hb : ‖(p.2 : EuclideanSpace ℝ (Fin (n - k)))‖ ^ 2 =
      ‖(p'.2 : EuclideanSpace ℝ (Fin (n - k)))‖ ^ 2) :
    p = p' := by
  have hneg : (Real.sqrt (2 * ε + r ^ 2 * ‖(p.2 : EuclideanSpace ℝ (Fin (n - k)))‖ ^ 2) •
      (p.1 : EuclideanSpace ℝ (Fin k)) : EuclideanSpace ℝ (Fin k)) =
      Real.sqrt (2 * ε + r ^ 2 * ‖(p'.2 : EuclideanSpace ℝ (Fin (n - k)))‖ ^ 2) •
        (p'.1 : EuclideanSpace ℝ (Fin k)) := by
    have hneg' := congrArg (negPart hk) h
    rw [modelHandleRoundMap_negPart, modelHandleRoundMap_negPart] at hneg'
    exact hneg'
  have hpos : ((Real.sqrt (modelRoundCapQ ε r δ θ (‖(p.1 : EuclideanSpace ℝ (Fin k))‖ ^ 2)
      (‖(p.2 : EuclideanSpace ℝ (Fin (n - k)))‖ ^ 2)) / ‖(p.2 : EuclideanSpace ℝ (Fin (n - k)))‖) •
        (p.2 : EuclideanSpace ℝ (Fin (n - k))) : EuclideanSpace ℝ (Fin (n - k))) =
      (Real.sqrt (modelRoundCapQ ε r δ θ (‖(p'.1 : EuclideanSpace ℝ (Fin k))‖ ^ 2)
        (‖(p'.2 : EuclideanSpace ℝ (Fin (n - k)))‖ ^ 2)) / ‖(p'.2 : EuclideanSpace ℝ (Fin (n - k)))‖) •
          (p'.2 : EuclideanSpace ℝ (Fin (n - k))) := by
    have hpos' := congrArg (posPart hk) h
    rw [modelHandleRoundMap_posPart, modelHandleRoundMap_posPart] at hpos'
    exact hpos'
  have hq : modelRoundCapQ ε r δ θ (‖(p.1 : EuclideanSpace ℝ (Fin k))‖ ^ 2)
        (‖(p.2 : EuclideanSpace ℝ (Fin (n - k)))‖ ^ 2) =
      modelRoundCapQ ε r δ θ (‖(p'.1 : EuclideanSpace ℝ (Fin k))‖ ^ 2)
        (‖(p'.2 : EuclideanSpace ℝ (Fin (n - k)))‖ ^ 2) := by
    have hnorms : ‖posPart hk (modelHandleRoundMap hk ε r δ θ p)‖ ^ 2 =
        ‖posPart hk (modelHandleRoundMap hk ε r δ θ p')‖ ^ 2 := by
      exact congrArg (fun v : EuclideanSpace ℝ (Fin (n - k)) => ‖v‖ ^ 2) (congrArg (posPart hk) h)
    have hqn := modelHandleRoundMap_posPart_norm_sq hk ε r δ θ hε hδ hθ hδr hθr hr p
    have hqn' := modelHandleRoundMap_posPart_norm_sq hk ε r δ θ hε hδ hθ hδr hθr hr p'
    rw [hqn, hqn'] at hnorms
    exact hnorms
  have hu : (p.1 : EuclideanSpace ℝ (Fin k)) = (p'.1 : EuclideanSpace ℝ (Fin k)) := by
    exact modelHandleRoundMap_negPart_eq_of_scalar ε r hε p p' hb hneg
  have hw : (p.2 : EuclideanSpace ℝ (Fin (n - k))) = (p'.2 : EuclideanSpace ℝ (Fin (n - k))) := by
    by_cases hw0 : (p.2 : EuclideanSpace ℝ (Fin (n - k))) = 0
    · have hb0 : ‖(p.2 : EuclideanSpace ℝ (Fin (n - k)))‖ ^ 2 = 0 := by
        rw [hw0]
        norm_num
      have hb0' : ‖(p'.2 : EuclideanSpace ℝ (Fin (n - k)))‖ ^ 2 = 0 := by
        rw [← hb]
        exact hb0
      have hw0' : (p'.2 : EuclideanSpace ℝ (Fin (n - k))) = 0 := by
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp hb0')
      rw [hw0, hw0']
    · exact modelHandleRoundMap_posPart_eq_of_scalar ε r δ θ hε hδ hθ hδr hθr hr p p' hw0 hb hq hpos
  apply Prod.ext
  · apply Subtype.ext
    exact hu
  · apply Subtype.ext
    exact hw

theorem modelHandleRoundMap_injective_top {ε r a b : ℝ} (hε : 0 < ε) (hr : 0 < r)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb1 : b ≤ 1)
    (ht : (2 * ε + r ^ 2 * b) * a = r ^ 2 + 2 * ε) :
    a = 1 ∧ b = 1 := by
  have hge : 2 * ε + r ^ 2 ≤ (2 * ε + r ^ 2) * a := by
    have hm : (2 * ε + r ^ 2 * b) * a = 2 * ε + r ^ 2 := by
      rw [ht]
      ring
    have hcoef_le : 2 * ε + r ^ 2 * b ≤ 2 * ε + r ^ 2 := by nlinarith only [hb1]
    have hprod_le : (2 * ε + r ^ 2 * b) * a ≤ (2 * ε + r ^ 2) * a :=
      mul_le_mul_of_nonneg_right hcoef_le ha0
    nlinarith only [hm, hprod_le]
  have hle : (2 * ε + r ^ 2) * a ≤ 2 * ε + r ^ 2 := by
    exact mul_le_of_le_one_right (by nlinarith only [hε]) ha1
  have heq : (2 * ε + r ^ 2) * a = 2 * ε + r ^ 2 := le_antisymm hle hge
  have haeq : a = 1 := by
    have hmain : (2 * ε + r ^ 2) * a = (2 * ε + r ^ 2) * 1 := by
      rw [heq]
      ring
    exact (mul_left_cancel₀ (by nlinarith only [hε])) hmain
  have hbeq : b = 1 := by
    have hm : (2 * ε + r ^ 2 * b) * a = 2 * ε + r ^ 2 := by
      rw [ht]
      ring
    rw [haeq] at hm
    have hcoef : 2 * ε + r ^ 2 * b = 2 * ε + r ^ 2 := by
      simpa using hm
    have hrb : r ^ 2 * b = r ^ 2 := by nlinarith
    have hmain2 : r ^ 2 * b = r ^ 2 * 1 := by
      rw [hrb]
      ring
    exact (mul_left_cancel₀ (by
      intro hz
      nlinarith only [sq_pos_of_pos hr, hz])) hmain2
  exact ⟨haeq, hbeq⟩

theorem modelHandleRoundMap_injective {n k : ℕ} (hk : k ≤ n) (ε r δ θ : ℝ)
    (hε : 0 < ε) (hδ : 0 < δ) (hθ : 0 < θ) (hδr : δ < r ^ 2) (hθr : θ < r ^ 2) (hr : 0 < r)
    (p p' : StandardHandle k (n - k))
    (h : modelHandleRoundMap hk ε r δ θ p = modelHandleRoundMap hk ε r δ θ p') : p = p' := by
  let a : ℝ := ‖(p.1 : EuclideanSpace ℝ (Fin k))‖ ^ 2
  let a' : ℝ := ‖(p'.1 : EuclideanSpace ℝ (Fin k))‖ ^ 2
  let b : ℝ := ‖(p.2 : EuclideanSpace ℝ (Fin (n - k)))‖ ^ 2
  let b' : ℝ := ‖(p'.2 : EuclideanSpace ℝ (Fin (n - k)))‖ ^ 2
  let t : ℝ := (2 * ε + r ^ 2 * b) * a
  let t' : ℝ := (2 * ε + r ^ 2 * b') * a'
  have ha0 : 0 ≤ a := by dsimp [a]; exact sq_nonneg _
  have ha1 : a ≤ 1 := by
    dsimp [a]
    have hnon : 0 ≤ ‖(p.1 : EuclideanSpace ℝ (Fin k))‖ := norm_nonneg _
    have hle := sq_le_sq' (by linarith [hnon]) p.1.2
    simpa using hle
  have ha0' : 0 ≤ a' := by dsimp [a']; exact sq_nonneg _
  have ha1' : a' ≤ 1 := by
    dsimp [a']
    nlinarith only [norm_nonneg (p'.1 : EuclideanSpace ℝ (Fin k)), p'.1.2]
  have hb0 : 0 ≤ b := by dsimp [b]; exact sq_nonneg _
  have hb1 : b ≤ 1 := by
    dsimp [b]
    nlinarith only [norm_nonneg (p.2 : EuclideanSpace ℝ (Fin (n - k))), p.2.2]
  have hb0' : 0 ≤ b' := by dsimp [b']; exact sq_nonneg _
  have hb1' : b' ≤ 1 := by
    dsimp [b']
    nlinarith only [norm_nonneg (p'.2 : EuclideanSpace ℝ (Fin (n - k))), p'.2.2]
  have hc0 : 0 < 2 * ε + r ^ 2 * b := by nlinarith only [hε, hb0, sq_nonneg r]
  have hc0' : 0 < 2 * ε + r ^ 2 * b' := by nlinarith only [hε, hb0', sq_nonneg r]
  have ht : t = t' := by
    have hnorm : ‖negPart hk (modelHandleRoundMap hk ε r δ θ p)‖ ^ 2 =
        ‖negPart hk (modelHandleRoundMap hk ε r δ θ p')‖ ^ 2 := by
      exact congrArg (fun v : EuclideanSpace ℝ (Fin k) => ‖v‖ ^ 2) (congrArg (negPart hk) h)
    have hnp := modelHandleRoundMap_negPart_norm_sq hk ε r δ θ (le_of_lt hε) p
    have hnp' := modelHandleRoundMap_negPart_norm_sq hk ε r δ θ (le_of_lt hε) p'
    rw [hnp, hnp'] at hnorm
    dsimp [t, t', a, a', b, b']
    exact hnorm
  have hq : modelRoundCapQ ε r δ θ a b = modelRoundCapQ ε r δ θ a' b' := by
    have hnorms : ‖posPart hk (modelHandleRoundMap hk ε r δ θ p)‖ ^ 2 =
        ‖posPart hk (modelHandleRoundMap hk ε r δ θ p')‖ ^ 2 := by
      exact congrArg (fun v : EuclideanSpace ℝ (Fin (n - k)) => ‖v‖ ^ 2) (congrArg (posPart hk) h)
    have hqn := modelHandleRoundMap_posPart_norm_sq hk ε r δ θ hε hδ hθ hδr hθr hr p
    have hqn' := modelHandleRoundMap_posPart_norm_sq hk ε r δ θ hε hδ hθ hδr hθr hr p'
    rw [hqn, hqn'] at hnorms
    dsimp [a, a', b, b']
    exact hnorms
  have ht_le : t ≤ r ^ 2 + 2 * ε := by
    have h1 : 0 ≤ 2 * ε + r ^ 2 * b := by nlinarith only [hε, hb0]
    have h2 : 2 * ε + r ^ 2 * b ≤ 2 * ε + r ^ 2 := by nlinarith only [hb1]
    have h3 : (2 * ε + r ^ 2 * b) * a ≤ (2 * ε + r ^ 2) * a :=
      mul_le_mul_of_nonneg_right h2 ha0
    have h4 : (2 * ε + r ^ 2) * a ≤ 2 * ε + r ^ 2 := by
      have h5 : 0 ≤ 2 * ε + r ^ 2 := by nlinarith only [hε]
      exact mul_le_of_le_one_right h5 ha1
    dsimp [t]
    nlinarith only [h3, h4]
  by_cases ht0 : t = 0
  · have ha_eq0 : a = 0 := by
      have hmain : (2 * ε + r ^ 2 * b) * a = 0 := by
        simpa [t] using ht0
      exact (mul_eq_zero.mp hmain).resolve_left (ne_of_gt hc0)
    have ha_eq0' : a' = 0 := by
      have ht'0 : t' = 0 := by
        rw [← ht]
        exact ht0
      have hmain : (2 * ε + r ^ 2 * b') * a' = 0 := by
        simpa [t'] using ht'0
      exact (mul_eq_zero.mp hmain).resolve_left (ne_of_gt hc0')
    have hu0 : ‖(p.1 : EuclideanSpace ℝ (Fin k))‖ = 0 := by
      have hsq : ‖(p.1 : EuclideanSpace ℝ (Fin k))‖ ^ 2 = 0 := by
        simpa [a] using ha_eq0
      exact sq_eq_zero_iff.mp hsq
    have hu0' : ‖(p'.1 : EuclideanSpace ℝ (Fin k))‖ = 0 := by
      have hsq : ‖(p'.1 : EuclideanSpace ℝ (Fin k))‖ ^ 2 = 0 := by
        simpa [a'] using ha_eq0'
      exact sq_eq_zero_iff.mp hsq
    exact modelHandleRoundMap_injective_cocore hk ε r δ θ hε hδ hθ hδr hθr hr p p' h hu0 hu0'
  · have htpos : 0 < t := by
      have hle : 0 ≤ t := by
        have h1 : 0 ≤ 2 * ε + r ^ 2 * b := by nlinarith only [hε, hb0]
        simpa [t] using mul_nonneg h1 ha0
      exact lt_of_le_of_ne hle (Ne.symm ht0)
    by_cases htop : t = r ^ 2 + 2 * ε
    · have htop_unp : (2 * ε + r ^ 2 * b) * a = r ^ 2 + 2 * ε := by
        dsimp [t] at htop
        exact htop
      have htop_pr : (2 * ε + r ^ 2 * b') * a' = r ^ 2 + 2 * ε := by
        have hteq : t = (2 * ε + r ^ 2 * b') * a' := by
          simpa [t'] using ht
        rw [← hteq]
        exact htop
      have hpair := modelHandleRoundMap_injective_top (hε := hε) (hr := hr)
        (a := a) (b := b) (ha0 := ha0) (ha1 := ha1) (hb1 := hb1) (ht := htop_unp)
      have hpair' := modelHandleRoundMap_injective_top (hε := hε) (hr := hr)
        (a := a') (b := b') (ha0 := ha0') (ha1 := ha1') (hb1 := hb1') (ht := htop_pr)
      have ha_eq : a = a' := by
        rw [hpair.1, hpair'.1]
      have hb_eq : b = b' := by
        rw [hpair.2, hpair'.2]
      exact modelHandleRoundMap_injective_of_eq hk ε r δ θ hε hδ hθ hδr hθr hr p p' h
        (by simpa [b, b'] using hb_eq)
    · have ht_lt : t < r ^ 2 + 2 * ε := lt_of_le_of_ne ht_le htop
      have ha_pos : 0 < a := by
        have ht_eq : (2 * ε + r ^ 2 * b) * a = t := by
          dsimp [t]
        by_contra hz
        have hle : a ≤ 0 := le_of_not_gt hz
        have hnonpos : (2 * ε + r ^ 2 * b) * a ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (le_of_lt hc0) hle
        have hpos : 0 < (2 * ε + r ^ 2 * b) * a := by
          rw [ht_eq]
          exact htpos
        exact (not_lt_of_ge hnonpos) hpos
      have ha'_pos : 0 < a' := by
        have ht_eq : (2 * ε + r ^ 2 * b') * a' = t := by
          simpa [t'] using ht.symm
        by_contra hz
        have hle : a' ≤ 0 := le_of_not_gt hz
        have hnonpos : (2 * ε + r ^ 2 * b') * a' ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (le_of_lt hc0') hle
        have hpos : 0 < (2 * ε + r ^ 2 * b') * a' := by
          rw [ht_eq]
          exact htpos
        exact (not_lt_of_ge hnonpos) hpos
      by_cases hlow : t < 2 * ε
      · have hq1 : modelRoundCapQ ε r δ θ a b = r ^ 2 * b := by
          exact modelRoundCapQ_eq_r2b_of_t_lt hε hδ hθ hδr hθr hr ha_pos hb0 ht_lt htpos
            (le_of_lt hlow) (by dsimp [t])
        have hq1' : modelRoundCapQ ε r δ θ a' b' = r ^ 2 * b' := by
          exact modelRoundCapQ_eq_r2b_of_t_lt hε hδ hθ hδr hθr hr ha'_pos hb0' ht_lt htpos
            (le_of_lt hlow) (by simpa [t'] using ht)
        have hrb : r ^ 2 * b = r ^ 2 * b' := by
          rw [← hq1, ← hq1']
          exact hq
        have hb_eq : b = b' := by
          exact (mul_left_cancel₀ (by
            intro hz
            nlinarith only [sq_pos_of_pos hr, hz])) hrb
        have ha_eq : a = a' := by
          have hmain : (2 * ε + r ^ 2 * b) * a = (2 * ε + r ^ 2 * b') * a' := by
            dsimp [t, t'] at ht
            exact ht
          rw [hb_eq] at hmain
          exact (mul_left_cancel₀ (ne_of_gt hc0')) hmain
        exact modelHandleRoundMap_injective_of_eq hk ε r δ θ hε hδ hθ hδr hθr hr p p' h
          (by simpa [b, b'] using hb_eq)
      · have hφ : modelRoundCapInterp ε r a b = modelRoundCapInterp ε r a' b' := by
          exact modelRoundCapInterp_eq_of_modelRoundCapQ_eq (hδ := hδ) (hθ := hθ) (hδr := hδr)
            (a₁ := a) (a₂ := a') (b₁ := b) (b₂ := b') (t := t) (ht0 := ht_lt)
            (ht₁ := by dsimp [t]) (ht₂ := by simpa [t'] using ht) (hq := hq)
        have ha_eq : a = a' := by
          exact modelRoundCapInterp_injective_fixed_t (hε := hε) (hr := hr)
            (a₁ := a) (a₂ := a') (b₁ := b) (b₂ := b') (t := t)
            (ha1₀ := ha_pos) (ha2₀ := ha'_pos) (hb1₀ := hb0) (hb2₀ := hb0')
            (ht0 := ht_lt) (htpos := htpos) (ht₁ := by dsimp [t])
            (ht₂ := by simpa [t'] using ht) (hφ := hφ)
        have hb_eq : b = b' := by
          have hmain : (2 * ε + r ^ 2 * b) * a = (2 * ε + r ^ 2 * b') * a' := by
            dsimp [t, t'] at ht
            exact ht
          rw [ha_eq] at hmain
          have hcoef : 2 * ε + r ^ 2 * b = 2 * ε + r ^ 2 * b' :=
            (mul_right_cancel₀ (ne_of_gt ha'_pos)) hmain
          have hrb : r ^ 2 * b = r ^ 2 * b' := add_left_cancel hcoef
          exact (mul_left_cancel₀ (by
            intro hz
            nlinarith only [sq_pos_of_pos hr, hz])) hrb
        exact modelHandleRoundMap_injective_of_eq hk ε r δ θ hε hδ hθ hδr hθr hr p p' h
          (by simpa [b, b'] using hb_eq)

theorem modelRoundCapQ_pos_at_handle {ε r δ θ a b : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hθ : 0 < θ) (hδr : δ < r ^ 2) (hθr : θ < r ^ 2) (hr : 0 < r) (ha0 : 0 ≤ a)
    (ha1 : a < 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (hb : 0 < b) :
    0 < modelRoundCapQ ε r δ θ a b := by
  by_cases hb' : b < 1
  · exact modelRoundCapQ_pos_of_b_pos hε hδ hθ hδr hθr hr ha0 (le_of_lt ha1) hb0 hb1 hb
  · have hbeq : b = 1 := le_antisymm hb1 (le_of_not_gt hb')
    have hane : a ≠ 1 := by linarith [ha1]
    have hq := modelRoundCapQ_eq_smoothCap_of_eq_one (ε := ε) (r := r) (δ := δ) (θ := θ)
      (a := a) (b := b) hbeq hane
    rw [hq]
    exact smoothCap_pos hδ hδr

noncomputable def modelHandleRoundMapAmbient {n k : ℕ} (hk : k ≤ n) (ε r δ θ : ℝ)
    (p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (n - k))) : MorseModel n :=
  recombine hk
    (Real.sqrt (2 * ε + r ^ 2 * ‖p.2‖ ^ 2) • p.1)
    ((Real.sqrt (modelRoundCapQ ε r δ θ (‖p.1‖ ^ 2) (‖p.2‖ ^ 2)) / ‖p.2‖) • p.2)

theorem modelHandleRoundMap_eq_ambient {n k : ℕ} (hk : k ≤ n) (ε r δ θ : ℝ)
    (p : StandardHandle k (n - k)) :
    modelHandleRoundMap hk ε r δ θ p =
      modelHandleRoundMapAmbient hk ε r δ θ
        (⟨(p.1 : EuclideanSpace ℝ (Fin k)), (p.2 : EuclideanSpace ℝ (Fin (n - k)))⟩) := by
  rfl

private theorem contDiffOn_recombine_handle {n k : ℕ} (hk : k ≤ n)
    (s : Set (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (n - k))))
    (f g : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (n - k)) → ℝ)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f s) (hg : ContDiffOn ℝ (⊤ : ℕ∞) g s) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (n - k)) =>
        recombine hk (f p • p.1) (g p • p.2)) s := by
  rw [contDiffOn_pi]
  intro i
  by_cases hi : i.val < k
  · have hcoord : (fun p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (n - k)) =>
        recombine hk (f p • p.1) (g p • p.2) i) =
        fun p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (n - k)) => f p * p.1 ⟨i.val, hi⟩ := by
      funext p
      have hneq : i = negIdx hk ⟨i.val, hi⟩ := by
        apply Fin.ext
        rfl
      conv_lhs => rw [hneq]
      rw [recombine_negPart hk (f p • p.1) (g p • p.2) ⟨i.val, hi⟩]
      rfl
    rw [hcoord]
    exact hf.mul (by fun_prop : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (n - k)) => p.1 ⟨i.val, hi⟩) s)
  · have hi' : i.val - k < n - k := by omega
    have hcoord : (fun p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (n - k)) =>
        recombine hk (f p • p.1) (g p • p.2) i) =
        fun p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (n - k)) => g p * p.2 ⟨i.val - k, hi'⟩ := by
      funext p
      have hneq : i = posIdx hk ⟨i.val - k, hi'⟩ := by
        apply Fin.ext
        dsimp [posIdx]
        omega
      conv_lhs => rw [hneq]
      rw [recombine_posPart hk (f p • p.1) (g p • p.2) ⟨i.val - k, hi'⟩]
      rfl
    rw [hcoord]
    exact hg.mul (by fun_prop : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (n - k)) => p.2 ⟨i.val - k, hi'⟩) s)

theorem contDiffOn_modelHandleRoundMap_ambient_closed {n k : ℕ} (hk : k ≤ n) (ε r δ θ : ℝ)
    (hε : 0 < ε) (hδ : 0 < δ) (hθ : 0 < θ) (hδr : δ < r ^ 2) (hθr : θ < r ^ 2) (hr : 0 < r) :
    ContDiffOn ℝ (⊤ : ℕ∞) (modelHandleRoundMapAmbient hk ε r δ θ)
      {p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (n - k)) |
        ‖p.1‖ ≤ 1 ∧ ‖p.2‖ ≤ 1} := by
  let S : Set (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (n - k))) :=
    {p | ‖p.1‖ ≤ 1 ∧ ‖p.2‖ ≤ 1}
  let S_pos : Set (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (n - k))) :=
    {p | 0 < ‖p.2‖}
  let S_flat : Set (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (n - k))) :=
    {p | ‖p.2‖ ^ 2 < 1 - δ / r ^ 2 ∧ ‖p.2‖ ^ 2 < 1 - θ / r ^ 2}
  have hA : ContDiff ℝ (⊤ : ℕ∞) (fun x : EuclideanSpace ℝ (Fin k) => ‖x‖ ^ 2) := by
    rw [show (fun x : EuclideanSpace ℝ (Fin k) => ‖x‖ ^ 2) = fun x => ∑ i : Fin k, (x i) ^ 2 by
      funext x
      exact EuclideanSpace.real_norm_sq_eq x]
    fun_prop
  have hB : ContDiff ℝ (⊤ : ℕ∞) (fun y : EuclideanSpace ℝ (Fin (n - k)) => ‖y‖ ^ 2) := by
    rw [show (fun y : EuclideanSpace ℝ (Fin (n - k)) => ‖y‖ ^ 2) = fun y => ∑ j : Fin (n - k), (y j) ^ 2 by
      funext y
      exact EuclideanSpace.real_norm_sq_eq y]
    fun_prop
  have hAOn : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (n - k)) => ‖p.1‖ ^ 2) Set.univ :=
    hA.comp (by fun_prop : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (n - k)) => p.1)) |>.contDiffOn
  have hBOn : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (n - k)) => ‖p.2‖ ^ 2) Set.univ :=
    hB.comp (by fun_prop : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (n - k)) => p.2)) |>.contDiffOn
  have hpairOn : ContDiffOn ℝ (⊤ : ℕ∞)
      (Prod.map (fun x : EuclideanSpace ℝ (Fin k) => ‖x‖ ^ 2)
        (fun y : EuclideanSpace ℝ (Fin (n - k)) => ‖y‖ ^ 2)) Set.univ :=
    ContDiff.prodMap hA hB |>.contDiffOn
  have hpair_pos : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (n - k)) => (‖p.1‖ ^ 2, ‖p.2‖ ^ 2))
      (S ∩ S_pos) := by
    change ContDiffOn ℝ (⊤ : ℕ∞)
      (Prod.map (fun x : EuclideanSpace ℝ (Fin k) => ‖x‖ ^ 2)
        (fun y : EuclideanSpace ℝ (Fin (n - k)) => ‖y‖ ^ 2)) (S ∩ S_pos)
    exact hpairOn.mono (by intro p hp; trivial)
  have hsq₁ : ∀ p ∈ S ∩ S_pos, ‖p.1‖ ^ 2 ≤ 1 := by
    intro p hp
    have hnon : 0 ≤ ‖p.1‖ := norm_nonneg _
    have hneg : (-1 : ℝ) ≤ ‖p.1‖ := by linarith [hnon]
    simpa using sq_le_sq' hneg hp.1.1
  have hsq₂ : ∀ p ∈ S ∩ S_pos, ‖p.2‖ ^ 2 ≤ 1 := by
    intro p hp
    have hnon : 0 ≤ ‖p.2‖ := norm_nonneg _
    have hneg : (-1 : ℝ) ≤ ‖p.2‖ := by linarith [hnon]
    simpa using sq_le_sq' hneg hp.1.2
  have hmaps : Set.MapsTo
      (fun p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (n - k)) => (‖p.1‖ ^ 2, ‖p.2‖ ^ 2))
      (S ∩ S_pos) {q : ℝ × ℝ | 0 ≤ q.1 ∧ q.1 ≤ 1 ∧ 0 ≤ q.2 ∧ q.2 ≤ 1} := by
    intro p hp
    exact ⟨sq_nonneg _, hsq₁ p hp, sq_nonneg _, hsq₂ p hp⟩
  have hq : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (n - k)) =>
        modelRoundCapQ ε r δ θ (‖p.1‖ ^ 2) (‖p.2‖ ^ 2)) (S ∩ S_pos) :=
    (contDiffOn_modelRoundCapQ_closed hε hθ hδ hδr hθr).comp hpair_pos hmaps
  have hqpos : ∀ p ∈ S ∩ S_pos, modelRoundCapQ ε r δ θ (‖p.1‖ ^ 2) (‖p.2‖ ^ 2) ≠ 0 := by
    intro p hp
    have ha0 : 0 ≤ ‖p.1‖ ^ 2 := sq_nonneg _
    have ha1 : ‖p.1‖ ^ 2 ≤ 1 := hsq₁ p hp
    have hb0 : 0 ≤ ‖p.2‖ ^ 2 := sq_nonneg _
    have hb1 : ‖p.2‖ ^ 2 ≤ 1 := hsq₂ p hp
    have hb : 0 < ‖p.2‖ ^ 2 := sq_pos_of_pos hp.2
    exact ne_of_gt (modelRoundCapQ_pos_of_b_pos hε hδ hθ hδr hθr hr ha0 ha1 hb0 hb1 hb)
  have hsqrt : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (n - k)) =>
        Real.sqrt (modelRoundCapQ ε r δ θ (‖p.1‖ ^ 2) (‖p.2‖ ^ 2))) (S ∩ S_pos) :=
    hq.sqrt hqpos
  have hnorm : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (n - k)) => ‖p.2‖) (S ∩ S_pos) := by
    have hcont : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (n - k)) => p.2) (S ∩ S_pos) := by
      fun_prop
    refine ContDiffOn.norm ℝ hcont ?_
    intro p hp
    exact (norm_ne_zero_iff.mp (ne_of_gt hp.2))
  have hdiv : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (n - k)) =>
        Real.sqrt (modelRoundCapQ ε r δ θ (‖p.1‖ ^ 2) (‖p.2‖ ^ 2)) / ‖p.2‖) (S ∩ S_pos) :=
    hsqrt.div hnorm (by
      intro p hp
      exact ne_of_gt hp.2)
  have hsqrtArg_pos : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (n - k)) =>
        Real.sqrt (2 * ε + r ^ 2 * ‖p.2‖ ^ 2)) (S ∩ S_pos) := by
    have harg : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (n - k)) =>
          2 * ε + r ^ 2 * ‖p.2‖ ^ 2) (S ∩ S_pos) :=
      (contDiff_const : ContDiff ℝ (⊤ : ℕ∞)
        (fun _p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (n - k)) => 2 * ε)).contDiffOn.add
        ((contDiff_const : ContDiff ℝ (⊤ : ℕ∞)
          (fun _p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (n - k)) => r ^ 2)).contDiffOn.mul
          (hBOn.mono (by intro p hp; trivial)))
    exact harg.sqrt (by
      intro p hp
      have hpos : 0 < 2 * ε + r ^ 2 * ‖p.2‖ ^ 2 := by nlinarith only [hε, sq_nonneg (‖p.2‖ : ℝ)]
      exact ne_of_gt hpos)
  have hSpos : ContDiffOn ℝ (⊤ : ℕ∞) (modelHandleRoundMapAmbient hk ε r δ θ) (S ∩ S_pos) := by
    have hraw := contDiffOn_recombine_handle hk (S ∩ S_pos)
      (fun p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (n - k)) =>
        Real.sqrt (2 * ε + r ^ 2 * ‖p.2‖ ^ 2))
      (fun p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (n - k)) =>
        Real.sqrt (modelRoundCapQ ε r δ θ (‖p.1‖ ^ 2) (‖p.2‖ ^ 2)) / ‖p.2‖)
      hsqrtArg_pos hdiv
    exact hraw.congr fun _ _ => rfl
  have hsqrtArg_flat : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (n - k)) =>
        Real.sqrt (2 * ε + r ^ 2 * ‖p.2‖ ^ 2)) (S ∩ S_flat) := by
    have harg : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (n - k)) =>
          2 * ε + r ^ 2 * ‖p.2‖ ^ 2) (S ∩ S_flat) :=
      (contDiff_const : ContDiff ℝ (⊤ : ℕ∞)
        (fun _p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (n - k)) => 2 * ε)).contDiffOn.add
        ((contDiff_const : ContDiff ℝ (⊤ : ℕ∞)
          (fun _p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (n - k)) => r ^ 2)).contDiffOn.mul
          (hBOn.mono (by intro p hp; trivial)))
    exact harg.sqrt (by
      intro p hp
      have hpos : 0 < 2 * ε + r ^ 2 * ‖p.2‖ ^ 2 := by nlinarith only [hε, sq_nonneg (‖p.2‖ : ℝ)]
      exact ne_of_gt hpos)
  have hconst_flat : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun _p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (n - k)) => r) (S ∩ S_flat) :=
    (contDiff_const : ContDiff ℝ (⊤ : ℕ∞)
      (fun _p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (n - k)) => r)).contDiffOn
  have hSflat : ContDiffOn ℝ (⊤ : ℕ∞) (modelHandleRoundMapAmbient hk ε r δ θ) (S ∩ S_flat) := by
    have hmain : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (n - k)) =>
          recombine hk (Real.sqrt (2 * ε + r ^ 2 * ‖p.2‖ ^ 2) • p.1) (r • p.2)) (S ∩ S_flat) :=
      contDiffOn_recombine_handle hk (S ∩ S_flat)
        (fun p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (n - k)) =>
          Real.sqrt (2 * ε + r ^ 2 * ‖p.2‖ ^ 2))
        (fun _p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (n - k)) => r)
        hsqrtArg_flat hconst_flat
    refine ContDiffOn.congr (s := S ∩ S_flat) hmain ?_
    intro p hp
    dsimp [modelHandleRoundMapAmbient]
    have hqflat : modelRoundCapQ ε r δ θ (‖p.1‖ ^ 2) (‖p.2‖ ^ 2) = r ^ 2 * ‖p.2‖ ^ 2 := by
      refine modelRoundCapQ_eq_r2b_of_flat hε hδ hθ hr ?_ ?_ hp.2.1 hp.2.2
      · have hnon : 0 ≤ ‖p.1‖ := norm_nonneg _
        have hneg : (-1 : ℝ) ≤ ‖p.1‖ := by linarith [hnon]
        simpa using sq_le_sq' hneg hp.1.1
      · exact sq_nonneg (‖p.2‖ : ℝ)
    have hposEq : (Real.sqrt (modelRoundCapQ ε r δ θ (‖p.1‖ ^ 2) (‖p.2‖ ^ 2)) / ‖p.2‖) • p.2 = r • p.2 := by
      by_cases hv : p.2 = 0
      · simp [hv]
      · have hnorm_ne : ‖p.2‖ ≠ 0 := norm_ne_zero_iff.mpr hv
        have hsqrt : Real.sqrt (r ^ 2 * ‖p.2‖ ^ 2) = r * ‖p.2‖ := by
          have hrew : (r * ‖p.2‖) ^ 2 = r ^ 2 * ‖p.2‖ ^ 2 := by ring
          have hsq : Real.sqrt ((r * ‖p.2‖) ^ 2) = |r * ‖p.2‖| := Real.sqrt_sq_eq_abs _
          rw [← hrew]
          rw [hsq]
          rw [abs_of_nonneg (mul_nonneg (le_of_lt hr) (norm_nonneg _))]
        have hmain : Real.sqrt (modelRoundCapQ ε r δ θ (‖p.1‖ ^ 2) (‖p.2‖ ^ 2)) / ‖p.2‖ = r := by
          rw [hqflat, hsqrt]
          field_simp [hnorm_ne]
        rw [hmain]
    rw [hposEq]
  have hSpos_open : IsOpen S_pos := by
    dsimp [S_pos]
    exact IsOpen.preimage (continuous_norm.comp continuous_snd) isOpen_Ioi
  have hSflat_open : IsOpen S_flat := by
    dsimp [S_flat]
    exact (IsOpen.preimage (continuous_norm.comp continuous_snd |>.pow 2) isOpen_Iio).inter
      (IsOpen.preimage (continuous_norm.comp continuous_snd |>.pow 2) isOpen_Iio)
  intro p hp
  by_cases hv : p.2 = 0
  · have hpflat : p ∈ S ∩ S_flat := by
      constructor
      · exact hp
      constructor
      · have hpos : 0 < 1 - δ / r ^ 2 := by
          have hdiv : δ / r ^ 2 < 1 := (div_lt_one (sq_pos_of_pos hr)).mpr hδr
          linarith
        rw [hv]
        norm_num
        linarith [hpos]
      · have hpos : 0 < 1 - θ / r ^ 2 := by
          have hdiv : θ / r ^ 2 < 1 := (div_lt_one (sq_pos_of_pos hr)).mpr hθr
          linarith
        rw [hv]
        norm_num
        linarith [hpos]
    have hmem : S ∩ S_flat ∈ nhdsWithin p S := by
      rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
      refine ⟨S_flat, hSflat_open.mem_nhds hpflat.2, ?_⟩
      intro x hx
      exact ⟨hx.2, hx.1⟩
    exact (hSflat.contDiffWithinAt hpflat).mono_of_mem_nhdsWithin hmem
  · have hp2ne : ‖p.2‖ ≠ 0 := by
      intro h
      exact hv (norm_eq_zero.mp h)
    have hp2pos : 0 < ‖p.2‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hp2ne)
    have hppos : p ∈ S ∩ S_pos := by
      exact ⟨hp, hp2pos⟩
    have hmem : S ∩ S_pos ∈ nhdsWithin p S := by
      rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
      refine ⟨S_pos, hSpos_open.mem_nhds hp2pos, ?_⟩
      intro x hx
      exact ⟨hx.2, hx.1⟩
    exact (hSpos.contDiffWithinAt hppos).mono_of_mem_nhdsWithin hmem

end CellAttachment

end
end DifferentialGeometry.Topology.Morse
