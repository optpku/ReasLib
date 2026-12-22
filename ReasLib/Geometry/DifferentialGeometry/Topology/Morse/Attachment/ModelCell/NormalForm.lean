/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Topology.Morse.NormalForm.Local
import ReasLib.Geometry.DifferentialGeometry.Topology.Attachment.Basic
import ReasLib.Geometry.DifferentialGeometry.Topology.Handle.Defs
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! # Cells and handles in the Morse normal form

Split the quadratic form into negative and positive coordinates. Estimate the contraction
of the positive directions and describe the handle and its attaching region using the model flow. -/

namespace DifferentialGeometry.Topology.Morse

open Filter
open DifferentialGeometry.Topology.Handle
open scoped _root_.Topology

noncomputable section

namespace CellAttachment

def negIdx {n k : ℕ} (hk : k ≤ n) (i : Fin k) : Fin n :=
  Fin.castLE hk i

def posIdx {n k : ℕ} (hk : k ≤ n) (j : Fin (n - k)) : Fin n :=
  ⟨k + j, by omega⟩

def morseNormalForm {n k : ℕ} (hk : k ≤ n) (c : ℝ) (y : MorseModel n) : ℝ :=
  c + (1 / 2) * (∑ i : Fin k, - (y (negIdx hk i)) ^ 2 +
    ∑ j : Fin (n - k), (y (posIdx hk j)) ^ 2)

def cellMap {n k : ℕ} (r : ℝ) (x : EuclideanSpace ℝ (Fin k)) :
    MorseModel n :=
  fun i => if h : i.val < k then r * x ⟨i.val, h⟩ else 0

theorem cellMap_negIdx {n k : ℕ} (hk : k ≤ n) (ε : ℝ)
    (x : EuclideanSpace ℝ (Fin k)) (i : Fin k) :
    cellMap ε x (negIdx hk i) = ε * x i := by
  dsimp [cellMap, negIdx]
  simp [i.isLt]

theorem cellMap_posIdx {n k : ℕ} (hk : k ≤ n) (ε : ℝ)
    (x : EuclideanSpace ℝ (Fin k)) (j : Fin (n - k)) :
    cellMap ε x (posIdx hk j) = 0 := by
  dsimp [cellMap, posIdx]
  rw [dite_eq_right]
  omega

theorem morseNormalForm_cellMap {n k : ℕ} (hk : k ≤ n) (c ε : ℝ)
    (x : EuclideanSpace ℝ (Fin k)) :
    morseNormalForm hk c (cellMap ε x) = c + (1 / 2) * (-(ε ^ 2) * ‖x‖ ^ 2) := by
  dsimp [morseNormalForm]
  have hneg : (∑ i : Fin k, - (cellMap ε x (negIdx hk i)) ^ 2) = -(ε ^ 2) * ‖x‖ ^ 2 := by
    calc
      (∑ i : Fin k, - (cellMap ε x (negIdx hk i)) ^ 2)
          = ∑ i : Fin k, - (ε * x i) ^ 2 := by
            apply Finset.sum_congr rfl
            intro i hi
            rw [cellMap_negIdx]
      _ = -(ε ^ 2) * ∑ i : Fin k, (x i) ^ 2 := by
        rw [Finset.sum_neg_distrib]
        rw [Finset.mul_sum]
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro i hi
        rw [mul_pow]
        ring
      _ = -(ε ^ 2) * ‖x‖ ^ 2 := by
        congr 1
        exact (EuclideanSpace.real_norm_sq_eq x).symm
  have hpos : (∑ j : Fin (n - k), (cellMap ε x (posIdx hk j)) ^ 2) = 0 := by
    simp [cellMap_posIdx]
  rw [hneg, hpos]
  ring

def attachMap {n k : ℕ} (hk : k ≤ n) (c ε : ℝ) (hε : 0 ≤ ε) (x : CellBoundary k) :
    sublevel (morseNormalForm hk c) (c - ε) :=
  ⟨cellMap (Real.sqrt (2 * ε)) (x : EuclideanSpace ℝ (Fin k)), by
    have hnorm : ‖(x : EuclideanSpace ℝ (Fin k))‖ = 1 := x.2
    have hf : morseNormalForm hk c (cellMap (Real.sqrt (2 * ε)) (x : EuclideanSpace ℝ (Fin k))) =
        c + (1 / 2) * (-((Real.sqrt (2 * ε)) ^ 2) * ‖(x : EuclideanSpace ℝ (Fin k))‖ ^ 2) := by
      rw [morseNormalForm_cellMap]
    have hsq : (Real.sqrt (2 * ε)) ^ 2 = 2 * ε := by
      rw [Real.sq_sqrt (by positivity : 0 ≤ 2 * ε)]
    have hle : c + (1 / 2) * (-((Real.sqrt (2 * ε)) ^ 2) * ‖(x : EuclideanSpace ℝ (Fin k))‖ ^ 2) ≤ c - ε := by
      rw [hsq, hnorm]
      ring_nf
      exact le_rfl
    simpa [sublevel] using hf.trans_le hle⟩

theorem cellMap_mem_sublevel_upper {n k : ℕ} (hk : k ≤ n) (c ε : ℝ)
    (x : ClosedCell k) (hε : 0 ≤ ε) :
    cellMap (Real.sqrt (2 * ε)) (x : EuclideanSpace ℝ (Fin k)) ∈
      sublevel (morseNormalForm hk c) (c + ε) := by
  change morseNormalForm hk c (cellMap (Real.sqrt (2 * ε)) (x : EuclideanSpace ℝ (Fin k))) ≤ c + ε
  have hnorm : ‖(x : EuclideanSpace ℝ (Fin k))‖ ≤ 1 := x.2
  have hf := morseNormalForm_cellMap hk c (Real.sqrt (2 * ε)) (x : EuclideanSpace ℝ (Fin k))
  rw [hf]
  have hsq : (Real.sqrt (2 * ε)) ^ 2 = 2 * ε := by
    rw [Real.sq_sqrt (by positivity : 0 ≤ 2 * ε)]
  have hle : (1 / 2 : ℝ) * (-((Real.sqrt (2 * ε)) ^ 2) * ‖(x : EuclideanSpace ℝ (Fin k))‖ ^ 2) ≤ ε := by
    rw [hsq]
    nlinarith only [hε, sq_nonneg ‖(x : EuclideanSpace ℝ (Fin k))‖]
  linarith

def negPart {n k : ℕ} (hk : k ≤ n) (y : MorseModel n) : EuclideanSpace ℝ (Fin k) :=
  WithLp.toLp 2 (fun i : Fin k => y (negIdx hk i))

def posPart {n k : ℕ} (hk : k ≤ n) (y : MorseModel n) : EuclideanSpace ℝ (Fin (n - k)) :=
  WithLp.toLp 2 (fun j : Fin (n - k) => y (posIdx hk j))

theorem negPart_top {n : ℕ} (y : MorseModel n) :
    (negPart (le_rfl : n ≤ n) y : EuclideanSpace ℝ (Fin n)) = y := by
  funext i
  rfl

theorem posPart_top {n : ℕ} (y : MorseModel n) :
    posPart (le_rfl : n ≤ n) y = (0 : EuclideanSpace ℝ (Fin (n - n))) := by
  ext i
  have hn : n - n = 0 := Nat.sub_self n
  have hi : i.1 < 0 := by simpa [hn] using i.isLt
  exact False.elim (Nat.not_lt_zero i.1 hi)

theorem negPart_bot {n : ℕ} (y : MorseModel n) :
    negPart (Nat.zero_le n) y = (0 : EuclideanSpace ℝ (Fin 0)) := by
  ext i
  exact False.elim (Nat.not_lt_zero i.1 i.isLt)

theorem posPart_bot {n : ℕ} (y : MorseModel n) :
    (posPart (Nat.zero_le n) y : EuclideanSpace ℝ (Fin n)) = y := by
  ext i
  change y (posIdx (Nat.zero_le n) i) = y i
  congr 1
  apply Fin.ext
  simp [posIdx]

def recombine {n k : ℕ} (hk : k ≤ n) (a : EuclideanSpace ℝ (Fin k))
    (b : EuclideanSpace ℝ (Fin (n - k))) : MorseModel n :=
  fun i => if h : i.val < k then a ⟨i.val, h⟩ else b ⟨i.val - k, by
    have hkle : k ≤ i.val := le_of_not_gt h
    have hi : i.val < n := i.isLt
    omega⟩

theorem recombine_negPart {n k : ℕ} (hk : k ≤ n) (a : EuclideanSpace ℝ (Fin k))
    (b : EuclideanSpace ℝ (Fin (n - k))) (i : Fin k) :
    recombine hk a b (negIdx hk i) = a i := by
  dsimp [recombine, negIdx]
  simp [i.isLt]

theorem recombine_posPart {n k : ℕ} (hk : k ≤ n) (a : EuclideanSpace ℝ (Fin k))
    (b : EuclideanSpace ℝ (Fin (n - k))) (j : Fin (n - k)) :
    recombine hk a b (posIdx hk j) = b j := by
  dsimp [recombine, posIdx]
  rw [dite_eq_right (by omega : ¬ k + (j : ℕ) < k)]
  apply congrArg b.ofLp
  apply Fin.ext
  simp

theorem recombine_top {n : ℕ} (a : EuclideanSpace ℝ (Fin n))
    (b : EuclideanSpace ℝ (Fin (n - n))) :
    recombine (le_rfl : n ≤ n) a b = a := by
  funext i
  dsimp [recombine]
  rw [dite_eq_left i.isLt]

theorem recombine_bot {n : ℕ} (a : EuclideanSpace ℝ (Fin 0))
    (b : EuclideanSpace ℝ (Fin n)) :
    recombine (Nat.zero_le n) a b = b := by
  funext i
  dsimp [recombine]

theorem recombine_decompose {n k : ℕ} (hk : k ≤ n) (y : MorseModel n) :
    recombine hk (negPart hk y) (posPart hk y) = y := by
  funext i
  by_cases h : i.val < k
  · have hi : i = negIdx hk ⟨i.val, h⟩ := by
      apply Fin.ext
      rfl
    calc
      recombine hk (negPart hk y) (posPart hk y) i
          = recombine hk (negPart hk y) (posPart hk y) (negIdx hk ⟨i.val, h⟩) := by rw [← hi]
      _ = negPart hk y ⟨i.val, h⟩ := recombine_negPart hk (negPart hk y) (posPart hk y) ⟨i.val, h⟩
      _ = y i := by
        have hi' : negIdx hk ⟨i.val, h⟩ = i := hi.symm
        change y (negIdx hk ⟨i.val, h⟩) = y i
        rw [hi']
  · have hi : i = posIdx hk ⟨i.val - k, by
        have hkle : k ≤ i.val := le_of_not_gt h
        have hi' : i.val < n := i.isLt
        omega⟩ := by
      apply Fin.ext
      have hkle : k ≤ i.val := le_of_not_gt h
      change ↑i = k + (↑i - k)
      rw [Nat.add_sub_of_le hkle]
    calc
      recombine hk (negPart hk y) (posPart hk y) i
          = recombine hk (negPart hk y) (posPart hk y) (posIdx hk ⟨i.val - k, _⟩) := by
            rw [← hi]
      _ = posPart hk y ⟨i.val - k, _⟩ := recombine_posPart hk (negPart hk y) (posPart hk y) ⟨i.val - k, _⟩
      _ = y i := by
        have hi' : posIdx hk ⟨i.val - k, _⟩ = i := hi.symm
        change y (posIdx hk ⟨i.val - k, _⟩) = y i
        rw [hi']

theorem negPart_cellMap_apply {n k : ℕ} (hk : k ≤ n) (ε : ℝ)
    (u : EuclideanSpace ℝ (Fin k)) (i : Fin k) :
    negPart hk (cellMap ε u) i = ε * u i := by
  dsimp [negPart, cellMap, negIdx]
  simp [i.isLt]

theorem negPart_cellMap_norm_sq {n k : ℕ} (hk : k ≤ n) (ε : ℝ)
    (u : EuclideanSpace ℝ (Fin k)) :
    ‖negPart hk (cellMap ε u)‖ ^ 2 = ε ^ 2 * ‖u‖ ^ 2 := by
  calc
    ‖negPart hk (cellMap ε u)‖ ^ 2
        = ∑ i : Fin k, (negPart hk (cellMap ε u) i) ^ 2 := by
          rw [EuclideanSpace.real_norm_sq_eq (negPart hk (cellMap ε u))]
    _ = ∑ i : Fin k, (ε * u i) ^ 2 := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [negPart_cellMap_apply]
    _ = ε ^ 2 * ∑ i : Fin k, (u i) ^ 2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      rw [mul_pow]
    _ = ε ^ 2 * ‖u‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq u]

theorem morseNormalForm_recombine {n k : ℕ} (hk : k ≤ n) (c ε : ℝ)
    (u : EuclideanSpace ℝ (Fin k)) (v : EuclideanSpace ℝ (Fin (n - k))) :
    morseNormalForm hk c (recombine hk (negPart hk (cellMap ε u)) v) =
      c + (1 / 2) * (-(ε ^ 2) * ‖u‖ ^ 2 + ‖v‖ ^ 2) := by
  dsimp [morseNormalForm]
  have hneg : (∑ i : Fin k, - (recombine hk (negPart hk (cellMap ε u)) v (negIdx hk i)) ^ 2) =
      -(ε ^ 2) * ‖u‖ ^ 2 := by
    calc
      (∑ i : Fin k, - (recombine hk (negPart hk (cellMap ε u)) v (negIdx hk i)) ^ 2)
          = ∑ i : Fin k, - (negPart hk (cellMap ε u) i) ^ 2 := by
            apply Finset.sum_congr rfl
            intro i hi
            rw [recombine_negPart]
      _ = -((ε ^ 2) * ‖u‖ ^ 2) := by
        rw [Finset.sum_neg_distrib]
        congr 1
        rw [← EuclideanSpace.real_norm_sq_eq (negPart hk (cellMap ε u))]
        exact negPart_cellMap_norm_sq hk ε u
      _ = -(ε ^ 2) * ‖u‖ ^ 2 := by
        ring
  have hpos : (∑ j : Fin (n - k),
      (recombine hk (negPart hk (cellMap ε u)) v (posIdx hk j)) ^ 2) = ‖v‖ ^ 2 := by
    calc
      (∑ j : Fin (n - k), (recombine hk (negPart hk (cellMap ε u)) v (posIdx hk j)) ^ 2)
          = ∑ j : Fin (n - k), (v j) ^ 2 := by
            apply Finset.sum_congr rfl
            intro j hj
            rw [recombine_posPart]
      _ = ‖v‖ ^ 2 := by
        exact (EuclideanSpace.real_norm_sq_eq v).symm
  rw [hneg, hpos]

theorem morseNormalForm_recombine_cellMap {n k : ℕ} (hk : k ≤ n) (c ε : ℝ) (hε : 0 ≤ ε)
    (u : EuclideanSpace ℝ (Fin k)) (v : EuclideanSpace ℝ (Fin (n - k))) :
    morseNormalForm hk c (recombine hk (negPart hk (cellMap (Real.sqrt (2 * ε)) u)) v) =
      c + (1 / 2) * (-(2 * ε) * ‖u‖ ^ 2 + ‖v‖ ^ 2) := by
  rw [morseNormalForm_recombine hk c (Real.sqrt (2 * ε)) u v]
  have hsq : (Real.sqrt (2 * ε)) ^ 2 = 2 * ε := by
    rw [Real.sq_sqrt (by positivity : 0 ≤ 2 * ε)]
  rw [hsq]

theorem morseNormalForm_cocoreMap_boundary {n k : ℕ} (hk : k ≤ n) (c ε : ℝ) (hε : 0 ≤ ε)
    (u : EuclideanSpace ℝ (Fin k)) (hu : ‖u‖ = 1)
    (v : EuclideanSpace ℝ (Fin (n - k))) :
    morseNormalForm hk c (recombine hk (negPart hk (cellMap (Real.sqrt (2 * ε)) u)) v) =
      c - ε + (1 / 2) * ‖v‖ ^ 2 := by
  have hval := morseNormalForm_recombine_cellMap hk c ε hε u v
  rw [hval, hu]
  ring

theorem morseNormalForm_recombine_scaled {n k : ℕ} (hk : k ≤ n) (c ε r : ℝ) (hε : 0 ≤ ε)
    (u : EuclideanSpace ℝ (Fin k)) (v : EuclideanSpace ℝ (Fin (n - k))) :
    morseNormalForm hk c (recombine hk (negPart hk (cellMap (Real.sqrt (2 * ε)) u)) (r • v)) =
      c + (1 / 2) * (-(2 * ε) * ‖u‖ ^ 2 + r ^ 2 * ‖v‖ ^ 2) := by
  rw [morseNormalForm_recombine_cellMap hk c ε hε u (r • v)]
  have hnorm : ‖(r • v : EuclideanSpace ℝ (Fin (n - k)))‖ ^ 2 = r ^ 2 * ‖v‖ ^ 2 := by
    rw [norm_smul]
    rw [Real.norm_eq_abs]
    rw [mul_pow]
    rw [sq_abs]
  rw [hnorm]

theorem morseNormalForm_split {n k : ℕ} (hk : k ≤ n) (c : ℝ) (y : MorseModel n) :
    morseNormalForm hk c y =
      c + (1 / 2) * (‖posPart hk y‖ ^ 2 - ‖negPart hk y‖ ^ 2) := by
  dsimp [morseNormalForm]
  have hneg : (∑ i : Fin k, - (y (negIdx hk i)) ^ 2) = -‖negPart hk y‖ ^ 2 := by
    calc
      (∑ i : Fin k, - (y (negIdx hk i)) ^ 2) = -(∑ i : Fin k, (negPart hk y i) ^ 2) := by
        rw [Finset.sum_neg_distrib]
        congr 1
      _ = -‖negPart hk y‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq (negPart hk y)]
  have hpos : (∑ j : Fin (n - k), (y (posIdx hk j)) ^ 2) = ‖posPart hk y‖ ^ 2 := by
    calc
      (∑ j : Fin (n - k), (y (posIdx hk j)) ^ 2)
          = ∑ j : Fin (n - k), (posPart hk y j) ^ 2 := by
            apply Finset.sum_congr rfl
            intro j hj
            rfl
      _ = ‖posPart hk y‖ ^ 2 := by
        exact (EuclideanSpace.real_norm_sq_eq (posPart hk y)).symm
  rw [hneg, hpos]
  ring_nf

def spineMap {n k : ℕ} (hk : k ≤ n) (y : MorseModel n) : MorseModel n :=
  recombine hk (negPart hk y) 0

theorem spineMap_split {n k : ℕ} (hk : k ≤ n) (c : ℝ) (y : MorseModel n) :
    morseNormalForm hk c (spineMap hk y) = c - (1 / 2) * ‖negPart hk y‖ ^ 2 := by
  have hneg : negPart hk (spineMap hk y) = negPart hk y := by
    ext i
    dsimp [spineMap, negPart]
    rw [recombine_negPart]
  have hpos : posPart hk (spineMap hk y) = 0 := by
    ext j
    dsimp [spineMap, posPart]
    rw [recombine_posPart]
    simp
  rw [morseNormalForm_split hk c (spineMap hk y), hpos, hneg]
  simp
  ring_nf

theorem spineMap_mem_lower {n k : ℕ} (hk : k ≤ n) (c ε : ℝ)
    {y : MorseModel n} (hy : 2 * ε ≤ ‖negPart hk y‖ ^ 2) :
    spineMap hk y ∈ sublevel (morseNormalForm hk c) (c - ε) := by
  change morseNormalForm hk c (spineMap hk y) ≤ c - ε
  rw [spineMap_split]
  nlinarith only [hy, sq_nonneg ‖negPart hk y‖]

theorem spineMap_mem_cell {n k : ℕ} (hk : k ≤ n) (ε : ℝ) (hε : 0 < ε)
    {y : MorseModel n} (hy : ‖negPart hk y‖ ^ 2 ≤ 2 * ε) :
    spineMap hk y ∈ Set.range (fun x : ClosedCell k => cellMap (Real.sqrt (2 * ε)) (x : EuclideanSpace ℝ (Fin k))) := by
  have hr : 0 < Real.sqrt (2 * ε) := by
    exact Real.sqrt_pos.2 (by positivity : 0 < 2 * ε)
  let x : ClosedCell k :=
    ⟨(Real.sqrt (2 * ε))⁻¹ • negPart hk y, by
      have hnorm : ‖negPart hk y‖ ≤ Real.sqrt (2 * ε) := by
        have hsq : ‖negPart hk y‖ ^ 2 ≤ (Real.sqrt (2 * ε)) ^ 2 := by
          rw [Real.sq_sqrt (by positivity : 0 ≤ 2 * ε)]
          exact hy
        have habs := (sq_le_sq.mp hsq)
        simpa [abs_of_nonneg] using habs
      rw [norm_smul]
      have habs : |(Real.sqrt (2 * ε))⁻¹| = (Real.sqrt (2 * ε))⁻¹ := by
        rw [abs_of_pos]
        positivity
      rw [Real.norm_eq_abs, habs]
      have h1 : (Real.sqrt (2 * ε))⁻¹ * ‖negPart hk y‖ ≤
          (Real.sqrt (2 * ε))⁻¹ * Real.sqrt (2 * ε) := by
        exact mul_le_mul_of_nonneg_left hnorm (inv_nonneg.mpr (le_of_lt hr))
      have h2 : (Real.sqrt (2 * ε))⁻¹ * Real.sqrt (2 * ε) = 1 := by
        rw [inv_mul_cancel₀ hr.ne']
      rwa [h2] at h1⟩
  refine ⟨x, ?_⟩
  ext i
  by_cases hi : i.val < k
  · have hi' : i = negIdx hk ⟨i.val, hi⟩ := by
      apply Fin.ext
      rfl
    calc
      cellMap (Real.sqrt (2 * ε)) (x : EuclideanSpace ℝ (Fin k)) i
          = cellMap (Real.sqrt (2 * ε)) (x : EuclideanSpace ℝ (Fin k)) (negIdx hk ⟨i.val, hi⟩) := by rw [← hi']
      _ = Real.sqrt (2 * ε) * (x : EuclideanSpace ℝ (Fin k)) ⟨i.val, hi⟩ :=
        cellMap_negIdx hk (Real.sqrt (2 * ε)) (x : EuclideanSpace ℝ (Fin k)) ⟨i.val, hi⟩
      _ = Real.sqrt (2 * ε) * ((Real.sqrt (2 * ε))⁻¹ * negPart hk y ⟨i.val, hi⟩) := by
        dsimp [x]
      _ = negPart hk y ⟨i.val, hi⟩ := by
        field_simp [hr.ne']
      _ = recombine hk (negPart hk y) 0 (negIdx hk ⟨i.val, hi⟩) := by
        rw [recombine_negPart]
      _ = recombine hk (negPart hk y) 0 i := by
        exact congrArg (recombine hk (negPart hk y) 0) hi'.symm
  · have hi' : i = posIdx hk ⟨i.val - k, by
        have hkle : k ≤ i.val := le_of_not_gt hi
        have hii : i.val < n := i.isLt
        omega⟩ := by
      apply Fin.ext
      have hkle : k ≤ i.val := le_of_not_gt hi
      change ↑i = k + (↑i - k)
      rw [Nat.add_sub_of_le hkle]
    calc
      cellMap (Real.sqrt (2 * ε)) (x : EuclideanSpace ℝ (Fin k)) i
          = cellMap (Real.sqrt (2 * ε)) (x : EuclideanSpace ℝ (Fin k)) (posIdx hk ⟨i.val - k, _⟩) := by rw [← hi']
      _ = 0 := cellMap_posIdx hk (Real.sqrt (2 * ε)) (x : EuclideanSpace ℝ (Fin k)) ⟨i.val - k, _⟩
      _ = recombine hk (negPart hk y) 0 (posIdx hk ⟨i.val - k, _⟩) := by
        rw [recombine_posPart]
        rfl
      _ = recombine hk (negPart hk y) 0 i := by
        exact congrArg (recombine hk (negPart hk y) 0) hi'.symm

def cellRetractionStep {n k : ℕ} (hk : k ≤ n) (t : ℝ) (y : MorseModel n) : MorseModel n :=
  recombine hk (negPart hk y) (t • posPart hk y)

theorem cellRetractionStep_decompose {n k : ℕ} (hk : k ≤ n) (y : MorseModel n) :
    cellRetractionStep hk 1 y = y := by
  dsimp [cellRetractionStep]
  rw [one_smul]
  exact recombine_decompose hk y

theorem cellRetractionStep_spine {n k : ℕ} (hk : k ≤ n) (y : MorseModel n) :
    cellRetractionStep hk 0 y = spineMap hk y := by
  dsimp [cellRetractionStep, spineMap]
  rw [zero_smul]

theorem cellRetractionStep_level {n k : ℕ} (hk : k ≤ n) (c : ℝ) {t : ℝ} (y : MorseModel n) :
    morseNormalForm hk c (cellRetractionStep hk t y) =
      c + (1 / 2) * (t ^ 2 * ‖posPart hk y‖ ^ 2 - ‖negPart hk y‖ ^ 2) := by
  have hneg : negPart hk (cellRetractionStep hk t y) = negPart hk y := by
    ext i
    dsimp [cellRetractionStep, negPart]
    rw [recombine_negPart]
  have hpos : posPart hk (cellRetractionStep hk t y) = t • posPart hk y := by
    ext j
    dsimp [cellRetractionStep, posPart]
    rw [recombine_posPart]
    simp
  rw [morseNormalForm_split hk c (cellRetractionStep hk t y), hpos, hneg]
  rw [norm_smul, mul_pow]
  rw [Real.norm_eq_abs, sq_abs]

theorem cellRetractionStep_mem_upper {n k : ℕ} (hk : k ≤ n) (c ε : ℝ) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) {y : MorseModel n} (hy : y ∈ sublevel (morseNormalForm hk c) (c + ε)) :
    cellRetractionStep hk t y ∈ sublevel (morseNormalForm hk c) (c + ε) := by
  change morseNormalForm hk c (cellRetractionStep hk t y) ≤ c + ε
  rw [cellRetractionStep_level hk c y]
  have hle : t ^ 2 ≤ 1 := by nlinarith only [sq_nonneg t, ht0, ht1]
  have hy' : morseNormalForm hk c y ≤ c + ε := by simpa [sublevel] using hy
  have hsplit := morseNormalForm_split hk c y
  rw [hsplit] at hy'
  nlinarith only [hy', hle, sq_nonneg ‖negPart hk y‖, sq_nonneg ‖posPart hk y‖]

theorem continuous_negPart {n k : ℕ} (hk : k ≤ n) :
    Continuous (fun y : MorseModel n => negPart hk y) := by
  dsimp [negPart]
  have hpi : Continuous (fun y : MorseModel n => (fun i : Fin k => y (negIdx hk i))) :=
    continuous_pi (fun i => continuous_apply (negIdx hk i))
  exact (PiLp.continuous_toLp (p := (2 : ENNReal)) (β := fun _ : Fin k => ℝ)).comp hpi

theorem continuous_posPart {n k : ℕ} (hk : k ≤ n) :
    Continuous (fun y : MorseModel n => posPart hk y) := by
  dsimp [posPart]
  have hpi : Continuous (fun y : MorseModel n => (fun j : Fin (n - k) => y (posIdx hk j))) :=
    continuous_pi (fun j => continuous_apply (posIdx hk j))
  exact (PiLp.continuous_toLp (p := (2 : ENNReal)) (β := fun _ : Fin (n - k) => ℝ)).comp hpi

theorem continuous_recombine {n k : ℕ} (hk : k ≤ n) :
    Continuous (fun p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (n - k)) =>
      recombine hk p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  intro p
  rw [continuousAt_pi]
  intro i
  by_cases hi : i.val < k
  · have hfun : (fun q : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (n - k)) =>
        recombine hk q.1 q.2 i) = fun q => q.1 ⟨i.val, hi⟩ := by
      funext q
      dsimp [recombine]
      rw [dite_eq_left hi]
    rw [hfun]
    exact (PiLp.continuous_apply (p := (2 : ENNReal)) (β := fun _ : Fin k => ℝ)
      ⟨i.val, hi⟩).continuousAt.comp continuous_fst.continuousAt
  · have hproof : i.val - k < n - k := by
      have hkle : k ≤ i.val := le_of_not_gt hi
      have hii : i.val < n := i.isLt
      omega
    have hfun : (fun q : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (n - k)) =>
        recombine hk q.1 q.2 i) = fun q => q.2 ⟨i.val - k, hproof⟩ := by
      funext q
      dsimp [recombine]
      rw [dite_eq_right hi]
    rw [hfun]
    exact (PiLp.continuous_apply (p := (2 : ENNReal)) (β := fun _ : Fin (n - k) => ℝ)
      ⟨i.val - k, hproof⟩).continuousAt.comp continuous_snd.continuousAt

theorem continuous_cellRetractionStep {n k : ℕ} (hk : k ≤ n) :
    Continuous (fun p : Set.Icc (0 : ℝ) 1 × MorseModel n =>
      cellRetractionStep hk (p.1 : ℝ) p.2) := by
  dsimp [cellRetractionStep]
  have hneg' : Continuous (fun p : Set.Icc (0 : ℝ) 1 × MorseModel n => negPart hk p.2) :=
    (continuous_negPart hk).comp continuous_snd
  have hpair1 : Continuous (fun p : Set.Icc (0 : ℝ) 1 × MorseModel n =>
      ((p.1 : ℝ), posPart hk p.2)) :=
    (continuous_subtype_val.comp continuous_fst).prodMk
      ((continuous_posPart hk).comp continuous_snd)
  have hsmul : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin (n - k)) => p.1 • p.2) :=
    continuous_smul
  have hpos' : Continuous (fun p : Set.Icc (0 : ℝ) 1 × MorseModel n =>
      (p.1 : ℝ) • posPart hk p.2) := hsmul.comp hpair1
  have hcomp : Continuous (fun p : Set.Icc (0 : ℝ) 1 × MorseModel n =>
      (negPart hk p.2, (p.1 : ℝ) • posPart hk p.2)) := by
    exact hneg'.prodMk hpos'
  exact continuous_recombine hk |>.comp hcomp

theorem continuous_spineMap {n k : ℕ} (hk : k ≤ n) :
    Continuous (fun y : MorseModel n => spineMap hk y) := by
  dsimp [spineMap]
  exact continuous_recombine hk |>.comp ((continuous_negPart hk).prodMk continuous_const)

theorem continuous_cellMap {n k : ℕ} (r : ℝ) :
    Continuous (fun x : ClosedCell k => (cellMap r (x : EuclideanSpace ℝ (Fin k)) : MorseModel n)) := by
  rw [continuous_iff_continuousAt]
  intro x
  rw [continuousAt_pi]
  intro i
  by_cases hi : i.val < k
  · have hfun : (fun q : ClosedCell k => cellMap r (q : EuclideanSpace ℝ (Fin k)) i) =
        fun q : ClosedCell k => r * (q : EuclideanSpace ℝ (Fin k)) ⟨i.val, hi⟩ := by
      funext q
      dsimp [cellMap]
      rw [dite_eq_left hi]
    rw [hfun]
    exact ((continuous_const.mul (PiLp.continuous_apply (p := (2 : ENNReal)) (β := fun _ : Fin k => ℝ)
      ⟨i.val, hi⟩)).comp continuous_subtype_val).continuousAt
  · have hfun : (fun q : ClosedCell k => cellMap r (q : EuclideanSpace ℝ (Fin k)) i) =
      fun _ => 0 := by
      funext q
      dsimp [cellMap]
      rw [dite_eq_right hi]
    rw [hfun]
    exact continuous_const.continuousAt

theorem cellMap_injective {n k : ℕ} (hk : k ≤ n) (ε : ℝ) (hε : 0 < ε) :
    Function.Injective (fun x : ClosedCell k =>
      (cellMap (Real.sqrt (2 * ε)) (x : EuclideanSpace ℝ (Fin k)) : MorseModel n)) := by
  intro x y hxy
  apply Subtype.ext
  ext i
  have hx : cellMap (Real.sqrt (2 * ε)) (x : EuclideanSpace ℝ (Fin k)) (negIdx hk i) =
      cellMap (Real.sqrt (2 * ε)) (y : EuclideanSpace ℝ (Fin k)) (negIdx hk i) := by
    exact congrFun hxy (negIdx hk i)
  rw [cellMap_negIdx, cellMap_negIdx] at hx
  have hr : Real.sqrt (2 * ε) ≠ 0 := by
    exact (Real.sqrt_pos.2 (by positivity : 0 < 2 * ε)).ne'
  exact mul_left_cancel₀ hr hx

theorem cellInterior_disjoint {n k : ℕ} (hk : k ≤ n) (c ε : ℝ) (hε : 0 < ε) :
    Disjoint ((fun x : ClosedCell k => cellMap (Real.sqrt (2 * ε)) (x : EuclideanSpace ℝ (Fin k))) ''
      Set.range (cellInteriorInclusion k))
      (sublevel (morseNormalForm hk c) (c - ε)) := by
  rw [Set.disjoint_left]
  intro y hyA hyB
  rcases hyA with ⟨x, hx, hxy⟩
  rcases hx with ⟨z, hz⟩
  have hxlt : ‖(x : EuclideanSpace ℝ (Fin k))‖ < 1 := by
    have hzval : (x : EuclideanSpace ℝ (Fin k)) = (z : EuclideanSpace ℝ (Fin k)) := by
      simpa [cellInteriorInclusion] using
        (congrArg (fun w : ClosedCell k => (w : EuclideanSpace ℝ (Fin k))) hz).symm
    rw [hzval]
    exact z.2
  have hf : morseNormalForm hk c y = c + (1 / 2) * (-((Real.sqrt (2 * ε)) ^ 2) * ‖(x : EuclideanSpace ℝ (Fin k))‖ ^ 2) := by
    rw [← hxy]
    exact morseNormalForm_cellMap hk c (Real.sqrt (2 * ε)) (x : EuclideanSpace ℝ (Fin k))
  have hsq : (Real.sqrt (2 * ε)) ^ 2 = 2 * ε := by
    rw [Real.sq_sqrt (by positivity : 0 ≤ 2 * ε)]
  have hgt : c - ε < morseNormalForm hk c y := by
    rw [hf, hsq]
    have hxlt2 : ‖(x : EuclideanSpace ℝ (Fin k))‖ ^ 2 < 1 := by
      have habs : |‖(x : EuclideanSpace ℝ (Fin k))‖| < |(1 : ℝ)| := by
        simpa [abs_of_nonneg, abs_one] using hxlt
      simpa using (sq_lt_sq.mpr habs)
    nlinarith only [hxlt2, hε]
  have hle : morseNormalForm hk c y ≤ c - ε := by simpa [sublevel] using hyB
  linarith

theorem isClosed_sublevel_normalForm {n k : ℕ} (hk : k ≤ n) (c a : ℝ) :
    IsClosed (sublevel (morseNormalForm hk c) a) := by
  have hcont : Continuous (morseNormalForm hk c) := by
    rw [show morseNormalForm hk c = fun y => c + (1 / 2) * (‖posPart hk y‖ ^ 2 - ‖negPart hk y‖ ^ 2) by
      funext y
      exact morseNormalForm_split hk c y]
    have hposc : Continuous (fun y : MorseModel n => ‖posPart hk y‖ ^ 2) :=
      (continuous_norm.comp (continuous_posPart hk)).pow 2
    have hnegc : Continuous (fun y : MorseModel n => ‖negPart hk y‖ ^ 2) :=
      (continuous_norm.comp (continuous_negPart hk)).pow 2
    exact (continuous_const.add ((continuous_const.mul (hposc.sub hnegc))))
  exact (isClosed_Iic.preimage hcont)

abbrev morseNorm (n : ℕ) (y : MorseModel n) : ℝ :=
  ‖(WithLp.toLp 2 y : EuclideanSpace ℝ (Fin n))‖

theorem morseNorm_piNorm_le {n : ℕ} (y : MorseModel n) : ‖y‖ ≤ morseNorm n y := by
  exact (pi_norm_le_iff_of_nonneg (ι := Fin n) (x := y) (r := morseNorm n y)
      (norm_nonneg _)).mpr (by
    intro i
    have h := PiLp.norm_apply_le (p := 2) (x := WithLp.toLp 2 y) i
    simpa [morseNorm] using h)

theorem sum_split_fin {n k : ℕ} (hk : k ≤ n) (f : Fin n → ℝ) :
    (∑ i : Fin n, f i) =
      (∑ i : Fin k, f (negIdx hk i)) + (∑ j : Fin (n - k), f (posIdx hk j)) := by
  let e : Sum (Fin k) (Fin (n - k)) ≃ Fin n :=
    { toFun := Sum.elim (negIdx hk) (posIdx hk)
      invFun := fun z => if h : z.val < k then Sum.inl ⟨z.val, h⟩ else Sum.inr ⟨z.val - k, by
        have hkle : k ≤ z.val := le_of_not_gt h
        have hz : z.val < n := z.isLt
        omega⟩
      left_inv := by
        intro s
        cases s with
        | inl i =>
            simp [negIdx]
        | inr j =>
            simp [posIdx]
      right_inv := by
        intro z
        by_cases h : z.val < k
        · simp [h, negIdx]
        · apply Fin.ext
          simp [h, posIdx]
          omega }
  calc
    (∑ i : Fin n, f i) = ∑ s : Sum (Fin k) (Fin (n - k)), f (e s) := by
      symm
      exact Fintype.sum_equiv e (fun s : Sum (Fin k) (Fin (n - k)) => f (e s))
        (fun i : Fin n => f i) (by intro s; rfl)
    _ = (∑ i : Fin k, f (e (Sum.inl i))) + (∑ j : Fin (n - k), f (e (Sum.inr j))) := by
      rw [Fintype.sum_sum_type]
    _ = (∑ i : Fin k, f (negIdx hk i)) + (∑ j : Fin (n - k), f (posIdx hk j)) := by
      simp [e]

theorem morseNorm_recombine_sq {n k : ℕ} (hk : k ≤ n)
    (a : EuclideanSpace ℝ (Fin k)) (b : EuclideanSpace ℝ (Fin (n - k))) :
    morseNorm n (recombine hk a b) ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
  have h1 : morseNorm n (recombine hk a b) ^ 2 = ∑ i : Fin n, ((recombine hk a b) i) ^ 2 := by
    simpa [morseNorm] using (EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 (recombine hk a b)))
  have h2 : ‖a‖ ^ 2 = ∑ i : Fin k, (a i) ^ 2 := by
    simpa using (EuclideanSpace.real_norm_sq_eq a)
  have h3 : ‖b‖ ^ 2 = ∑ j : Fin (n - k), (b j) ^ 2 := by
    simpa using (EuclideanSpace.real_norm_sq_eq b)
  rw [h1, h2, h3]
  rw [sum_split_fin hk (fun i : Fin n => ((recombine hk a b) i) ^ 2)]
  congr 1
  · apply Finset.sum_congr rfl
    intro i hi
    rw [recombine_negPart]
  · apply Finset.sum_congr rfl
    intro j hj
    rw [recombine_posPart]

private theorem morseNorm_le_of_sq_le {n : ℕ} {y z : MorseModel n}
    (h : morseNorm n y ^ 2 ≤ morseNorm n z ^ 2) : morseNorm n y ≤ morseNorm n z := by
  have habs := sq_le_sq.mp h
  have h1 : |morseNorm n y| = morseNorm n y := abs_of_nonneg (norm_nonneg _)
  have h2 : |morseNorm n z| = morseNorm n z := abs_of_nonneg (norm_nonneg _)
  simpa [h1, h2] using habs

theorem norm_spineMap_le {n k : ℕ} (hk : k ≤ n) (y : MorseModel n) :
    morseNorm n (spineMap hk y) ≤ morseNorm n y := by
  apply morseNorm_le_of_sq_le
  rw [show spineMap hk y = recombine hk (negPart hk y) 0 by rfl]
  rw [morseNorm_recombine_sq hk (negPart hk y) (0 : EuclideanSpace ℝ (Fin (n - k)))]
  conv_rhs => rw [← recombine_decompose hk y]
  rw [morseNorm_recombine_sq hk (negPart hk y) (posPart hk y)]
  have hz : ‖(0 : EuclideanSpace ℝ (Fin (n - k)))‖ ^ 2 = 0 := by simp
  nlinarith only [sq_nonneg ‖posPart hk y‖, hz]

theorem norm_cellRetractionStep_le {n k : ℕ} (hk : k ≤ n) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (y : MorseModel n) : morseNorm n (cellRetractionStep hk t y) ≤ morseNorm n y := by
  apply morseNorm_le_of_sq_le
  rw [show cellRetractionStep hk t y = recombine hk (negPart hk y) (t • posPart hk y) by rfl]
  rw [morseNorm_recombine_sq hk (negPart hk y) (t • posPart hk y)]
  conv_rhs => rw [← recombine_decompose hk y]
  rw [morseNorm_recombine_sq hk (negPart hk y) (posPart hk y)]
  have ht2 : t ^ 2 ≤ 1 := by nlinarith only [sq_nonneg t, ht0, ht1]
  have hts : ‖t • posPart hk y‖ ^ 2 ≤ ‖posPart hk y‖ ^ 2 := by
    calc
      ‖t • posPart hk y‖ ^ 2 = ‖t‖ ^ 2 * ‖posPart hk y‖ ^ 2 := by
        rw [norm_smul, mul_pow]
      _ = t ^ 2 * ‖posPart hk y‖ ^ 2 := by
        rw [Real.norm_eq_abs, abs_of_nonneg ht0]
      _ ≤ 1 * ‖posPart hk y‖ ^ 2 := by
        exact mul_le_mul_of_nonneg_right ht2 (sq_nonneg _)
      _ = ‖posPart hk y‖ ^ 2 := by rw [one_mul]
  nlinarith only [hts]

theorem norm_cellMap_le {n k : ℕ} (hk : k ≤ n) (ε R : ℝ) (hR : Real.sqrt (2 * ε) ≤ R)
    (x : EuclideanSpace ℝ (Fin k)) (hx : ‖x‖ ≤ 1) : morseNorm n (cellMap (Real.sqrt (2 * ε)) x) ≤ R := by
  have hsq : morseNorm n (cellMap (Real.sqrt (2 * ε)) x) ^ 2 ≤ (Real.sqrt (2 * ε)) ^ 2 := by
    have h1 : morseNorm n (cellMap (Real.sqrt (2 * ε)) x) ^ 2 =
        ∑ i : Fin n, ((cellMap (Real.sqrt (2 * ε)) x) i) ^ 2 := by
      simpa [morseNorm] using
        (EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 (cellMap (Real.sqrt (2 * ε)) x)))
    rw [h1]
    rw [sum_split_fin hk (fun i : Fin n => ((cellMap (Real.sqrt (2 * ε)) x) i) ^ 2)]
    have hneg : (∑ i : Fin k, ((cellMap (Real.sqrt (2 * ε)) x) (negIdx hk i)) ^ 2) ≤
        (Real.sqrt (2 * ε)) ^ 2 * ‖x‖ ^ 2 := by
      calc
        (∑ i : Fin k, ((cellMap (Real.sqrt (2 * ε)) x) (negIdx hk i)) ^ 2)
            = (∑ i : Fin k, (Real.sqrt (2 * ε) * x i) ^ 2) := by
              apply Finset.sum_congr rfl
              intro i hi
              rw [cellMap_negIdx]
        _ ≤ (Real.sqrt (2 * ε)) ^ 2 * ‖x‖ ^ 2 := by
          rw [EuclideanSpace.real_norm_sq_eq x]
          rw [Finset.mul_sum]
          apply Finset.sum_le_sum
          intro i hi
          exact le_of_eq (mul_pow (Real.sqrt (2 * ε)) (x i) 2)
    have hpos : (∑ j : Fin (n - k), ((cellMap (Real.sqrt (2 * ε)) x) (posIdx hk j)) ^ 2) = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      rw [cellMap_posIdx]
      norm_num
    have hx2 : ‖x‖ ^ 2 ≤ 1 := by
      rw [pow_two]
      simpa using (mul_le_mul hx hx (norm_nonneg x) (zero_le_one))
    rw [hpos]
    have hx : (Real.sqrt (2 * ε)) ^ 2 * ‖x‖ ^ 2 ≤ (Real.sqrt (2 * ε)) ^ 2 := by
      simpa using (mul_le_mul_of_nonneg_left hx2 (sq_nonneg (Real.sqrt (2 * ε))))
    nlinarith only [hneg, hx, hx2]
  have hnorm : morseNorm n (cellMap (Real.sqrt (2 * ε)) x) ≤ Real.sqrt (2 * ε) := by
    calc
      morseNorm n (cellMap (Real.sqrt (2 * ε)) x)
          = |morseNorm n (cellMap (Real.sqrt (2 * ε)) x)| := by
            rw [abs_of_nonneg (norm_nonneg _)]
      _ ≤ |Real.sqrt (2 * ε)| := sq_le_sq.mp hsq
      _ = Real.sqrt (2 * ε) := abs_of_nonneg (Real.sqrt_nonneg (2 * ε))
  exact le_trans hnorm hR

theorem morseNorm_sq_eq_negPart_add_posPart {n k : ℕ} (hk : k ≤ n) (y : MorseModel n) :
    morseNorm n y ^ 2 = ‖negPart hk y‖ ^ 2 + ‖posPart hk y‖ ^ 2 := by
  have h1 : morseNorm n y ^ 2 = ∑ i : Fin n, (y i) ^ 2 := by
    dsimp [morseNorm]
    simpa using (EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 y : EuclideanSpace ℝ (Fin n)))
  have h2 : ‖negPart hk y‖ ^ 2 = ∑ i : Fin k, (negPart hk y i) ^ 2 := by
    simpa using (EuclideanSpace.real_norm_sq_eq (negPart hk y))
  have h3 : ‖posPart hk y‖ ^ 2 = ∑ j : Fin (n - k), (posPart hk y j) ^ 2 := by
    simpa using (EuclideanSpace.real_norm_sq_eq (posPart hk y))
  rw [h1, h2, h3]
  rw [sum_split_fin hk (fun i : Fin n => (y i) ^ 2)]
  have hk_eq : (∑ i : Fin k, (y (negIdx hk i)) ^ 2) = ∑ i : Fin k, (negPart hk y i) ^ 2 := by
    apply Finset.sum_congr rfl
    intro i hi
    rfl
  have hp_eq : (∑ j : Fin (n - k), (y (posIdx hk j)) ^ 2) =
      ∑ j : Fin (n - k), (posPart hk y j) ^ 2 := by
    apply Finset.sum_congr rfl
    intro j hj
    rfl
  rw [hk_eq, hp_eq]

theorem negPart_recombine {n k : ℕ} (hk : k ≤ n) (a : EuclideanSpace ℝ (Fin k))
    (b : EuclideanSpace ℝ (Fin (n - k))) :
    negPart hk (recombine hk a b) = a := by
  ext i
  change recombine hk a b (negIdx hk i) = a i
  exact recombine_negPart hk a b i

theorem posPart_recombine {n k : ℕ} (hk : k ≤ n) (a : EuclideanSpace ℝ (Fin k))
    (b : EuclideanSpace ℝ (Fin (n - k))) :
    posPart hk (recombine hk a b) = b := by
  ext j
  change recombine hk a b (posIdx hk j) = b j
  exact recombine_posPart hk a b j

theorem recombine_contDiff {n k : ℕ} (hk : k ≤ n) (r ε : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞)
      (fun p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (n - k)) =>
        recombine hk (negPart hk (cellMap (Real.sqrt (2 * ε)) p.1)) (r • p.2)) := by
  rw [contDiff_pi]
  intro i
  by_cases hi : i.val < k
  · have hcomp : (fun p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (n - k)) =>
        recombine hk (negPart hk (cellMap (Real.sqrt (2 * ε)) p.1)) (r • p.2) i) =
        fun p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (n - k)) =>
          Real.sqrt (2 * ε) * p.1 ⟨i.val, hi⟩ := by
      funext p
      have hrew : recombine hk (negPart hk (cellMap (Real.sqrt (2 * ε)) p.1)) (r • p.2) i =
          (negPart hk (cellMap (Real.sqrt (2 * ε)) p.1)) ⟨i.val, hi⟩ := by
        dsimp [recombine]
        rw [dite_eq_left hi]
      rw [hrew]
      exact negPart_cellMap_apply hk (Real.sqrt (2 * ε)) p.1 ⟨i.val, hi⟩
    rw [hcomp]
    fun_prop
  · have hcomp : (fun p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (n - k)) =>
        recombine hk (negPart hk (cellMap (Real.sqrt (2 * ε)) p.1)) (r • p.2) i) =
        fun p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (n - k)) =>
          r * p.2 ⟨i.val - k, by
            have hkle : k ≤ i.val := le_of_not_gt hi
            have hi' : i.val < n := i.isLt
            omega⟩ := by
      funext p
      dsimp [recombine]
      rw [dite_eq_right hi]
    rw [hcomp]
    fun_prop

theorem recombine_contDiff_cocore {n k : ℕ} (hk : k ≤ n) (r ε : ℝ) (hε : 0 < ε) :
    ContDiff ℝ (⊤ : ℕ∞)
      (fun p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (n - k)) =>
        recombine hk (negPart hk (cellMap (Real.sqrt (2 * ε + r ^ 2 * ‖p.2‖ ^ 2)) p.1)) (r • p.2)) := by
  rw [contDiff_pi]
  intro i
  by_cases hi : i.val < k
  · have hcomp : (fun p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (n - k)) =>
        recombine hk (negPart hk (cellMap (Real.sqrt (2 * ε + r ^ 2 * ‖p.2‖ ^ 2)) p.1)) (r • p.2) i) =
        fun p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (n - k)) =>
          Real.sqrt (2 * ε + r ^ 2 * ‖p.2‖ ^ 2) * p.1 ⟨i.val, hi⟩ := by
      funext p
      have hrew : recombine hk (negPart hk (cellMap (Real.sqrt (2 * ε + r ^ 2 * ‖p.2‖ ^ 2)) p.1))
            (r • p.2) i = (negPart hk (cellMap (Real.sqrt (2 * ε + r ^ 2 * ‖p.2‖ ^ 2)) p.1))
            ⟨i.val, hi⟩ := by
        dsimp [recombine]
        rw [dite_eq_left hi]
      rw [hrew]
      exact negPart_cellMap_apply hk (Real.sqrt (2 * ε + r ^ 2 * ‖p.2‖ ^ 2)) p.1 ⟨i.val, hi⟩
    rw [hcomp]
    have harg : ContDiff ℝ (⊤ : ℕ∞)
        (fun p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (n - k)) =>
          2 * ε + r ^ 2 * ‖p.2‖ ^ 2) := by
      have hnorm2 : ContDiff ℝ (⊤ : ℕ∞)
          (fun p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (n - k)) =>
            ‖p.2‖ ^ 2) := (contDiff_norm_sq ℝ).comp contDiff_snd
      exact contDiff_const.add (contDiff_const.mul hnorm2)
    have hsqrt : ContDiff ℝ (⊤ : ℕ∞)
        (fun p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (n - k)) =>
          Real.sqrt (2 * ε + r ^ 2 * ‖p.2‖ ^ 2)) :=
      harg.sqrt (by intro p; positivity)
    have hcoord : ContDiff ℝ (⊤ : ℕ∞)
        (fun p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (n - k)) =>
          p.1 ⟨i.val, hi⟩) := by
      fun_prop
    exact hsqrt.mul hcoord
  · have hcomp : (fun p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (n - k)) =>
        recombine hk (negPart hk (cellMap (Real.sqrt (2 * ε + r ^ 2 * ‖p.2‖ ^ 2)) p.1)) (r • p.2) i) =
        fun p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (n - k)) =>
          r * p.2 ⟨i.val - k, by
            have hkle : k ≤ i.val := le_of_not_gt hi
            have hi' : i.val < n := i.isLt
            omega⟩ := by
      funext p
      dsimp [recombine]
      rw [dite_eq_right hi]
    rw [hcomp]
    fun_prop

theorem morseNorm_recombine_cellMap_bound {n k : ℕ} (hk : k ≤ n) (ε r : ℝ) (hε : 0 ≤ ε)
    (u : EuclideanSpace ℝ (Fin k)) (hu : ‖u‖ = 1)
    (v : EuclideanSpace ℝ (Fin (n - k))) (hv : ‖v‖ ≤ 1) :
    morseNorm n (recombine hk (negPart hk (cellMap (Real.sqrt (2 * ε)) u)) (r • v)) ≤
      Real.sqrt (2 * ε + r ^ 2) := by
  have hsq : morseNorm n (recombine hk (negPart hk (cellMap (Real.sqrt (2 * ε)) u)) (r • v)) ^ 2 ≤
      2 * ε + r ^ 2 := by
    rw [morseNorm_recombine_sq hk (negPart hk (cellMap (Real.sqrt (2 * ε)) u)) (r • v)]
    have h1 : ‖negPart hk (cellMap (Real.sqrt (2 * ε)) u)‖ ^ 2 ≤ 2 * ε := by
      have hnorm := negPart_cellMap_norm_sq hk (Real.sqrt (2 * ε)) u
      rw [hnorm, hu]
      have hsq : (Real.sqrt (2 * ε)) ^ 2 = 2 * ε := by
        rw [Real.sq_sqrt (by positivity : 0 ≤ 2 * ε)]
      rw [hsq]
      nlinarith only [sq_nonneg ε]
    have h2 : ‖r • v‖ ^ 2 ≤ r ^ 2 := by
      have hnorm : ‖r • v‖ ^ 2 = r ^ 2 * ‖v‖ ^ 2 := by
        rw [norm_smul]
        rw [Real.norm_eq_abs]
        rw [mul_pow]
        rw [sq_abs]
      rw [hnorm]
      have hv2 : ‖v‖ ^ 2 ≤ 1 := by
        have hneg : -1 ≤ ‖v‖ := by linarith [norm_nonneg v]
        exact (sq_le_sq' hneg hv).trans_eq (by norm_num : (1 : ℝ) ^ 2 = 1)
      nlinarith only [hv2, sq_nonneg r]
    nlinarith
  have hnn : 0 ≤ morseNorm n (recombine hk (negPart hk (cellMap (Real.sqrt (2 * ε)) u)) (r • v)) :=
    norm_nonneg _
  have hns : 0 ≤ Real.sqrt (2 * ε + r ^ 2) := Real.sqrt_nonneg _
  have hsq' : morseNorm n (recombine hk (negPart hk (cellMap (Real.sqrt (2 * ε)) u)) (r • v)) ^ 2 ≤
      (Real.sqrt (2 * ε + r ^ 2)) ^ 2 := by
    rwa [Real.sq_sqrt (by positivity : 0 ≤ 2 * ε + r ^ 2)]
  exact le_of_sq_le_sq hsq' hns

theorem negPart_cellMap_injective {n k : ℕ} (hk : k ≤ n) (ε : ℝ) (hε : 0 < ε) :
    Function.Injective (fun u : CellBoundary k =>
      negPart hk (cellMap (Real.sqrt (2 * ε)) (u : EuclideanSpace ℝ (Fin k)))) := by
  intro u v h
  have hneg : ∀ i : Fin k,
      (cellMap (Real.sqrt (2 * ε)) (u : EuclideanSpace ℝ (Fin k)) (negIdx hk i)) =
        cellMap (Real.sqrt (2 * ε)) (v : EuclideanSpace ℝ (Fin k)) (negIdx hk i) := by
    intro i
    exact congrArg (fun w : EuclideanSpace ℝ (Fin k) => w i) h
  have hcore : ∀ i : Fin n,
      (cellMap (Real.sqrt (2 * ε)) (u : EuclideanSpace ℝ (Fin k))) i =
        (cellMap (Real.sqrt (2 * ε)) (v : EuclideanSpace ℝ (Fin k))) i := by
    intro i
    by_cases hi : i.val < k
    · have hni : negIdx hk ⟨i.val, hi⟩ = i := by
        ext
        rfl
      calc
        (cellMap (Real.sqrt (2 * ε)) (u : EuclideanSpace ℝ (Fin k))) i
            = (cellMap (Real.sqrt (2 * ε)) (u : EuclideanSpace ℝ (Fin k))) (negIdx hk ⟨i.val, hi⟩) := by
              rw [hni]
        _ = (cellMap (Real.sqrt (2 * ε)) (v : EuclideanSpace ℝ (Fin k))) (negIdx hk ⟨i.val, hi⟩) :=
              hneg ⟨i.val, hi⟩
        _ = (cellMap (Real.sqrt (2 * ε)) (v : EuclideanSpace ℝ (Fin k))) i := by
              rw [hni]
    · have hpos : ∃ j : Fin (n - k), posIdx hk j = i := by
        refine ⟨⟨i.val - k, by omega⟩, ?_⟩
        dsimp [posIdx]
        apply Fin.ext
        simp
        omega
      rcases hpos with ⟨j, rfl⟩
      simp [cellMap_posIdx]
  have hcellmap : (cellMap (Real.sqrt (2 * ε)) (u : EuclideanSpace ℝ (Fin k)) : MorseModel n) =
      (cellMap (Real.sqrt (2 * ε)) (v : EuclideanSpace ℝ (Fin k)) : MorseModel n) := by
    funext i
    exact hcore i
  have hu : (⟨u, le_of_eq u.2⟩ : ClosedCell k) = ⟨v, le_of_eq v.2⟩ := by
    exact (cellMap_injective hk ε hε) hcellmap
  apply Subtype.ext
  simpa [cellBoundaryInclusion] using congrArg (fun z : ClosedCell k => (z : EuclideanSpace ℝ (Fin k))) hu

theorem recombine_injective {n k : ℕ} (hk : k ≤ n) :
    Function.Injective (fun p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (n - k)) =>
      recombine hk p.1 p.2) := by
  intro p q h
  apply Prod.ext
  · have hneg := congrArg (negPart hk) h
    simpa [negPart_recombine] using hneg
  · have hpos := congrArg (posPart hk) h
    simpa [posPart_recombine] using hpos

theorem recombine_cellMap_injective {n k : ℕ} (hk : k ≤ n) (ε r : ℝ) (hε : 0 < ε) (hr : r ≠ 0) :
    Function.Injective (fun p : CellBoundary k × ClosedCell (n - k) =>
      recombine hk (negPart hk (cellMap (Real.sqrt (2 * ε)) (p.1 : EuclideanSpace ℝ (Fin k))))
        (r • (p.2 : EuclideanSpace ℝ (Fin (n - k))))) := by
  intro p q h
  have h1 : (negPart hk (cellMap (Real.sqrt (2 * ε)) (p.1 : EuclideanSpace ℝ (Fin k))),
        r • (p.2 : EuclideanSpace ℝ (Fin (n - k)))) =
      (negPart hk (cellMap (Real.sqrt (2 * ε)) (q.1 : EuclideanSpace ℝ (Fin k))),
        r • (q.2 : EuclideanSpace ℝ (Fin (n - k)))) := by
    exact recombine_injective hk h
  apply Prod.ext
  · exact negPart_cellMap_injective hk ε hε (congrArg Prod.fst h1)
  · have hcocore := congrArg Prod.snd h1
    apply Subtype.ext
    exact (smul_right_injective (EuclideanSpace ℝ (Fin (n - k))) (r := r) hr) hcocore

theorem recombine_cellMap_cocore_injective {n k : ℕ} (hk : k ≤ n) (ε r : ℝ) (hε : 0 < ε)
    (hr : r ≠ 0) :
    Function.Injective (fun p : CellBoundary k × ClosedCell (n - k) =>
      recombine hk (negPart hk (cellMap (Real.sqrt (2 * ε + r ^ 2 * ‖(p.2 : EuclideanSpace ℝ (Fin (n - k)))‖ ^ 2))
          (p.1 : EuclideanSpace ℝ (Fin k)))) (r • (p.2 : EuclideanSpace ℝ (Fin (n - k))))) := by
  intro p q h
  have hneg : negPart hk (cellMap (Real.sqrt (2 * ε + r ^ 2 * ‖(p.2 : EuclideanSpace ℝ (Fin (n - k)))‖ ^ 2))
        (p.1 : EuclideanSpace ℝ (Fin k))) =
      negPart hk (cellMap (Real.sqrt (2 * ε + r ^ 2 * ‖(q.2 : EuclideanSpace ℝ (Fin (n - k)))‖ ^ 2))
        (q.1 : EuclideanSpace ℝ (Fin k))) := by
    have h' := congrArg (negPart hk) h
    simpa [negPart_recombine] using h'
  have hpos : r • (p.2 : EuclideanSpace ℝ (Fin (n - k))) = r • (q.2 : EuclideanSpace ℝ (Fin (n - k))) := by
    have h' := congrArg (posPart hk) h
    simpa [posPart_recombine] using h'
  have hw : (p.2 : EuclideanSpace ℝ (Fin (n - k))) = (q.2 : EuclideanSpace ℝ (Fin (n - k))) :=
    (smul_right_injective (EuclideanSpace ℝ (Fin (n - k))) (r := r) hr) hpos
  have hrad : Real.sqrt (2 * ε + r ^ 2 * ‖(p.2 : EuclideanSpace ℝ (Fin (n - k)))‖ ^ 2) =
      Real.sqrt (2 * ε + r ^ 2 * ‖(q.2 : EuclideanSpace ℝ (Fin (n - k)))‖ ^ 2) := by
    rw [hw]
  have hinj : Function.Injective (fun u : CellBoundary k =>
      negPart hk (cellMap (Real.sqrt (2 * ε + r ^ 2 * ‖(p.2 : EuclideanSpace ℝ (Fin (n - k)))‖ ^ 2))
        (u : EuclideanSpace ℝ (Fin k)))) := by
    intro u v huv
    apply Subtype.ext
    ext i
    have hc := congrArg (fun w : EuclideanSpace ℝ (Fin k) => w i) huv
    have h1 : Real.sqrt (2 * ε + r ^ 2 * ‖(p.2 : EuclideanSpace ℝ (Fin (n - k)))‖ ^ 2) *
          (u : EuclideanSpace ℝ (Fin k)) i =
        Real.sqrt (2 * ε + r ^ 2 * ‖(p.2 : EuclideanSpace ℝ (Fin (n - k)))‖ ^ 2) *
          (v : EuclideanSpace ℝ (Fin k)) i := by
      simpa [negPart_cellMap_apply] using hc
    exact (mul_left_cancel₀ (by positivity) h1)
  apply Prod.ext
  · exact hinj (by
      rwa [← hrad] at hneg)
  · apply Subtype.ext
    exact hw

/-! ## Flow of the quadratic model -/

noncomputable def modelFlow {n k : ℕ} (hk : k ≤ n) (t : ℝ) (y : MorseModel n) : MorseModel n :=
  recombine hk (negPart hk y) ((Real.sqrt (1 - 2 * t / ‖posPart hk y‖ ^ 2)) • posPart hk y)

theorem modelFlow_zero {n k : ℕ} (hk : k ≤ n) (y : MorseModel n) :
    modelFlow hk 0 y = y := by
  dsimp [modelFlow]
  have hsq : Real.sqrt (1 - 2 * 0 / ‖posPart hk y‖ ^ 2) = 1 := by norm_num
  rw [hsq, one_smul]
  exact recombine_decompose hk y

theorem modelFlow_f_sub {n k : ℕ} (hk : k ≤ n) (c t : ℝ) (y : MorseModel n)
    (ht0 : 0 ≤ t) (ht : t ≤ ‖posPart hk y‖ ^ 2 / 2) :
    morseNormalForm hk c (modelFlow hk t y) = morseNormalForm hk c y - t := by
  let a : EuclideanSpace ℝ (Fin k) := negPart hk y
  let b : EuclideanSpace ℝ (Fin (n - k)) := posPart hk y
  have hsq : 0 ≤ 1 - 2 * t / ‖b‖ ^ 2 := by
    have hb2 : 0 ≤ ‖b‖ ^ 2 := sq_nonneg ‖b‖
    have hdiv : 2 * t / ‖b‖ ^ 2 ≤ 1 := by
      by_cases hb : ‖b‖ = 0
      · have ht' : t = 0 := by
          rw [hb] at ht
          exact le_antisymm (by simpa using ht) ht0
        rw [ht', hb]
        norm_num
      · have hbpos : 0 < ‖b‖ := lt_of_le_of_ne (norm_nonneg b) (Ne.symm hb)
        have hb2pos : 0 < ‖b‖ ^ 2 := sq_pos_of_pos hbpos
        rw [div_le_one hb2pos]
        nlinarith only [ht, hb2pos, ht0]
    nlinarith only [hdiv, ht0]
  have hnorm : ‖(Real.sqrt (1 - 2 * t / ‖b‖ ^ 2) • b)‖ ^ 2 = ‖b‖ ^ 2 - 2 * t := by
    rw [norm_smul]
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    rw [mul_pow]
    rw [Real.sq_sqrt hsq]
    by_cases hb2 : ‖b‖ ^ 2 = 0
    · have ht0' : t = 0 := by
        have hle : t ≤ 0 := by
          rw [hb2] at ht
          simpa using ht
        linarith
      have hb0 : b = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hb2)
      rw [ht0', hb0]
      simp
    · rw [sub_mul, one_mul]
      rw [div_mul_cancel₀ (2 * t) hb2]
  have hnf : morseNormalForm hk c (modelFlow hk t y) =
      c + (1 / 2) * (-‖a‖ ^ 2 + ‖Real.sqrt (1 - 2 * t / ‖b‖ ^ 2) • b‖ ^ 2) := by
    dsimp [modelFlow, a, b]
    have hcid : negPart hk (cellMap 1 (negPart hk y)) = negPart hk y := by
      ext i
      rw [negPart_cellMap_apply]
      simp
    have hrec := morseNormalForm_recombine hk c 1 (negPart hk y)
      (Real.sqrt (1 - 2 * t / ‖posPart hk y‖ ^ 2) • posPart hk y)
    rw [hcid] at hrec
    have h1 : (1 : ℝ) ^ 2 * ‖negPart hk y‖ ^ 2 = ‖negPart hk y‖ ^ 2 := by ring
    simpa [h1] using hrec
  have hnfy : morseNormalForm hk c y = c + (1 / 2) * (-‖a‖ ^ 2 + ‖b‖ ^ 2) := by
    dsimp [morseNormalForm, a, b]
    congr 1
    rw [show (∑ i : Fin k, - (y (negIdx hk i)) ^ 2) = -(∑ i : Fin k, (y (negIdx hk i)) ^ 2) by
      rw [Finset.sum_neg_distrib]]
    rw [show (∑ i : Fin k, (y (negIdx hk i)) ^ 2) = ‖negPart hk y‖ ^ 2 by
      rw [EuclideanSpace.real_norm_sq_eq (negPart hk y)]
      apply Finset.sum_congr rfl
      intro i hi
      change (y (negIdx hk i)) ^ 2 = ((negPart hk y).ofLp i) ^ 2
      rfl]
    rw [show (∑ j : Fin (n - k), (y (posIdx hk j)) ^ 2) = ‖posPart hk y‖ ^ 2 by
      rw [EuclideanSpace.real_norm_sq_eq (posPart hk y)]
      apply Finset.sum_congr rfl
      intro j hj
      change (y (posIdx hk j)) ^ 2 = ((posPart hk y).ofLp j) ^ 2
      rfl]
  rw [hnf, hnfy, hnorm]
  ring

theorem modelFlow_norm_le {n k : ℕ} (hk : k ≤ n) (t : ℝ) (y : MorseModel n)
    (ht0 : 0 ≤ t) (ht : t ≤ ‖posPart hk y‖ ^ 2 / 2) :
    morseNorm n (modelFlow hk t y) ≤ morseNorm n y := by
  apply le_of_sq_le_sq
  · let a : EuclideanSpace ℝ (Fin k) := negPart hk y
    let b : EuclideanSpace ℝ (Fin (n - k)) := posPart hk y
    have hsq : 0 ≤ 1 - 2 * t / ‖b‖ ^ 2 := by
      have hdiv : 2 * t / ‖b‖ ^ 2 ≤ 1 := by
        by_cases hb : ‖b‖ = 0
        · have ht' : t = 0 := by
            rw [hb] at ht
            exact le_antisymm (by simpa using ht) ht0
          rw [ht', hb]
          norm_num
        · have hbpos : 0 < ‖b‖ := lt_of_le_of_ne (norm_nonneg b) (Ne.symm hb)
          have hb2pos : 0 < ‖b‖ ^ 2 := sq_pos_of_pos hbpos
          rw [div_le_one hb2pos]
          nlinarith only [ht, hb2pos, ht0]
      nlinarith only [hdiv, ht0, sq_nonneg ‖b‖]
    have hnorm2 : ‖(Real.sqrt (1 - 2 * t / ‖b‖ ^ 2) • b)‖ ^ 2 = ‖b‖ ^ 2 - 2 * t := by
      rw [norm_smul]
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
      rw [mul_pow]
      rw [Real.sq_sqrt hsq]
      by_cases hb2 : ‖b‖ ^ 2 = 0
      · have ht0' : t = 0 := by
          have hle : t ≤ 0 := by
            rw [hb2] at ht
            simpa using ht
          linarith
        have hb0 : b = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hb2)
        rw [ht0', hb0]
        simp
      · rw [sub_mul, one_mul]
        rw [div_mul_cancel₀ (2 * t) hb2]
    have hmain : morseNorm n (modelFlow hk t y) ^ 2 ≤ morseNorm n y ^ 2 := by
      rw [morseNorm_sq_eq_negPart_add_posPart hk (modelFlow hk t y)]
      rw [morseNorm_sq_eq_negPart_add_posPart hk y]
      dsimp [modelFlow]
      rw [negPart_recombine]
      rw [posPart_recombine]
      have hnorm2' : ‖(Real.sqrt (1 - 2 * t / ‖posPart hk y‖ ^ 2) • posPart hk y)‖ ^ 2 =
          ‖posPart hk y‖ ^ 2 - 2 * t := by
        simpa [a, b] using hnorm2
      nlinarith only [hnorm2', ht0]
    exact hmain
  · exact norm_nonneg _

theorem modelFlow_negPart {n k : ℕ} (hk : k ≤ n) (t : ℝ) (y : MorseModel n) :
    negPart hk (modelFlow hk t y) = negPart hk y := by
  dsimp [modelFlow]
  rw [negPart_recombine]

theorem modelFlow_posPart {n k : ℕ} (hk : k ≤ n) (t : ℝ) (y : MorseModel n) :
    posPart hk (modelFlow hk t y) =
      (Real.sqrt (1 - 2 * t / ‖posPart hk y‖ ^ 2)) • posPart hk y := by
  dsimp [modelFlow]
  rw [posPart_recombine]

theorem modelFlow_posPart_norm_sq {n k : ℕ} (hk : k ≤ n) (t : ℝ) (y : MorseModel n)
    (ht0 : 0 ≤ t) (ht : t ≤ ‖posPart hk y‖ ^ 2 / 2) :
    ‖posPart hk (modelFlow hk t y)‖ ^ 2 = ‖posPart hk y‖ ^ 2 - 2 * t := by
  rw [modelFlow_posPart]
  rw [norm_smul]
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  rw [mul_pow]
  have hsq : 0 ≤ 1 - 2 * t / ‖posPart hk y‖ ^ 2 := by
    have hdiv : 2 * t / ‖posPart hk y‖ ^ 2 ≤ 1 := by
      by_cases hb : ‖posPart hk y‖ = 0
      · have ht' : t = 0 := by
          rw [hb] at ht
          exact le_antisymm (by simpa using ht) ht0
        rw [ht', hb]
        norm_num
      · have hbpos : 0 < ‖posPart hk y‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hb)
        have hb2pos : 0 < ‖posPart hk y‖ ^ 2 := sq_pos_of_pos hbpos
        rw [div_le_one hb2pos]
        nlinarith only [ht, hb2pos, ht0]
    nlinarith only [hdiv, ht0]
  rw [Real.sq_sqrt hsq]
  by_cases hb2 : ‖posPart hk y‖ ^ 2 = 0
  · have ht0' : t = 0 := by
      have hle : t ≤ 0 := by
        rw [hb2] at ht
        simpa using ht
      linarith
    have hb0 : posPart hk y = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hb2)
    rw [ht0', hb0]
    simp
  · rw [sub_mul, one_mul]
    rw [div_mul_cancel₀ (2 * t) hb2]

theorem modelFlow_posPart_norm_sq_neg {n k : ℕ} (hk : k ≤ n) (t : ℝ) (y : MorseModel n)
    (ht0 : t ≤ 0) (hp : ‖posPart hk y‖ ≠ 0) :
    ‖posPart hk (modelFlow hk t y)‖ ^ 2 = ‖posPart hk y‖ ^ 2 - 2 * t := by
  rw [modelFlow_posPart]
  rw [norm_smul]
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  rw [mul_pow]
  have hb2pos : 0 < ‖posPart hk y‖ ^ 2 :=
    sq_pos_of_pos (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hp))
  have hsq : 0 ≤ 1 - 2 * t / ‖posPart hk y‖ ^ 2 := by
    have hnum : 2 * t ≤ 0 := by
      have hm := mul_nonpos_of_nonpos_of_nonneg ht0 (by norm_num : (0 : ℝ) ≤ 2)
      simpa [mul_comm] using hm
    have hterm : 2 * t / ‖posPart hk y‖ ^ 2 ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg hnum (le_of_lt hb2pos)
    nlinarith
  rw [Real.sq_sqrt hsq]
  rw [sub_mul, one_mul]
  rw [div_mul_cancel₀ (2 * t) (ne_of_gt hb2pos)]

theorem modelFlow_norm_le_of_nonneg {n k : ℕ} (hk : k ≤ n) (t : ℝ) (y : MorseModel n)
    (ht0 : 0 ≤ t) :
    morseNorm n (modelFlow hk t y) ≤ morseNorm n y := by
  have hneg : ‖negPart hk (modelFlow hk t y)‖ ^ 2 = ‖negPart hk y‖ ^ 2 := by
    rw [modelFlow_negPart]
  have hpos : ‖posPart hk (modelFlow hk t y)‖ ^ 2 ≤ ‖posPart hk y‖ ^ 2 := by
    rw [modelFlow_posPart]
    rw [norm_smul]
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    rw [mul_pow]
    have hsc : (Real.sqrt (1 - 2 * t / ‖posPart hk y‖ ^ 2)) ^ 2 ≤ 1 := by
      have hle : 1 - 2 * t / ‖posPart hk y‖ ^ 2 ≤ 1 := by
        have hnum : 0 ≤ 2 * t := by
          have hm := mul_nonneg ht0 (by norm_num : (0 : ℝ) ≤ 2)
          simpa [mul_comm] using hm
        have hnon : 0 ≤ 2 * t / ‖posPart hk y‖ ^ 2 :=
          div_nonneg hnum (sq_nonneg _)
        nlinarith
      have hs : Real.sqrt (1 - 2 * t / ‖posPart hk y‖ ^ 2) ≤ 1 := Real.sqrt_le_one.mpr hle
      have hsq : 0 ≤ Real.sqrt (1 - 2 * t / ‖posPart hk y‖ ^ 2) := Real.sqrt_nonneg _
      have hm : |Real.sqrt (1 - 2 * t / ‖posPart hk y‖ ^ 2)| ≤ |(1 : ℝ)| := by
        rw [abs_of_nonneg hsq, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)]
        exact hs
      simpa using sq_le_sq.mpr hm
    have hp : 0 ≤ ‖posPart hk y‖ ^ 2 := by positivity
    nlinarith only [hsc, hp]
  apply le_of_sq_le_sq
  · rw [morseNorm_sq_eq_negPart_add_posPart hk (modelFlow hk t y),
      morseNorm_sq_eq_negPart_add_posPart hk y]
    nlinarith only [hneg, hpos]
  · dsimp [morseNorm]
    exact norm_nonneg _

theorem modelFlow_up_posPart_norm_sq {n k : ℕ} (hk : k ≤ n) (t : ℝ) (y : MorseModel n)
    (ht0 : 0 ≤ t) (hy : 0 < ‖posPart hk y‖) :
    ‖posPart hk (modelFlow hk (-t) y)‖ ^ 2 = ‖posPart hk y‖ ^ 2 + 2 * t := by
  rw [modelFlow_posPart]
  rw [norm_smul]
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  rw [mul_pow]
  have hsq : 0 ≤ 1 - 2 * (-t) / ‖posPart hk y‖ ^ 2 := by
    have hb2pos : 0 < ‖posPart hk y‖ ^ 2 := sq_pos_of_pos hy
    have h2t : 0 ≤ 2 * t := by positivity
    have hdiv : 0 ≤ 2 * t / ‖posPart hk y‖ ^ 2 := div_nonneg h2t (le_of_lt hb2pos)
    rw [show 1 - 2 * (-t) / ‖posPart hk y‖ ^ 2 = 1 + 2 * t / ‖posPart hk y‖ ^ 2 by ring]
    linarith
  rw [Real.sq_sqrt hsq]
  have hb2 : ‖posPart hk y‖ ^ 2 ≠ 0 := by
    exact ne_of_gt (sq_pos_of_pos hy)
  rw [show 1 - 2 * (-t) / ‖posPart hk y‖ ^ 2 =
      1 + 2 * t / ‖posPart hk y‖ ^ 2 by ring]
  rw [add_mul, one_mul]
  rw [div_mul_cancel₀ (2 * t) hb2]

theorem modelFlow_f_add {n k : ℕ} (hk : k ≤ n) (c t : ℝ) (y : MorseModel n)
    (ht0 : 0 ≤ t) (hy : 0 < ‖posPart hk y‖) :
    morseNormalForm hk c (modelFlow hk (-t) y) = morseNormalForm hk c y + t := by
  let a : EuclideanSpace ℝ (Fin k) := negPart hk y
  let b : EuclideanSpace ℝ (Fin (n - k)) := posPart hk y
  have hnorm : ‖(Real.sqrt (1 - 2 * (-t) / ‖b‖ ^ 2) • b)‖ ^ 2 = ‖b‖ ^ 2 + 2 * t := by
    rw [norm_smul]
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    rw [mul_pow]
    have hsq : 0 ≤ 1 - 2 * (-t) / ‖b‖ ^ 2 := by
      have hb2pos : 0 < ‖b‖ ^ 2 := sq_pos_of_pos hy
      have h2t : 0 ≤ 2 * t := by positivity
      have hdiv : 0 ≤ 2 * t / ‖b‖ ^ 2 := div_nonneg h2t (le_of_lt hb2pos)
      rw [show 1 - 2 * (-t) / ‖b‖ ^ 2 = 1 + 2 * t / ‖b‖ ^ 2 by ring]
      linarith
    rw [Real.sq_sqrt hsq]
    rw [show 1 - 2 * (-t) / ‖b‖ ^ 2 = 1 + 2 * t / ‖b‖ ^ 2 by ring]
    have hb2 : ‖b‖ ^ 2 ≠ 0 := by
      exact ne_of_gt (sq_pos_of_pos hy)
    rw [add_mul, one_mul]
    rw [div_mul_cancel₀ (2 * t) hb2]
  have hval : morseNormalForm hk c (modelFlow hk (-t) y) =
      c + (1 / 2) * (-‖a‖ ^ 2 + (‖b‖ ^ 2 + 2 * t)) := by
    have hsplit := morseNormalForm_split hk c (modelFlow hk (-t) y)
    rw [hsplit]
    rw [modelFlow_negPart]
    rw [modelFlow_posPart]
    rw [hnorm]
    ring
  have hfy : morseNormalForm hk c y = c + (1 / 2) * (‖b‖ ^ 2 - ‖a‖ ^ 2) := by
    have hsplit := morseNormalForm_split hk c y
    rw [hsplit]
  rw [hval, hfy]
  ring

theorem modelFlow_rev {n k : ℕ} (hk : k ≤ n) (t : ℝ) (y : MorseModel n)
    (ht0 : 0 ≤ t) (ht : 2 * t < ‖posPart hk y‖ ^ 2) :
    modelFlow hk (-t) (modelFlow hk t y) = y := by
  let b : EuclideanSpace ℝ (Fin (n - k)) := posPart hk y
  have hBpos : 0 < ‖b‖ ^ 2 := by
    nlinarith only [ht0, ht, sq_nonneg ‖b‖]
  have hBsubPos : 0 < ‖b‖ ^ 2 - 2 * t := by
    nlinarith only [ht]
  have hnonneg : 0 ≤ 1 - 2 * t / ‖b‖ ^ 2 := by
    have hdiv : 2 * t / ‖b‖ ^ 2 ≤ 1 := by
      rw [div_le_one hBpos]
      nlinarith only [ht]
    nlinarith only [hdiv, ht0]
  have hplus : 0 ≤ 1 + 2 * t / (‖b‖ ^ 2 - 2 * t) := by positivity
  have hsq : (Real.sqrt (1 + 2 * t / (‖b‖ ^ 2 - 2 * t)) *
      Real.sqrt (1 - 2 * t / ‖b‖ ^ 2)) ^ 2 = 1 := by
    rw [mul_pow]
    rw [Real.sq_sqrt hplus]
    rw [Real.sq_sqrt hnonneg]
    have h1 : 1 + 2 * t / (‖b‖ ^ 2 - 2 * t) = ‖b‖ ^ 2 / (‖b‖ ^ 2 - 2 * t) := by
      have hmain : (1 + 2 * t / (‖b‖ ^ 2 - 2 * t)) * (‖b‖ ^ 2 - 2 * t) = ‖b‖ ^ 2 := by
        rw [add_mul, one_mul]
        rw [div_mul_cancel₀ (2 * t) (ne_of_gt hBsubPos)]
        ring
      exact ((div_eq_iff (ne_of_gt hBsubPos)).mpr hmain.symm).symm
    have h2 : 1 - 2 * t / ‖b‖ ^ 2 = (‖b‖ ^ 2 - 2 * t) / ‖b‖ ^ 2 := by
      have hmain : (1 - 2 * t / ‖b‖ ^ 2) * ‖b‖ ^ 2 = ‖b‖ ^ 2 - 2 * t := by
        rw [sub_mul, one_mul]
        rw [div_mul_cancel₀ (2 * t) (ne_of_gt hBpos)]
      exact ((div_eq_iff (ne_of_gt hBpos)).mpr hmain.symm).symm
    rw [h1, h2]
    field_simp [ne_of_gt hBsubPos, ne_of_gt hBpos]
    have hBnorm : 0 < ‖b‖ :=
      lt_of_le_of_ne (norm_nonneg b) (Ne.symm (sq_pos_iff.mp hBpos))
    exact div_self (ne_of_gt hBnorm)
  have hnonneg' : 0 ≤ Real.sqrt (1 + 2 * t / (‖b‖ ^ 2 - 2 * t)) *
      Real.sqrt (1 - 2 * t / ‖b‖ ^ 2) := by positivity
  have hscalar : Real.sqrt (1 + 2 * t / (‖b‖ ^ 2 - 2 * t)) *
      Real.sqrt (1 - 2 * t / ‖b‖ ^ 2) = 1 := by
    have hsq' : (Real.sqrt (1 + 2 * t / (‖b‖ ^ 2 - 2 * t)) *
        Real.sqrt (1 - 2 * t / ‖b‖ ^ 2)) ^ 2 = (1 : ℝ) ^ 2 := by
      simpa using hsq
    exact (sq_eq_sq_iff_eq_or_eq_neg.mp hsq').resolve_right (by nlinarith only [hnonneg'])
  calc
    modelFlow hk (-t) (modelFlow hk t y) =
        recombine hk (negPart hk (modelFlow hk (-t) (modelFlow hk t y)))
          (posPart hk (modelFlow hk (-t) (modelFlow hk t y))) :=
      (recombine_decompose hk (modelFlow hk (-t) (modelFlow hk t y))).symm
    _ = recombine hk (negPart hk y) (posPart hk y) := by
      congr 1
      · rw [modelFlow_negPart, modelFlow_negPart]
      · change posPart hk (modelFlow hk (-t) (modelFlow hk t y)) = b
        rw [modelFlow_posPart]
        rw [modelFlow_posPart_norm_sq hk t y ht0 (by nlinarith only [ht])]
        rw [modelFlow_posPart]
        rw [smul_smul]
        have hrew : 1 - 2 * (-t) / (‖b‖ ^ 2 - 2 * t) =
            1 + 2 * t / (‖b‖ ^ 2 - 2 * t) := by ring
        rw [hrew, hscalar, one_smul]
    _ = y := recombine_decompose hk y

noncomputable def modelFlowField {n k : ℕ} (hk : k ≤ n) (y : MorseModel n) : MorseModel n :=
  recombine hk 0 (-(‖posPart hk y‖ ^ 2)⁻¹ • posPart hk y)

theorem negPart_modelFlowField {n k : ℕ} (hk : k ≤ n) (y : MorseModel n) :
    negPart hk (modelFlowField hk y) = 0 := by
  dsimp [modelFlowField]
  rw [negPart_recombine]

theorem posPart_modelFlowField {n k : ℕ} (hk : k ≤ n) (y : MorseModel n) :
    posPart hk (modelFlowField hk y) = -(‖posPart hk y‖ ^ 2)⁻¹ • posPart hk y := by
  dsimp [modelFlowField]
  rw [posPart_recombine]

private lemma scalar_aux {x b : ℝ} (hx : 0 < x) (hb : b ≠ 0) (hs : Real.sqrt x ≠ 0) :
    (1 / (2 * Real.sqrt x) * (-(2 / b))) = -(b * x)⁻¹ * Real.sqrt x := by
  calc
    (1 / (2 * Real.sqrt x) * (-(2 / b))) = -(1 / (Real.sqrt x * b)) := by
      field_simp [hb, hs]
    _ = -(b * x)⁻¹ * Real.sqrt x := by
      field_simp [hb, hs, hx.ne']
      try rw [Real.sq_sqrt hx.le]

theorem hasDerivAt_modelFlow_posPart_apply {n k : ℕ} (hk : k ≤ n) (t : ℝ) (y : MorseModel n)
    (j : Fin (n - k)) (hz : posPart hk (modelFlow hk t y) ≠ 0) :
    HasDerivAt (fun s : ℝ => (Real.sqrt (1 - 2 * s / ‖posPart hk y‖ ^ 2)) • posPart hk y j)
      ((-(‖posPart hk (modelFlow hk t y)‖ ^ 2)⁻¹ • posPart hk (modelFlow hk t y)) j) t := by
  have hzpos : posPart hk y ≠ 0 := by
    intro hp
    apply hz
    rw [modelFlow_posPart, hp]
    simp
  have hsmul : Real.sqrt (1 - 2 * t / ‖posPart hk y‖ ^ 2) • posPart hk y ≠ 0 := by
    simpa [modelFlow_posPart] using hz
  have hsqrt_ne : Real.sqrt (1 - 2 * t / ‖posPart hk y‖ ^ 2) ≠ 0 := by
    intro h
    apply hsmul
    rw [h]
    simp
  have hsqrt_pos : 0 < Real.sqrt (1 - 2 * t / ‖posPart hk y‖ ^ 2) :=
    lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hsqrt_ne)
  have harg_pos : 0 < 1 - 2 * t / ‖posPart hk y‖ ^ 2 := Real.sqrt_pos.mp hsqrt_pos
  have harg_ne : 1 - 2 * t / ‖posPart hk y‖ ^ 2 ≠ 0 := ne_of_gt harg_pos
  have hpnz : ‖posPart hk y‖ ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos (norm_pos_iff.mpr hzpos))
  have hlin : HasDerivAt (fun s : ℝ => 2 * s / ‖posPart hk y‖ ^ 2) (2 / ‖posPart hk y‖ ^ 2) t := by
    have hmul : HasDerivAt (fun s : ℝ => 2 * s) 2 t := by
      exact (((hasDerivAt_const (c := (2 : ℝ)) t).mul
        (hasDerivAt_id t)).congr_deriv (by ring)).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun _ => rfl)
    simpa using (hmul.div_const (‖posPart hk y‖ ^ 2))
  have hinner : HasDerivAt (fun s : ℝ => 1 - 2 * s / ‖posPart hk y‖ ^ 2)
      (-(2 / ‖posPart hk y‖ ^ 2)) t := by
    exact ((((hasDerivAt_const (c := (1 : ℝ)) t).sub hlin).congr_deriv
      (by ring)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl))
  have hderiv_sqrt : HasDerivAt (fun s : ℝ => Real.sqrt (1 - 2 * s / ‖posPart hk y‖ ^ 2))
      (1 / (2 * Real.sqrt (1 - 2 * t / ‖posPart hk y‖ ^ 2)) * (-(2 / ‖posPart hk y‖ ^ 2))) t := by
    exact ((Real.hasDerivAt_sqrt harg_ne).comp t hinner).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ => rfl)
  have hnorm_flow_sq : ‖posPart hk (modelFlow hk t y)‖ ^ 2 =
      ‖posPart hk y‖ ^ 2 * (1 - 2 * t / ‖posPart hk y‖ ^ 2) := by
    rw [modelFlow_posPart]
    rw [norm_smul]
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    rw [mul_pow]
    rw [Real.sq_sqrt harg_pos.le]
    ring
  have hscalar : (1 / (2 * Real.sqrt (1 - 2 * t / ‖posPart hk y‖ ^ 2)) *
        (-(2 / ‖posPart hk y‖ ^ 2))) =
      -(‖posPart hk (modelFlow hk t y)‖ ^ 2)⁻¹ *
        Real.sqrt (1 - 2 * t / ‖posPart hk y‖ ^ 2) := by
    rw [hnorm_flow_sq]
    exact scalar_aux harg_pos hpnz hsqrt_ne
  have hmain0 : HasDerivAt (fun s : ℝ =>
      (Real.sqrt (1 - 2 * s / ‖posPart hk y‖ ^ 2)) • posPart hk y j)
      ((1 / (2 * Real.sqrt (1 - 2 * t / ‖posPart hk y‖ ^ 2)) * (-(2 / ‖posPart hk y‖ ^ 2))) •
        posPart hk y j) t := by
    simpa using (hderiv_sqrt.smul_const (posPart hk y j))
  have hder_eq : (1 / (2 * Real.sqrt (1 - 2 * t / ‖posPart hk y‖ ^ 2)) *
        (-(2 / ‖posPart hk y‖ ^ 2))) • posPart hk y j =
      (-(‖posPart hk (modelFlow hk t y)‖ ^ 2)⁻¹ • posPart hk (modelFlow hk t y)) j := by
    rw [modelFlow_posPart]
    rw [show (1 / (2 * Real.sqrt (1 - 2 * t / ‖posPart hk y‖ ^ 2)) * (-(2 / ‖posPart hk y‖ ^ 2))) =
        -(‖posPart hk (modelFlow hk t y)‖ ^ 2)⁻¹ * Real.sqrt (1 - 2 * t / ‖posPart hk y‖ ^ 2) by
          exact hscalar]
    rw [modelFlow_posPart]
    simp
    ring
  exact hmain0.congr_deriv hder_eq

theorem hasDerivAt_modelFlow {n k : ℕ} (hk : k ≤ n) (t : ℝ) (y : MorseModel n)
    (hz : posPart hk (modelFlow hk t y) ≠ 0) :
    HasDerivAt (fun s : ℝ => modelFlow hk s y) (modelFlowField hk (modelFlow hk t y)) t := by
  rw [hasDerivAt_pi]
  intro i
  by_cases hi : i.val < k
  · let i' : Fin k := ⟨i.val, hi⟩
    have hi' : i = negIdx hk i' := by
      apply Fin.ext
      rfl
    rw [hi']
    have hconst : ∀ s : ℝ, modelFlow hk s y (negIdx hk i') = negPart hk y i' := by
      intro s
      dsimp [modelFlow]
      exact recombine_negPart hk (negPart hk y)
        ((Real.sqrt (1 - 2 * s / ‖posPart hk y‖ ^ 2)) • posPart hk y) i'
    have hfield : modelFlowField hk (modelFlow hk t y) (negIdx hk i') = 0 := by
      change negPart hk (modelFlowField hk (modelFlow hk t y)) i' = 0
      rw [negPart_modelFlowField]
      rfl
    simpa [hconst, hfield] using (hasDerivAt_const (c := negPart hk y i') t)
  · have hge : k ≤ i.val := le_of_not_gt hi
    let j : Fin (n - k) := ⟨i.val - k, by omega⟩
    have hji : i = posIdx hk j := by
      apply Fin.ext
      dsimp [posIdx, j]
      omega
    rw [hji]
    have hconst : ∀ s : ℝ, modelFlow hk s y (posIdx hk j) =
        (Real.sqrt (1 - 2 * s / ‖posPart hk y‖ ^ 2)) • posPart hk y j := by
      intro s
      dsimp [modelFlow]
      exact recombine_posPart hk (negPart hk y)
        ((Real.sqrt (1 - 2 * s / ‖posPart hk y‖ ^ 2)) • posPart hk y) j
    have hfield : modelFlowField hk (modelFlow hk t y) (posIdx hk j) =
        (-(‖posPart hk (modelFlow hk t y)‖ ^ 2)⁻¹ • posPart hk (modelFlow hk t y)) j := by
      change posPart hk (modelFlowField hk (modelFlow hk t y)) j = _
      rw [posPart_modelFlowField]
    have hder : HasDerivAt (fun s : ℝ =>
        (Real.sqrt (1 - 2 * s / ‖posPart hk y‖ ^ 2)) • posPart hk y j)
        ((-(‖posPart hk (modelFlow hk t y)‖ ^ 2)⁻¹ • posPart hk (modelFlow hk t y)) j) t :=
      hasDerivAt_modelFlow_posPart_apply hk t y j hz
    simpa [hconst, hfield] using hder

theorem modelFlow_norm_sq_le_add {n k : ℕ} (hk : k ≤ n) (ε : ℝ) (hε : 0 ≤ ε)
    {t : ℝ} (ht : |t| ≤ 2 * ε) (y : MorseModel n) :
    morseNorm n (modelFlow hk t y) ^ 2 ≤ morseNorm n y ^ 2 + 4 * ε := by
  have hnm := morseNorm_sq_eq_negPart_add_posPart hk (modelFlow hk t y)
  have hnm1 := morseNorm_sq_eq_negPart_add_posPart hk y
  have hneg : ‖negPart hk (modelFlow hk t y)‖ ^ 2 = ‖negPart hk y‖ ^ 2 := by
    rw [modelFlow_negPart]
  have hpos : ‖posPart hk (modelFlow hk t y)‖ ^ 2 ≤ ‖posPart hk y‖ ^ 2 + 4 * ε := by
    by_cases ht0 : 0 ≤ t
    · have hposle : ‖posPart hk (modelFlow hk t y)‖ ^ 2 ≤ ‖posPart hk y‖ ^ 2 := by
        rw [modelFlow_posPart]
        rw [norm_smul]
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
        rw [mul_pow]
        have hsqrt : Real.sqrt (1 - 2 * t / ‖posPart hk y‖ ^ 2) ^ 2 ≤ 1 := by
          by_cases harg : 0 ≤ 1 - 2 * t / ‖posPart hk y‖ ^ 2
          · rw [Real.sq_sqrt harg]
            have hle : 1 - 2 * t / ‖posPart hk y‖ ^ 2 ≤ 1 := by
              have h2 : 0 ≤ 2 * t / ‖posPart hk y‖ ^ 2 := by positivity
              nlinarith
            exact hle
          · have hsqrt0 : Real.sqrt (1 - 2 * t / ‖posPart hk y‖ ^ 2) = 0 :=
              Real.sqrt_eq_zero_of_nonpos (lt_of_not_ge harg).le
            rw [hsqrt0]
            simp
        nlinarith only [hsqrt, sq_nonneg (‖posPart hk y‖ : ℝ)]
      nlinarith only [hposle, hε]
    · have htneg : t < 0 := lt_of_not_ge ht0
      have hposle : ‖posPart hk (modelFlow hk t y)‖ ^ 2 ≤ ‖posPart hk y‖ ^ 2 + 4 * ε := by
        by_cases hpos0 : posPart hk y = 0
        · have hpos' : ‖posPart hk (modelFlow hk t y)‖ ^ 2 = 0 := by
            rw [modelFlow_posPart, hpos0]
            simp
          nlinarith only [hpos', hε]
        · have hpospos : 0 < ‖posPart hk y‖ := norm_pos_iff.mpr hpos0
          have hs : 0 ≤ -t := by linarith
          have hsq : ‖posPart hk (modelFlow hk t y)‖ ^ 2 = ‖posPart hk y‖ ^ 2 + 2 * (-t) := by
            simpa using (modelFlow_up_posPart_norm_sq hk (-t) y hs hpospos)
          have ht' : -t ≤ 2 * ε := by
            have habs : |t| = -t := abs_of_neg htneg
            rw [← habs]
            exact ht
          nlinarith only [hsq, ht']
      exact hposle
  nlinarith only [hnm, hnm1, hpos, hneg]

theorem modelFlow_posPart_ne_zero_of_negTime {n k : ℕ} (hk : k ≤ n) (t : ℝ) (y : MorseModel n)
    (ht : t ≤ 0) (hy : 0 < ‖posPart hk y‖) :
    posPart hk (modelFlow hk t y) ≠ 0 := by
  have hup := modelFlow_up_posPart_norm_sq hk (-t) y (by linarith : 0 ≤ -t) hy
  have hmain : ‖posPart hk (modelFlow hk t y)‖ ^ 2 = ‖posPart hk y‖ ^ 2 - 2 * t := by
    calc
      ‖posPart hk (modelFlow hk t y)‖ ^ 2 = ‖posPart hk y‖ ^ 2 + 2 * (-t) := by
        simpa only [neg_neg] using hup
      _ = ‖posPart hk y‖ ^ 2 - 2 * t := by ring
  have hpos : 0 < ‖posPart hk (modelFlow hk t y)‖ ^ 2 := by
    rw [hmain]
    nlinarith only [sq_pos_of_pos hy, ht]
  exact norm_ne_zero_iff.mp (sq_pos_iff.mp hpos)

theorem modelFlow_posPart_ne_zero_of_posTime {n k : ℕ} (hk : k ≤ n) (t : ℝ) (y : MorseModel n)
    (ht0 : 0 ≤ t) (ht : t < ‖posPart hk y‖ ^ 2 / 2) :
    posPart hk (modelFlow hk t y) ≠ 0 := by
  have hsq := modelFlow_posPart_norm_sq hk t y ht0 (le_of_lt ht)
  have hpos : 0 < ‖posPart hk (modelFlow hk t y)‖ ^ 2 := by
    rw [hsq]
    nlinarith only [ht0, ht]
  exact norm_ne_zero_iff.mp (sq_pos_iff.mp hpos)

theorem modelFlow_posPart_ne_zero_on_interval {n k : ℕ} (hk : k ≤ n) (a b : ℝ) (y : MorseModel n)
    (hy : 0 < ‖posPart hk y‖)
    (hbal : b ≤ ‖posPart hk y‖ ^ 2 / 2) :
    ∀ t ∈ Set.Ioo a b, posPart hk (modelFlow hk t y) ≠ 0 := by
  intro t ht
  by_cases ht0 : t ≤ 0
  · exact modelFlow_posPart_ne_zero_of_negTime hk t y ht0 hy
  · have htpos : 0 ≤ t := le_of_not_gt (by intro h; exact ht0 (le_of_lt h))
    have htle : t < ‖posPart hk y‖ ^ 2 / 2 := lt_of_lt_of_le ht.2 hbal
    exact modelFlow_posPart_ne_zero_of_posTime hk t y htpos htle

theorem modelFlow_posPart_norm_sq_ge_half_of_interval {n k : ℕ} (hk : k ≤ n)
    (a b : ℝ) (y : MorseModel n) (hy : 0 < ‖posPart hk y‖)
    (hbal : b ≤ ‖posPart hk y‖ ^ 2 / 4) :
    ∀ t ∈ Set.Ioo a b, ‖posPart hk y‖ ^ 2 / 2 ≤ ‖posPart hk (modelFlow hk t y)‖ ^ 2 := by
  intro t ht
  by_cases ht0 : t ≤ 0
  · have hup := modelFlow_up_posPart_norm_sq hk (-t) y (by linarith : 0 ≤ -t) hy
    have hmain : ‖posPart hk y‖ ^ 2 ≤ ‖posPart hk (modelFlow hk t y)‖ ^ 2 := by
      rw [show ‖posPart hk (modelFlow hk t y)‖ ^ 2 = ‖posPart hk y‖ ^ 2 + 2 * (-t) by
        simpa [neg_neg] using hup]
      nlinarith only [ht0]
    nlinarith
  · have htpos : 0 ≤ t := le_of_not_gt (by intro h; exact ht0 (le_of_lt h))
    have htle : t ≤ ‖posPart hk y‖ ^ 2 / 2 := by
      have hbpos : 0 < b := lt_of_le_of_lt htpos ht.2
      have htlt : t < ‖posPart hk y‖ ^ 2 / 4 := lt_of_lt_of_le ht.2 hbal
      nlinarith only [htlt]
    have hsq := modelFlow_posPart_norm_sq hk t y htpos htle
    have hmain : ‖posPart hk y‖ ^ 2 / 2 ≤ ‖posPart hk (modelFlow hk t y)‖ ^ 2 := by
      rw [hsq]
      have htlt : t < ‖posPart hk y‖ ^ 2 / 4 := lt_of_lt_of_le ht.2 hbal
      nlinarith
    exact hmain

theorem modelFlow_posPart_ge_eps_of_interval {n k : ℕ} (hk : k ≤ n) (ε₁ : ℝ)
    (a b : ℝ) (y : MorseModel n) (hy : 0 < ‖posPart hk y‖)
    (hbal : b ≤ ‖posPart hk y‖ ^ 2 / 4)
    (hε : ε₁ ^ 2 ≤ ‖posPart hk y‖ ^ 2 / 2) :
    ∀ t ∈ Set.Ioo a b, ε₁ ≤ ‖posPart hk (modelFlow hk t y)‖ := by
  have hsq := modelFlow_posPart_norm_sq_ge_half_of_interval hk a b y hy hbal
  intro t ht
  have hmain : ε₁ ^ 2 ≤ ‖posPart hk (modelFlow hk t y)‖ ^ 2 :=
    le_trans hε (hsq t ht)
  by_cases hε10 : 0 ≤ ε₁
  · have hnonneg' : 0 ≤ ‖posPart hk (modelFlow hk t y)‖ := norm_nonneg _
    have habs := sq_le_sq.mp hmain
    rwa [abs_of_nonneg hε10, abs_of_nonneg hnonneg'] at habs
  · have hlt : ε₁ < 0 := lt_of_not_ge hε10
    exact le_trans (le_of_lt hlt) (norm_nonneg _)

theorem modelFlow_norm_lt_of_abs_bound {n k : ℕ} (hk : k ≤ n) (ε : ℝ) (hε : 0 ≤ ε)
    {t : ℝ} (ht : |t| ≤ 2 * ε) {y : MorseModel n} {ρ ρ' : ℝ} (hρ' : 0 ≤ ρ')
    (hy : morseNorm n y < ρ) (hρρ' : ρ ^ 2 + 4 * ε < ρ' ^ 2) :
    morseNorm n (modelFlow hk t y) < ρ' := by
  have hsq := modelFlow_norm_sq_le_add hk ε hε ht y
  have hy' : morseNorm n y ^ 2 < ρ ^ 2 := by
    have hle : 0 ≤ morseNorm n y := norm_nonneg _
    nlinarith only [hy, hle, sq_nonneg ρ]
  have hsq' : morseNorm n (modelFlow hk t y) ^ 2 < ρ' ^ 2 := by
    nlinarith only [hsq, hy', hρρ']
  have hle : 0 ≤ morseNorm n (modelFlow hk t y) := norm_nonneg _
  nlinarith only [hsq', hρ', hle, sq_nonneg ρ']

/-! ## The model handle -/

def modelHandleMap {n k : ℕ} (hk : k ≤ n) (ε r : ℝ)
    (p : StandardHandle k (n - k)) : MorseModel n :=
  recombine hk
    ((Real.sqrt (2 * ε + r ^ 2 * ‖(p.2 : EuclideanSpace ℝ (Fin (n - k)))‖ ^ 2)) •
      (p.1 : EuclideanSpace ℝ (Fin k)))
    (r • (p.2 : EuclideanSpace ℝ (Fin (n - k))))

theorem negPart_cellMap_smul {n k : ℕ} (hk : k ≤ n) (ε : ℝ)
    (u : EuclideanSpace ℝ (Fin k)) :
    negPart hk (cellMap ε u) = ε • u := by
  ext i
  rw [negPart_cellMap_apply]
  rfl

theorem modelHandleMap_negPart {n k : ℕ} (hk : k ≤ n) (ε r : ℝ)
    (p : StandardHandle k (n - k)) :
    negPart hk (modelHandleMap hk ε r p) =
      (Real.sqrt (2 * ε + r ^ 2 * ‖(p.2 : EuclideanSpace ℝ (Fin (n - k)))‖ ^ 2)) •
        (p.1 : EuclideanSpace ℝ (Fin k)) := by
  dsimp [modelHandleMap]
  rw [negPart_recombine]

theorem modelHandleMap_negPart_norm_sq_le {n k : ℕ} (hk : k ≤ n) (ε r : ℝ) (hε : 0 ≤ ε)
    (p : StandardHandle k (n - k)) :
    ‖negPart hk (modelHandleMap hk ε r p)‖ ^ 2 ≤ 2 * ε + r ^ 2 := by
  have h1sq : ‖(p.1 : EuclideanSpace ℝ (Fin k))‖ ^ 2 ≤ 1 := by
    have hneg : -1 ≤ ‖(p.1 : EuclideanSpace ℝ (Fin k))‖ := by
      linarith [norm_nonneg (p.1 : EuclideanSpace ℝ (Fin k))]
    exact (sq_le_sq' hneg p.1.2).trans_eq (by norm_num : (1 : ℝ) ^ 2 = 1)
  have h2sq : ‖(p.2 : EuclideanSpace ℝ (Fin (n - k)))‖ ^ 2 ≤ 1 := by
    have hneg : -1 ≤ ‖(p.2 : EuclideanSpace ℝ (Fin (n - k)))‖ := by
      linarith [norm_nonneg (p.2 : EuclideanSpace ℝ (Fin (n - k)))]
    exact (sq_le_sq' hneg p.2.2).trans_eq (by norm_num : (1 : ℝ) ^ 2 = 1)
  calc
    ‖negPart hk (modelHandleMap hk ε r p)‖ ^ 2
        = (2 * ε + r ^ 2 * ‖(p.2 : EuclideanSpace ℝ (Fin (n - k)))‖ ^ 2) *
            ‖(p.1 : EuclideanSpace ℝ (Fin k))‖ ^ 2 := by
          rw [modelHandleMap_negPart]
          rw [norm_smul]
          rw [Real.norm_eq_abs]
          rw [abs_of_nonneg (Real.sqrt_nonneg _)]
          rw [mul_pow]
          rw [Real.sq_sqrt (by positivity : 0 ≤ 2 * ε + r ^ 2 * ‖(p.2 : EuclideanSpace ℝ (Fin (n - k)))‖ ^ 2)]
    _ ≤ (2 * ε + r ^ 2 * ‖(p.2 : EuclideanSpace ℝ (Fin (n - k)))‖ ^ 2) * 1 := by
      exact mul_le_mul_of_nonneg_left h1sq (by positivity)
    _ ≤ 2 * ε + r ^ 2 := by
      nlinarith only [h2sq, hε, sq_nonneg r]
    _ = 2 * ε + r ^ 2 := rfl

theorem modelHandleMap_posPart {n k : ℕ} (hk : k ≤ n) (ε r : ℝ)
    (p : StandardHandle k (n - k)) :
    posPart hk (modelHandleMap hk ε r p) =
      r • (p.2 : EuclideanSpace ℝ (Fin (n - k))) := by
  dsimp [modelHandleMap]
  rw [posPart_recombine]

theorem modelHandleMap_f_value {n k : ℕ} (hk : k ≤ n) (c ε r : ℝ) (hε : 0 ≤ ε)
    (p : StandardHandle k (n - k)) :
    morseNormalForm hk c (modelHandleMap hk ε r p) =
      c + (1 / 2) *
        (-((2 * ε + r ^ 2 * ‖(p.2 : EuclideanSpace ℝ (Fin (n - k)))‖ ^ 2) *
            ‖(p.1 : EuclideanSpace ℝ (Fin k))‖ ^ 2) +
          r ^ 2 * ‖(p.2 : EuclideanSpace ℝ (Fin (n - k)))‖ ^ 2) := by
  dsimp [modelHandleMap]
  rw [← negPart_cellMap_smul hk]
  have hrec := morseNormalForm_recombine hk c
    (Real.sqrt (2 * ε + r ^ 2 * ‖(p.2 : EuclideanSpace ℝ (Fin (n - k)))‖ ^ 2))
    (p.1 : EuclideanSpace ℝ (Fin k)) (r • (p.2 : EuclideanSpace ℝ (Fin (n - k))))
  rw [hrec]
  have hsq : (Real.sqrt (2 * ε + r ^ 2 * ‖(p.2 : EuclideanSpace ℝ (Fin (n - k)))‖ ^ 2)) ^ 2 =
      2 * ε + r ^ 2 * ‖(p.2 : EuclideanSpace ℝ (Fin (n - k)))‖ ^ 2 := by
    rw [Real.sq_sqrt (by positivity : 0 ≤ 2 * ε + r ^ 2 * ‖(p.2 : EuclideanSpace ℝ (Fin (n - k)))‖ ^ 2)]
  have hnorm : ‖(r • (p.2 : EuclideanSpace ℝ (Fin (n - k))) : EuclideanSpace ℝ (Fin (n - k)))‖ ^ 2 =
      r ^ 2 * ‖(p.2 : EuclideanSpace ℝ (Fin (n - k)))‖ ^ 2 := by
    rw [norm_smul]
    rw [Real.norm_eq_abs]
    rw [mul_pow]
    rw [sq_abs]
  rw [hsq, hnorm]
  ring

theorem modelHandleMap_f_sub {n k : ℕ} (hk : k ≤ n) (c ε r : ℝ) (hε : 0 ≤ ε)
    (p : StandardHandle k (n - k)) :
    morseNormalForm hk c (modelHandleMap hk ε r p) - (c - ε) =
      (1 / 2) * (2 * ε + r ^ 2 * ‖(p.2 : EuclideanSpace ℝ (Fin (n - k)))‖ ^ 2) *
        (1 - ‖(p.1 : EuclideanSpace ℝ (Fin k))‖ ^ 2) := by
  have hval := modelHandleMap_f_value hk c ε r hε p
  rw [hval]
  ring

theorem modelHandleMap_f_ge {n k : ℕ} (hk : k ≤ n) (c ε r : ℝ) (hε : 0 ≤ ε)
    (p : StandardHandle k (n - k)) :
    c - ε ≤ morseNormalForm hk c (modelHandleMap hk ε r p) := by
  rw [← sub_nonneg]
  rw [modelHandleMap_f_sub hk c ε r hε]
  have hnonneg : 0 ≤ 2 * ε + r ^ 2 * ‖(p.2 : EuclideanSpace ℝ (Fin (n - k)))‖ ^ 2 := by positivity
  have hle : ‖(p.1 : EuclideanSpace ℝ (Fin k))‖ ^ 2 ≤ 1 := by
    have hneg : -1 ≤ ‖(p.1 : EuclideanSpace ℝ (Fin k))‖ := by
      linarith [norm_nonneg (p.1 : EuclideanSpace ℝ (Fin k))]
    exact (sq_le_sq' hneg p.1.2).trans_eq (by norm_num : (1 : ℝ) ^ 2 = 1)
  nlinarith only [hnonneg, hle]

theorem modelHandleMap_f_le {n k : ℕ} (hk : k ≤ n) (c ε r : ℝ) (hε : 0 ≤ ε)
    (p : StandardHandle k (n - k)) :
    morseNormalForm hk c (modelHandleMap hk ε r p) ≤ c + r ^ 2 / 2 := by
  rw [modelHandleMap_f_value hk c ε r hε p]
  have hx : 0 ≤ ‖(p.1 : EuclideanSpace ℝ (Fin k))‖ ^ 2 := sq_nonneg _
  have hw : ‖(p.2 : EuclideanSpace ℝ (Fin (n - k)))‖ ^ 2 ≤ 1 := by
    have hneg : -1 ≤ ‖(p.2 : EuclideanSpace ℝ (Fin (n - k)))‖ := by
      linarith [norm_nonneg (p.2 : EuclideanSpace ℝ (Fin (n - k)))]
    exact (sq_le_sq' hneg p.2.2).trans_eq (by norm_num : (1 : ℝ) ^ 2 = 1)
  have hnonneg : 0 ≤ (2 * ε + r ^ 2 * ‖(p.2 : EuclideanSpace ℝ (Fin (n - k)))‖ ^ 2) *
      ‖(p.1 : EuclideanSpace ℝ (Fin k))‖ ^ 2 := by positivity
  have hwle : r ^ 2 * ‖(p.2 : EuclideanSpace ℝ (Fin (n - k)))‖ ^ 2 ≤ r ^ 2 := by
    simpa using (mul_le_mul_of_nonneg_left hw (sq_nonneg r))
  nlinarith only [hnonneg, hwle]

theorem modelHandleMap_f_eq_lower_iff {n k : ℕ} (hk : k ≤ n) (c ε r : ℝ) (hε : 0 < ε)
    (p : StandardHandle k (n - k)) :
    morseNormalForm hk c (modelHandleMap hk ε r p) = c - ε ↔
      ‖(p.1 : EuclideanSpace ℝ (Fin k))‖ = 1 := by
  rw [← sub_eq_zero]
  rw [modelHandleMap_f_sub hk c ε r (le_of_lt hε)]
  constructor
  · intro h
    have hmain : (1 / 2 : ℝ) * (2 * ε + r ^ 2 * ‖(p.2 : EuclideanSpace ℝ (Fin (n - k)))‖ ^ 2) ≠ 0 := by
      positivity
    have hzero : 1 - ‖(p.1 : EuclideanSpace ℝ (Fin k))‖ ^ 2 = 0 :=
      (mul_eq_zero.mp h).resolve_left hmain
    have hsq : ‖(p.1 : EuclideanSpace ℝ (Fin k))‖ ^ 2 = 1 := by linarith
    rcases sq_eq_one_iff.mp hsq with h1 | h2
    · exact h1
    · linarith [norm_nonneg (p.1 : EuclideanSpace ℝ (Fin k))]
  · intro h
    rw [h]
    ring

theorem modelHandleMap_f_boundary {n k : ℕ} (hk : k ≤ n) (c ε r : ℝ)
    (hε : 0 ≤ ε) (u : CellBoundary k) (w : ClosedCell (n - k)) :
    morseNormalForm hk c (modelHandleMap hk ε r (cellBoundaryInclusion k u, w)) = c - ε := by
  rw [modelHandleMap_f_value hk c ε r hε]
  simp only [cellBoundaryInclusion]
  rw [u.2]
  ring

theorem modelHandleMap_norm_le {n k : ℕ} (hk : k ≤ n) (ε r : ℝ) (hε : 0 ≤ ε)
    (p : StandardHandle k (n - k)) :
    morseNorm n (modelHandleMap hk ε r p) ≤ Real.sqrt (2 * ε + 2 * r ^ 2) := by
  apply le_of_sq_le_sq
  · change morseNorm n (recombine hk
      ((Real.sqrt (2 * ε + r ^ 2 * ‖(p.2 : EuclideanSpace ℝ (Fin (n - k)))‖ ^ 2)) •
        (p.1 : EuclideanSpace ℝ (Fin k)))
      (r • (p.2 : EuclideanSpace ℝ (Fin (n - k))))) ^ 2 ≤
      (Real.sqrt (2 * ε + 2 * r ^ 2)) ^ 2
    rw [morseNorm_recombine_sq hk
      ((Real.sqrt (2 * ε + r ^ 2 * ‖(p.2 : EuclideanSpace ℝ (Fin (n - k)))‖ ^ 2)) •
        (p.1 : EuclideanSpace ℝ (Fin k)))
      (r • (p.2 : EuclideanSpace ℝ (Fin (n - k))))]
    have h1 : ‖((Real.sqrt (2 * ε + r ^ 2 * ‖(p.2 : EuclideanSpace ℝ (Fin (n - k)))‖ ^ 2)) •
        (p.1 : EuclideanSpace ℝ (Fin k)))‖ ^ 2 ≤ 2 * ε + r ^ 2 := by
      rw [norm_smul]
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
      rw [mul_pow]
      rw [Real.sq_sqrt (by positivity : 0 ≤ 2 * ε + r ^ 2 * ‖(p.2 : EuclideanSpace ℝ (Fin (n - k)))‖ ^ 2)]
      have hx : ‖(p.1 : EuclideanSpace ℝ (Fin k))‖ ^ 2 ≤ 1 := by
        have hneg : -1 ≤ ‖(p.1 : EuclideanSpace ℝ (Fin k))‖ := by
          linarith [norm_nonneg (p.1 : EuclideanSpace ℝ (Fin k))]
        exact (sq_le_sq' hneg p.1.2).trans_eq (by norm_num : (1 : ℝ) ^ 2 = 1)
      have hw : ‖(p.2 : EuclideanSpace ℝ (Fin (n - k)))‖ ^ 2 ≤ 1 := by
        have hneg : -1 ≤ ‖(p.2 : EuclideanSpace ℝ (Fin (n - k)))‖ := by
          linarith [norm_nonneg (p.2 : EuclideanSpace ℝ (Fin (n - k)))]
        exact (sq_le_sq' hneg p.2.2).trans_eq (by norm_num : (1 : ℝ) ^ 2 = 1)
      have hcore : (2 * ε + r ^ 2 * ‖(p.2 : EuclideanSpace ℝ (Fin (n - k)))‖ ^ 2) *
          ‖(p.1 : EuclideanSpace ℝ (Fin k))‖ ^ 2 ≤
          2 * ε + r ^ 2 * ‖(p.2 : EuclideanSpace ℝ (Fin (n - k)))‖ ^ 2 := by
        simpa using mul_le_mul_of_nonneg_left hx
          (by positivity : 0 ≤ 2 * ε + r ^ 2 * ‖(p.2 : EuclideanSpace ℝ (Fin (n - k)))‖ ^ 2)
      have hA : 2 * ε + r ^ 2 * ‖(p.2 : EuclideanSpace ℝ (Fin (n - k)))‖ ^ 2 ≤ 2 * ε + r ^ 2 := by
        nlinarith only [hw, sq_nonneg r]
      exact le_trans hcore hA
    have h2 : ‖(r • (p.2 : EuclideanSpace ℝ (Fin (n - k))) : EuclideanSpace ℝ (Fin (n - k)))‖ ^ 2 ≤ r ^ 2 := by
      rw [norm_smul]
      rw [Real.norm_eq_abs]
      rw [mul_pow]
      rw [sq_abs]
      have hw : ‖(p.2 : EuclideanSpace ℝ (Fin (n - k)))‖ ^ 2 ≤ 1 := by
        have hneg : -1 ≤ ‖(p.2 : EuclideanSpace ℝ (Fin (n - k)))‖ := by
          linarith [norm_nonneg (p.2 : EuclideanSpace ℝ (Fin (n - k)))]
        exact (sq_le_sq' hneg p.2.2).trans_eq (by norm_num : (1 : ℝ) ^ 2 = 1)
      nlinarith only [hw]
    have hR2 : 2 * ε + 2 * r ^ 2 ≤ (Real.sqrt (2 * ε + 2 * r ^ 2)) ^ 2 := by
      rw [Real.sq_sqrt (by positivity : 0 ≤ 2 * ε + 2 * r ^ 2)]
    nlinarith only [h1, h2, hR2]
  · exact Real.sqrt_nonneg _

theorem modelHandleMap_injective {n k : ℕ} (hk : k ≤ n) (ε r : ℝ) (hε : 0 < ε)
    (hr : r ≠ 0) :
    Function.Injective (modelHandleMap hk ε r) := by
  intro p q h
  have hneg := congrArg (negPart hk) h
  have hpos := congrArg (posPart hk) h
  simp only [modelHandleMap_negPart, modelHandleMap_posPart] at hneg hpos
  have hw : (p.2 : EuclideanSpace ℝ (Fin (n - k))) = (q.2 : EuclideanSpace ℝ (Fin (n - k))) :=
    (smul_right_injective (EuclideanSpace ℝ (Fin (n - k))) (r := r) hr) hpos
  have hscale : Real.sqrt (2 * ε + r ^ 2 * ‖(p.2 : EuclideanSpace ℝ (Fin (n - k)))‖ ^ 2) =
      Real.sqrt (2 * ε + r ^ 2 * ‖(q.2 : EuclideanSpace ℝ (Fin (n - k)))‖ ^ 2) := by
    rw [hw]
  have hneg' : (Real.sqrt (2 * ε + r ^ 2 * ‖(q.2 : EuclideanSpace ℝ (Fin (n - k)))‖ ^ 2)) •
        (p.1 : EuclideanSpace ℝ (Fin k)) =
      (Real.sqrt (2 * ε + r ^ 2 * ‖(q.2 : EuclideanSpace ℝ (Fin (n - k)))‖ ^ 2)) •
        (q.1 : EuclideanSpace ℝ (Fin k)) := by
    simpa [hscale] using hneg
  have hu : (p.1 : EuclideanSpace ℝ (Fin k)) = (q.1 : EuclideanSpace ℝ (Fin k)) :=
    (smul_right_injective (EuclideanSpace ℝ (Fin k))
      (r := Real.sqrt (2 * ε + r ^ 2 * ‖(q.2 : EuclideanSpace ℝ (Fin (n - k)))‖ ^ 2)) (by positivity))
      hneg'
  apply Prod.ext
  · apply Subtype.ext
    exact hu
  · apply Subtype.ext
    exact hw

theorem modelHandleMap_attachingRegion {n k : ℕ} (hk : k ≤ n) (ε r : ℝ)
    (u : CellBoundary k) (w : ClosedCell (n - k)) :
    modelHandleMap hk ε r (cellBoundaryInclusion k u, w) =
      recombine hk (negPart hk (cellMap (Real.sqrt (2 * ε + r ^ 2 * ‖(w : EuclideanSpace ℝ (Fin (n - k)))‖ ^ 2))
        (u : EuclideanSpace ℝ (Fin k)))) (r • (w : EuclideanSpace ℝ (Fin (n - k)))) := by
  dsimp [modelHandleMap, cellBoundaryInclusion]
  rw [negPart_cellMap_smul]

def modelHandle {n k : ℕ} (hk : k ≤ n) (ε r : ℝ) : Set (MorseModel n) :=
  {y : MorseModel n | ‖posPart hk y‖ ^ 2 ≤ r ^ 2 ∧
    ‖negPart hk y‖ ^ 2 ≤ ‖posPart hk y‖ ^ 2 + 2 * ε}

theorem modelFlow_mem_handle_of_up_le {n k : ℕ} (hk : k ≤ n) (c ε r : ℝ)
    {z : MorseModel n} (hz : morseNormalForm hk c z = c - ε)
    {L : ℝ} (hL0 : 0 ≤ L) (hL : L ≤ (r ^ 2 - ‖posPart hk z‖ ^ 2) / 2)
    (hzpos : 0 < ‖posPart hk z‖) :
    modelFlow hk (-L) z ∈ modelHandle hk ε r := by
  dsimp [modelHandle]
  have hnorm : ‖posPart hk (modelFlow hk (-L) z)‖ ^ 2 = ‖posPart hk z‖ ^ 2 + 2 * L :=
    modelFlow_up_posPart_norm_sq hk L z hL0 hzpos
  have hneg : ‖negPart hk (modelFlow hk (-L) z)‖ ^ 2 = ‖negPart hk z‖ ^ 2 := by
    rw [modelFlow_negPart]
  have hzsplit := morseNormalForm_split hk c z
  have hnegeq : ‖negPart hk z‖ ^ 2 = ‖posPart hk z‖ ^ 2 + 2 * ε := by
    nlinarith only [hzsplit, hz]
  constructor
  · nlinarith only [hnorm, hL]
  · nlinarith only [hneg, hnorm, hnegeq, hL0]

theorem modelHandleMap_mem {n k : ℕ} (hk : k ≤ n) (ε r : ℝ) (hε : 0 ≤ ε)
    (p : StandardHandle k (n - k)) :
    modelHandleMap hk ε r p ∈ modelHandle hk ε r := by
  dsimp [modelHandle]
  constructor
  · rw [modelHandleMap_posPart]
    rw [norm_smul]
    rw [Real.norm_eq_abs]
    rw [mul_pow]
    rw [sq_abs]
    have hw : ‖(p.2 : EuclideanSpace ℝ (Fin (n - k)))‖ ^ 2 ≤ 1 := by
      have hneg : -1 ≤ ‖(p.2 : EuclideanSpace ℝ (Fin (n - k)))‖ := by
        linarith [norm_nonneg (p.2 : EuclideanSpace ℝ (Fin (n - k)))]
      exact (sq_le_sq' hneg p.2.2).trans_eq (by norm_num : (1 : ℝ) ^ 2 = 1)
    nlinarith only [hw]
  · rw [modelHandleMap_posPart, modelHandleMap_negPart]
    rw [norm_smul]
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    rw [mul_pow]
    rw [Real.sq_sqrt (by positivity : 0 ≤ 2 * ε + r ^ 2 * ‖(p.2 : EuclideanSpace ℝ (Fin (n - k)))‖ ^ 2)]
    rw [norm_smul]
    rw [Real.norm_eq_abs]
    rw [mul_pow]
    rw [sq_abs]
    have hx : ‖(p.1 : EuclideanSpace ℝ (Fin k))‖ ^ 2 ≤ 1 := by
      have hneg : -1 ≤ ‖(p.1 : EuclideanSpace ℝ (Fin k))‖ := by
        linarith [norm_nonneg (p.1 : EuclideanSpace ℝ (Fin k))]
      exact (sq_le_sq' hneg p.1.2).trans_eq (by norm_num : (1 : ℝ) ^ 2 = 1)
    have hw : ‖(p.2 : EuclideanSpace ℝ (Fin (n - k)))‖ ^ 2 ≤ 1 := by
      have hneg : -1 ≤ ‖(p.2 : EuclideanSpace ℝ (Fin (n - k)))‖ := by
        linarith [norm_nonneg (p.2 : EuclideanSpace ℝ (Fin (n - k)))]
      exact (sq_le_sq' hneg p.2.2).trans_eq (by norm_num : (1 : ℝ) ^ 2 = 1)
    have hcore : (2 * ε + r ^ 2 * ‖(p.2 : EuclideanSpace ℝ (Fin (n - k)))‖ ^ 2) *
        ‖(p.1 : EuclideanSpace ℝ (Fin k))‖ ^ 2 ≤
        2 * ε + r ^ 2 * ‖(p.2 : EuclideanSpace ℝ (Fin (n - k)))‖ ^ 2 := by
      simpa using mul_le_mul_of_nonneg_left hx
        (by positivity : 0 ≤ 2 * ε + r ^ 2 * ‖(p.2 : EuclideanSpace ℝ (Fin (n - k)))‖ ^ 2)
    nlinarith only [hcore]

theorem mem_modelHandle {n k : ℕ} (hk : k ≤ n) (ε r : ℝ) (hε : 0 < ε) (hr : r ≠ 0)
    (y : MorseModel n) :
    y ∈ modelHandle hk ε r ↔
      ∃ p : StandardHandle k (n - k), modelHandleMap hk ε r p = y := by
  constructor
  · intro hy
    dsimp [modelHandle] at hy
    rcases hy with ⟨hb, ha⟩
    let a : EuclideanSpace ℝ (Fin k) := negPart hk y
    let b : EuclideanSpace ℝ (Fin (n - k)) := posPart hk y
    have hscale : 0 < Real.sqrt (2 * ε + ‖b‖ ^ 2) := by
      have hpos : 0 < 2 * ε + ‖b‖ ^ 2 := by positivity
      exact Real.sqrt_pos.2 hpos
    let x : EuclideanSpace ℝ (Fin k) := (Real.sqrt (2 * ε + ‖b‖ ^ 2))⁻¹ • a
    have hx' : ‖x‖ ^ 2 ≤ 1 := by
      dsimp [x]
      rw [norm_smul]
      rw [Real.norm_eq_abs]
      rw [mul_pow]
      rw [sq_abs]
      rw [inv_pow]
      rw [Real.sq_sqrt (by positivity : 0 ≤ 2 * ε + ‖b‖ ^ 2)]
      rw [mul_comm]
      rw [← div_eq_mul_inv]
      rw [div_le_one (by positivity : 0 < 2 * ε + ‖b‖ ^ 2)]
      nlinarith only [ha]
    have hxle : ‖x‖ ≤ 1 := by
      exact le_of_sq_le_sq (by simpa using hx') (by norm_num)
    let w : EuclideanSpace ℝ (Fin (n - k)) := r⁻¹ • b
    have hw' : ‖w‖ ^ 2 ≤ 1 := by
      dsimp [w]
      rw [norm_smul]
      rw [Real.norm_eq_abs]
      rw [mul_pow]
      rw [sq_abs]
      rw [inv_pow]
      rw [mul_comm]
      rw [← div_eq_mul_inv]
      rw [div_le_one (sq_pos_of_ne_zero hr)]
      exact hb
    have hwle : ‖w‖ ≤ 1 := by
      exact le_of_sq_le_sq (by simpa using hw') (by norm_num)
    have hw2 : r ^ 2 * ‖w‖ ^ 2 = ‖b‖ ^ 2 := by
      dsimp [w]
      calc
        r ^ 2 * ‖(r⁻¹ • b : EuclideanSpace ℝ (Fin (n - k)))‖ ^ 2 =
            r ^ 2 * ((r⁻¹) ^ 2 * ‖b‖ ^ 2) := by
              rw [norm_smul]
              rw [Real.norm_eq_abs]
              rw [mul_pow]
              rw [sq_abs]
        _ = (r ^ 2 * (r ^ 2)⁻¹) * ‖b‖ ^ 2 := by
          rw [inv_pow]
          ring
        _ = ‖b‖ ^ 2 := by
          rw [mul_inv_cancel₀ (pow_ne_zero 2 hr), one_mul]
    have hcore_eq : Real.sqrt (2 * ε + r ^ 2 * ‖w‖ ^ 2) =
        Real.sqrt (2 * ε + ‖b‖ ^ 2) := by
      rw [hw2]
    have hcore_scale : Real.sqrt (2 * ε + ‖b‖ ^ 2) *
        (Real.sqrt (2 * ε + ‖b‖ ^ 2))⁻¹ = 1 := by
      exact mul_inv_cancel₀ (ne_of_gt hscale)
    have hsmul1 : (Real.sqrt (2 * ε + ‖b‖ ^ 2)) •
        ((Real.sqrt (2 * ε + ‖b‖ ^ 2))⁻¹ • a) = a := by
      rw [smul_smul]
      rw [hcore_scale, one_smul]
    have hsmul2 : r • (r⁻¹ • b) = b := by
      rw [smul_smul]
      rw [mul_inv_cancel₀ hr, one_smul]
    refine ⟨(⟨x, hxle⟩, ⟨w, hwle⟩), ?_⟩
    dsimp [modelHandleMap, x, w]
    rw [hcore_eq]
    rw [hsmul1, hsmul2]
    change recombine hk (negPart hk y) (posPart hk y) = y
    exact recombine_decompose hk y
  · intro hp
    rcases hp with ⟨p, rfl⟩
    exact modelHandleMap_mem hk ε r (le_of_lt hε) p

noncomputable def modelLowerAttachingChartPoint {n k : ℕ} (hk : k ≤ n) (ε : ℝ)
    (y : MorseModel n) : MorseModel n :=
  recombine hk (negPart hk y)
    (Real.sqrt (‖negPart hk y‖ ^ 2 - 2 * ε) • ((‖posPart hk y‖)⁻¹ • posPart hk y))

theorem modelLowerAttachingChartPoint_negPart {n k : ℕ} (hk : k ≤ n) (ε : ℝ)
    (y : MorseModel n) :
    negPart hk (modelLowerAttachingChartPoint hk ε y) = negPart hk y := by
  dsimp [modelLowerAttachingChartPoint]
  rw [negPart_recombine]

theorem modelLowerAttachingChartPoint_posPart_norm_sq {n k : ℕ} (hk : k ≤ n) (ε : ℝ)
    {y : MorseModel n} (hpos : posPart hk y ≠ 0)
    (hε : ‖negPart hk y‖ ^ 2 - 2 * ε ≥ 0) :
    ‖posPart hk (modelLowerAttachingChartPoint hk ε y)‖ ^ 2 = ‖negPart hk y‖ ^ 2 - 2 * ε := by
  dsimp [modelLowerAttachingChartPoint]
  rw [posPart_recombine]
  rw [norm_smul]
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  rw [mul_pow]
  rw [Real.sq_sqrt hε]
  have hnorm : ‖((‖posPart hk y‖)⁻¹ • posPart hk y : EuclideanSpace ℝ (Fin (n - k)))‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg (norm_nonneg _)]
    rw [inv_mul_cancel₀ (norm_ne_zero_iff.mpr hpos)]
  rw [hnorm]
  ring

theorem modelLowerAttachingChartPoint_fix {n k : ℕ} (hk : k ≤ n) (ε : ℝ)
    {y : MorseModel n} (hpos : posPart hk y ≠ 0)
    (hfix : ‖posPart hk y‖ ^ 2 = ‖negPart hk y‖ ^ 2 - 2 * ε) :
    modelLowerAttachingChartPoint hk ε y = y := by
  dsimp [modelLowerAttachingChartPoint]
  rw [← recombine_decompose hk y]
  simp only [negPart_recombine, posPart_recombine]
  have hsqrt : Real.sqrt (‖negPart hk y‖ ^ 2 - 2 * ε) = ‖posPart hk y‖ := by
    rw [← hfix]
    exact Real.sqrt_sq_eq_abs (‖posPart hk y‖) |>.trans (abs_of_nonneg (norm_nonneg _))
  have hsmul' : Real.sqrt (‖negPart hk y‖ ^ 2 - 2 * ε) •
      ((‖posPart hk y‖)⁻¹ • posPart hk y) = posPart hk y := by
    rw [hsqrt]
    rw [smul_smul]
    rw [mul_inv_cancel₀ (norm_ne_zero_iff.mpr hpos)]
    rw [one_smul]
  rw [hsmul']

theorem modelLowerAttachingChartPoint_mem_modelHandle_sublevel {n k : ℕ} (hk : k ≤ n)
    (c ε r : ℝ) (hε : 0 ≤ ε) {y : MorseModel n} (hpos : posPart hk y ≠ 0)
    (hneg : ‖negPart hk y‖ ≤ r) (hlo : 2 * ε ≤ ‖negPart hk y‖ ^ 2) :
    modelLowerAttachingChartPoint hk ε y ∈ modelHandle hk ε r ∧
      morseNormalForm hk c (modelLowerAttachingChartPoint hk ε y) ≤ c - ε := by
  let z := modelLowerAttachingChartPoint hk ε y
  have hε' : 0 ≤ ‖negPart hk y‖ ^ 2 - 2 * ε := by linarith
  have hpnorm : ‖posPart hk z‖ ^ 2 = ‖negPart hk y‖ ^ 2 - 2 * ε := by
    dsimp [z]
    exact modelLowerAttachingChartPoint_posPart_norm_sq hk ε hpos hε'
  have hn : negPart hk z = negPart hk y := by
    dsimp [z]
    exact modelLowerAttachingChartPoint_negPart hk ε y
  constructor
  · dsimp [modelHandle]
    constructor
    · rw [hpnorm]
      have hle : ‖negPart hk y‖ ^ 2 ≤ r ^ 2 := by
        exact sq_le_sq' (by linarith [norm_nonneg (negPart hk y)]) hneg
      nlinarith only [hε, hle]
    · rw [hn, hpnorm]
      nlinarith
  · rw [morseNormalForm_split hk c z, hn, hpnorm]
    nlinarith

theorem modelHandle_meets_lower_sublevel {n k : ℕ} (hk : k ≤ n) (c ε r : ℝ) (hε : 0 < ε)
    (hr : r ≠ 0) :
    modelHandle hk ε r ∩ sublevel (morseNormalForm hk c) (c - ε) =
      Set.range (fun p : CellBoundary k × ClosedCell (n - k) =>
        modelHandleMap hk ε r (cellBoundaryInclusion k p.1, p.2)) := by
  ext y
  constructor
  · intro hy
    rcases hy with ⟨hyh, hyl⟩
    have hmem := (mem_modelHandle hk ε r hε hr y).1 hyh
    rcases hmem with ⟨p, hp⟩
    have hf : morseNormalForm hk c y = c - ε := by
      apply le_antisymm
      · change y ∈ sublevel (morseNormalForm hk c) (c - ε)
        exact hyl
      · rw [← hp]
        exact modelHandleMap_f_ge hk c ε r (le_of_lt hε) p
    have hx : ‖(p.1 : EuclideanSpace ℝ (Fin k))‖ = 1 := by
      have hpf := modelHandleMap_f_eq_lower_iff hk c ε r hε p
      exact hpf.1 (by simpa [hp] using hf)
    refine ⟨(⟨(p.1 : EuclideanSpace ℝ (Fin k)), hx⟩, p.2), ?_⟩
    have hpi : (cellBoundaryInclusion k ⟨(p.1 : EuclideanSpace ℝ (Fin k)), hx⟩ : ClosedCell k) = p.1 := by
      apply Subtype.ext
      rfl
    simpa [hpi] using hp
  · intro hy
    rcases hy with ⟨p, hp⟩
    constructor
    · rw [← hp]
      exact modelHandleMap_mem hk ε r (le_of_lt hε) (cellBoundaryInclusion k p.1, p.2)
    · rw [← hp]
      change morseNormalForm hk c (modelHandleMap hk ε r (cellBoundaryInclusion k p.1, p.2)) ≤ c - ε
      rw [modelHandleMap_f_boundary hk c ε r (le_of_lt hε) p.1 p.2]

theorem modelFlow_modelHandle_mem_attachingRegion {n k : ℕ} (hk : k ≤ n) (c ε r : ℝ)
    (hε : 0 < ε) (hr : r ≠ 0) (y : MorseModel n) (hy : y ∈ modelHandle hk ε r)
    (hflow : morseNormalForm hk c y - (c - ε) ≤ ‖posPart hk y‖ ^ 2 / 2) :
    modelFlow hk (morseNormalForm hk c y - (c - ε)) y ∈
      modelHandle hk ε r ∩ sublevel (morseNormalForm hk c) (c - ε) := by
  let t : ℝ := morseNormalForm hk c y - (c - ε)
  have ht0 : 0 ≤ t := by
    dsimp [t]
    rcases (mem_modelHandle hk ε r hε hr y).1 hy with ⟨p, hp⟩
    rw [← hp]
    rw [← sub_nonneg]
    rw [modelHandleMap_f_sub hk c ε r (le_of_lt hε) p]
    have hnonneg : 0 ≤ 2 * ε + r ^ 2 * ‖(p.2 : EuclideanSpace ℝ (Fin (n - k)))‖ ^ 2 := by positivity
    have hle : ‖(p.1 : EuclideanSpace ℝ (Fin k))‖ ^ 2 ≤ 1 := by
      have hneg : -1 ≤ ‖(p.1 : EuclideanSpace ℝ (Fin k))‖ := by
        linarith [norm_nonneg (p.1 : EuclideanSpace ℝ (Fin k))]
      exact (sq_le_sq' hneg p.1.2).trans_eq (by norm_num : (1 : ℝ) ^ 2 = 1)
    nlinarith only [hnonneg, hle]
  have hf : morseNormalForm hk c (modelFlow hk t y) = c - ε := by
    rw [modelFlow_f_sub hk c t y ht0 hflow]
    dsimp [t]
    ring
  constructor
  · rcases hy with ⟨hb, ha⟩
    dsimp [modelHandle]
    rw [modelFlow_negPart]
    have hpos := modelFlow_posPart_norm_sq hk t y ht0 hflow
    rw [hpos]
    constructor
    · nlinarith only [hb, ht0]
    · have hmain : ‖negPart hk y‖ ^ 2 = ‖posPart hk y‖ ^ 2 - 2 * t + 2 * ε := by
        dsimp [t]
        have hsplit := morseNormalForm_split hk c y
        rw [hsplit]
        ring
      rw [hmain]
  · change morseNormalForm hk c (modelFlow hk t y) ≤ c - ε
    rw [hf]

theorem modelHandleMap_mem_upper {n k : ℕ} (hk : k ≤ n) (c ε r : ℝ) (hε : 0 ≤ ε)
    (p : StandardHandle k (n - k)) :
    modelHandleMap hk ε r p ∈ sublevel (morseNormalForm hk c) (c + r ^ 2 / 2) := by
  change morseNormalForm hk c (modelHandleMap hk ε r p) ≤ c + r ^ 2 / 2
  exact modelHandleMap_f_le hk c ε r hε p

theorem modelHandleMap_mem_lower_iff {n k : ℕ} (hk : k ≤ n) (c ε r : ℝ) (hε : 0 < ε)
    (p : StandardHandle k (n - k)) :
    modelHandleMap hk ε r p ∈ sublevel (morseNormalForm hk c) (c - ε) ↔
      ‖(p.1 : EuclideanSpace ℝ (Fin k))‖ = 1 := by
  change morseNormalForm hk c (modelHandleMap hk ε r p) ≤ c - ε ↔
    ‖(p.1 : EuclideanSpace ℝ (Fin k))‖ = 1
  constructor
  · intro hle
    have heq : morseNormalForm hk c (modelHandleMap hk ε r p) = c - ε :=
      le_antisymm hle (modelHandleMap_f_ge hk c ε r (le_of_lt hε) p)
    exact (modelHandleMap_f_eq_lower_iff hk c ε r hε p).1 heq
  · intro hx
    have heq : morseNormalForm hk c (modelHandleMap hk ε r p) = c - ε :=
      (modelHandleMap_f_eq_lower_iff hk c ε r hε p).2 hx
    exact le_of_eq heq

theorem morseNormalForm_split_ge {n k : ℕ} (hk : k ≤ n) (c ε : ℝ) (y : MorseModel n) :
    c - ε ≤ morseNormalForm hk c y ↔
      ‖negPart hk y‖ ^ 2 ≤ ‖posPart hk y‖ ^ 2 + 2 * ε := by
  rw [morseNormalForm_split]
  constructor <;> intro h <;> nlinarith

theorem modelHandle_eq_inter {n k : ℕ} (hk : k ≤ n) (c ε r : ℝ) (hr : 0 ≤ r) :
    modelHandle hk ε r =
      {y : MorseModel n | ‖posPart hk y‖ ≤ r} ∩
        {y : MorseModel n | c - ε ≤ morseNormalForm hk c y} := by
  ext y
  constructor
  · intro hy
    constructor
    · have hy1 := hy.1
      have hsq := (sq_le_sq).1 hy1
      simpa [abs_of_nonneg (norm_nonneg (posPart hk y)), abs_of_nonneg hr] using hsq
    · change c - ε ≤ morseNormalForm hk c y
      rw [morseNormalForm_split_ge]
      exact hy.2
  · intro hy
    constructor
    · exact (sq_le_sq).2 (by
        simpa [abs_of_nonneg (norm_nonneg (posPart hk y)), abs_of_nonneg hr] using hy.1)
    · have hy2 : c - ε ≤ morseNormalForm hk c y := by
        exact hy.2
      rw [morseNormalForm_split_ge] at hy2
      exact hy2

theorem modelHandleMap_range {n k : ℕ} (hk : k ≤ n) (ε r : ℝ) (hε : 0 < ε) (hr : 0 < r) :
    Set.range (modelHandleMap hk ε r) = modelHandle hk ε r := by
  ext y
  constructor
  · intro hy
    rcases hy with ⟨p, hp⟩
    rw [← hp]
    exact modelHandleMap_mem hk ε r (le_of_lt hε) p
  · intro hy
    let w : EuclideanSpace ℝ (Fin (n - k)) := (r⁻¹) • (posPart hk y)
    let s : ℝ := Real.sqrt (2 * ε + r ^ 2 * ‖w‖ ^ 2)
    let u : EuclideanSpace ℝ (Fin k) := s⁻¹ • (negPart hk y)
    have hwle : ‖w‖ ≤ 1 := by
      dsimp [w]
      rw [norm_smul, Real.norm_eq_abs]
      have hpos : 0 ≤ r⁻¹ := inv_nonneg.mpr (le_of_lt hr)
      rw [abs_of_nonneg hpos]
      have hle : ‖posPart hk y‖ ≤ r := by
        have hsq := (sq_le_sq).1 hy.1
        have hnr : 0 ≤ r := le_of_lt hr
        simpa [abs_of_nonneg (norm_nonneg (posPart hk y)), abs_of_nonneg hnr] using hsq
      have hmul : r⁻¹ * ‖posPart hk y‖ ≤ r⁻¹ * r :=
        mul_le_mul_of_nonneg_left hle hpos
      have hc : r⁻¹ * r = 1 := by
        exact inv_mul_cancel₀ (ne_of_gt hr)
      nlinarith
    have hule : ‖u‖ ≤ 1 := by
      dsimp [u, s]
      have hs0 : 0 < Real.sqrt (2 * ε + r ^ 2 * ‖w‖ ^ 2) := by
        positivity
      rw [norm_smul, Real.norm_eq_abs]
      have hpos : 0 ≤ (Real.sqrt (2 * ε + r ^ 2 * ‖w‖ ^ 2))⁻¹ :=
        inv_nonneg.mpr (le_of_lt hs0)
      rw [abs_of_nonneg hpos]
      have hw2 : r ^ 2 * ‖w‖ ^ 2 = ‖posPart hk y‖ ^ 2 := by
        have hrw : r • w = posPart hk y := by
          dsimp [w]
          rw [smul_smul]
          have hrr : r * r⁻¹ = 1 := mul_inv_cancel₀ (ne_of_gt hr)
          rw [hrr]
          simp
        have hnorm : ‖r • w‖ ^ 2 = ‖posPart hk y‖ ^ 2 := by rw [hrw]
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (le_of_lt hr)] at hnorm
        simpa [mul_pow] using hnorm
      have hneg2 : ‖negPart hk y‖ ^ 2 ≤ 2 * ε + ‖posPart hk y‖ ^ 2 := by
        nlinarith only [hy.2]
      have hsq2 : ‖negPart hk y‖ ^ 2 ≤ (Real.sqrt (2 * ε + r ^ 2 * ‖w‖ ^ 2)) ^ 2 := by
        rw [Real.sq_sqrt (by positivity : 0 ≤ 2 * ε + r ^ 2 * ‖w‖ ^ 2)]
        nlinarith only [hw2, hneg2]
      have hsq3 : ‖negPart hk y‖ ≤ Real.sqrt (2 * ε + r ^ 2 * ‖w‖ ^ 2) := by
        simpa [abs_of_nonneg (norm_nonneg (negPart hk y)),
          abs_of_nonneg (Real.sqrt_nonneg (2 * ε + r ^ 2 * ‖w‖ ^ 2))] using (sq_le_sq).1 hsq2
      have hs : (Real.sqrt (2 * ε + r ^ 2 * ‖w‖ ^ 2))⁻¹ * ‖negPart hk y‖ ≤ 1 := by
        rw [mul_comm]
        rw [← div_eq_mul_inv]
        exact (div_le_one hs0).2 (by simpa using hsq3)
      exact hs
    refine ⟨((⟨u, hule⟩ : ClosedCell k), (⟨w, hwle⟩ : ClosedCell (n - k))), ?_⟩
    dsimp [modelHandleMap]
    rw [← recombine_decompose hk y]
    congr 1
    · dsimp [u, s]
      rw [smul_smul]
      have hsc : Real.sqrt (2 * ε + r ^ 2 * ‖w‖ ^ 2) ≠ 0 := by
        positivity
      field_simp [hsc]
      simp
    · dsimp [w]
      rw [smul_smul]
      have hrr : r * r⁻¹ = 1 := mul_inv_cancel₀ (ne_of_gt hr)
      rw [hrr]
      simp

theorem lowerUnion_modelHandle {m k : ℕ} (hk : k ≤ m + 1) (c ε r : ℝ) (hr : 0 ≤ r) :
    (sublevel (morseNormalForm hk c) (c - ε) : Set (MorseModel (m + 1))) ∪ modelHandle hk ε r =
      (sublevel (morseNormalForm hk c) (c - ε) : Set (MorseModel (m + 1))) ∪
        {y : MorseModel (m + 1) | ‖posPart hk y‖ ≤ r} := by
  rw [modelHandle_eq_inter hk c ε r hr]
  ext y
  constructor <;> intro hy
  · rcases hy with hy | hy
    · exact Or.inl hy
    · exact Or.inr hy.1
  · rcases hy with hy | hy
    · exact Or.inl hy
    · by_cases hl : y ∈ sublevel (morseNormalForm hk c) (c - ε)
      · exact Or.inl hl
      · right
        constructor
        · exact hy
        · change c - ε ≤ morseNormalForm hk c y
          rw [morseNormalForm_split_ge]
          have hnot : c - ε < morseNormalForm hk c y := lt_of_not_ge hl
          have hineq : ‖negPart hk y‖ ^ 2 < ‖posPart hk y‖ ^ 2 + 2 * ε := by
            rw [morseNormalForm_split] at hnot
            nlinarith
          exact le_of_lt hineq

noncomputable def coordClm {n : ℕ} (i : Fin n) : MorseModel n →L[ℝ] ℝ :=
  { toFun := fun y => y i
    map_add' := by intro x y; rfl
    map_smul' := by intro a x; rfl
    cont := continuous_apply i }

theorem coordClm_apply {n : ℕ} (i : Fin n) (y : MorseModel n) :
    coordClm i y = y i := rfl

theorem fderiv_coord_sq {n : ℕ} (i : Fin n) (y w : MorseModel n) :
    fderiv ℝ (fun y : MorseModel n => (y i) ^ 2) y w =
      2 * (y i) * (w i) := by
  let L : MorseModel n →L[ℝ] ℝ := coordClm i
  have hL : fderiv ℝ (fun y : MorseModel n => L y) y = L := L.fderiv
  have hproj : fderiv ℝ (fun y : MorseModel n => y i) y = L := by
    change fderiv ℝ (fun y : MorseModel n => L y) y = L
    exact hL
  have hpow : fderiv ℝ (fun z : ℝ => z ^ 2) (y i) =
      (2 * y i) • (1 : ℝ →L[ℝ] ℝ) := by
    rw [show (fun z : ℝ => z ^ 2) = (fun z : ℝ => z) ^ 2 by rfl]
    rw [fderiv_pow (𝕜 := ℝ) (f := fun z : ℝ => z) (n := 2) (x := y i)
      differentiableAt_id]
    apply ContinuousLinearMap.ext
    intro z
    simp
  have hfun : (fun y : MorseModel n => (y i) ^ 2) =
      (fun z : ℝ => z ^ 2) ∘ (fun y : MorseModel n => L y) := by
    funext y
    change (y i) ^ 2 = (fun z : ℝ => z ^ 2) (L y)
    rfl
  calc
    fderiv ℝ (fun y : MorseModel n => (y i) ^ 2) y w
        = fderiv ℝ ((fun z : ℝ => z ^ 2) ∘ (fun y : MorseModel n => L y)) y w := by
          rw [hfun]
    _ = (fderiv ℝ (fun z : ℝ => z ^ 2) (L y) ∘ₗ fderiv ℝ (fun y : MorseModel n => L y) y) w := by
          exact congrArg (fun φ : MorseModel n →L[ℝ] ℝ => φ w)
            (fderiv_comp (x := y) (hg := (differentiableAt_id (x := L y)).pow 2)
              (hf := L.differentiableAt))
    _ = 2 * (y i) * (w i) := by
          simp [coordClm, L, hproj]
          ring

theorem fderiv_posPart_normSq {n k : ℕ} (hk : k ≤ n) (y w : MorseModel n) :
    fderiv ℝ (fun y : MorseModel n => ‖posPart hk y‖ ^ 2) y w =
      2 * ∑ j : Fin (n - k), (posPart hk y j) * (posPart hk w j) := by
  have hfun : (fun y : MorseModel n => ‖posPart hk y‖ ^ 2) =
      ∑ j ∈ (Finset.univ : Finset (Fin (n - k))),
        (fun y : MorseModel n => (posPart hk y j) ^ 2) := by
    funext y
    rw [EuclideanSpace.real_norm_sq_eq (posPart hk y)]
    rw [Finset.sum_apply]
  rw [hfun]
  rw [fderiv_sum]
  · rw [FunLike.coe_sum]
    rw [Finset.sum_apply]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (by
      intro j hj
      have hcoord := fderiv_coord_sq (posIdx hk j) y w
      simpa [posPart, mul_assoc] using hcoord)
  · intro j hj
    exact ((coordClm (posIdx hk j)).differentiableAt.pow 2)

theorem fderiv_negPart_normSq {n k : ℕ} (hk : k ≤ n) (y w : MorseModel n) :
    fderiv ℝ (fun y : MorseModel n => ‖negPart hk y‖ ^ 2) y w =
      2 * ∑ i : Fin k, (negPart hk y i) * (negPart hk w i) := by
  have hfun : (fun y : MorseModel n => ‖negPart hk y‖ ^ 2) =
      ∑ i ∈ (Finset.univ : Finset (Fin k)),
        (fun y : MorseModel n => (negPart hk y i) ^ 2) := by
    funext y
    rw [EuclideanSpace.real_norm_sq_eq (negPart hk y)]
    rw [Finset.sum_apply]
  rw [hfun]
  rw [fderiv_sum]
  · rw [FunLike.coe_sum]
    rw [Finset.sum_apply]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (by
      intro i hi
      have hcoord : fderiv ℝ (fun y : MorseModel n => (y (negIdx hk i)) ^ 2) y w =
          2 * (y (negIdx hk i)) * (w (negIdx hk i)) := fderiv_coord_sq (negIdx hk i) y w
      simpa [negPart, mul_assoc] using hcoord)
  · intro i hi
    exact ((coordClm (negIdx hk i)).differentiableAt.pow 2)

theorem fderiv_posPart_normSq_self {n k : ℕ} (hk : k ≤ n) (y : MorseModel n) :
    fderiv ℝ (fun y : MorseModel n => ‖posPart hk y‖ ^ 2) y
      (recombine hk (0 : EuclideanSpace ℝ (Fin k)) (posPart hk y)) = 2 * ‖posPart hk y‖ ^ 2 := by
  rw [fderiv_posPart_normSq]
  have hw : posPart hk (recombine hk (0 : EuclideanSpace ℝ (Fin k)) (posPart hk y)) =
      posPart hk y :=
    posPart_recombine hk (0 : EuclideanSpace ℝ (Fin k)) (posPart hk y)
  rw [hw]
  have hsum : ∑ j : Fin (n - k), (posPart hk y j) * (posPart hk y j) =
      ‖posPart hk y‖ ^ 2 := by
    have hn := EuclideanSpace.real_norm_sq_eq (posPart hk y)
    rw [hn]
    apply Finset.sum_congr rfl
    intro j hj
    ring
  rw [hsum]

theorem fderiv_negPart_normSq_zero_direction {n k : ℕ} (hk : k ≤ n) (y : MorseModel n) :
    fderiv ℝ (fun y : MorseModel n => ‖negPart hk y‖ ^ 2) y
      (recombine hk (0 : EuclideanSpace ℝ (Fin k)) (posPart hk y)) = 0 := by
  rw [fderiv_negPart_normSq]
  have hw : negPart hk (recombine hk (0 : EuclideanSpace ℝ (Fin k)) (posPart hk y)) =
      (0 : EuclideanSpace ℝ (Fin k)) :=
    negPart_recombine hk (0 : EuclideanSpace ℝ (Fin k)) (posPart hk y)
  rw [hw]
  simp

theorem contDiff_negPart_normSq {n k : ℕ} (hk : k ≤ n) :
    ContDiff ℝ (⊤ : ℕ∞) (fun y : MorseModel n => ‖negPart hk y‖ ^ 2) := by
  rw [show (fun y : MorseModel n => ‖negPart hk y‖ ^ 2) =
      fun y : MorseModel n => ∑ i : Fin k, (negPart hk y i) ^ 2 by
    funext y
    exact EuclideanSpace.real_norm_sq_eq (negPart hk y)]
  fun_prop

theorem contDiff_posPart_normSq {n k : ℕ} (hk : k ≤ n) :
    ContDiff ℝ (⊤ : ℕ∞) (fun y : MorseModel n => ‖posPart hk y‖ ^ 2) := by
  rw [show (fun y : MorseModel n => ‖posPart hk y‖ ^ 2) =
      fun y : MorseModel n => ∑ j : Fin (n - k), (posPart hk y j) ^ 2 by
    funext y
    exact EuclideanSpace.real_norm_sq_eq (posPart hk y)]
  fun_prop

theorem fderiv_negPart_normSq_self {n k : ℕ} (hk : k ≤ n) (y : MorseModel n) :
    fderiv ℝ (fun y : MorseModel n => ‖negPart hk y‖ ^ 2) y
      (recombine hk (negPart hk y) (0 : EuclideanSpace ℝ (Fin (n - k)))) =
      2 * ‖negPart hk y‖ ^ 2 := by
  rw [fderiv_negPart_normSq]
  have hw : negPart hk (recombine hk (negPart hk y) (0 : EuclideanSpace ℝ (Fin (n - k)))) =
      negPart hk y :=
    negPart_recombine hk (negPart hk y) (0 : EuclideanSpace ℝ (Fin (n - k)))
  rw [hw]
  have hsum : ∑ i : Fin k, (negPart hk y i) * (negPart hk y i) =
      ‖negPart hk y‖ ^ 2 := by
    have hn := EuclideanSpace.real_norm_sq_eq (negPart hk y)
    rw [hn]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  rw [hsum]

theorem fderiv_posPart_normSq_zero_direction {n k : ℕ} (hk : k ≤ n) (y : MorseModel n) :
    fderiv ℝ (fun y : MorseModel n => ‖posPart hk y‖ ^ 2) y
      (recombine hk (negPart hk y) (0 : EuclideanSpace ℝ (Fin (n - k)))) = 0 := by
  rw [fderiv_posPart_normSq]
  have hw : posPart hk (recombine hk (negPart hk y) (0 : EuclideanSpace ℝ (Fin (n - k)))) =
      (0 : EuclideanSpace ℝ (Fin (n - k))) :=
    posPart_recombine hk (negPart hk y) (0 : EuclideanSpace ℝ (Fin (n - k)))
  rw [hw]
  simp

theorem fderiv_morseNormalForm_ne_zero_lower {n k : ℕ} (hk : k ≤ n) (c a : ℝ) (ha : 0 < a)
    (y : MorseModel n) (hy : morseNormalForm hk c y = c - a) :
    fderiv ℝ (morseNormalForm hk c) y ≠ 0 := by
  have hsplit : morseNormalForm hk c y = c + (1 / 2) * (‖posPart hk y‖ ^ 2 - ‖negPart hk y‖ ^ 2) :=
    morseNormalForm_split hk c y
  have hneg : 0 < ‖negPart hk y‖ ^ 2 := by
    have hmain : ‖negPart hk y‖ ^ 2 = ‖posPart hk y‖ ^ 2 + 2 * a := by
      nlinarith only [hy, hsplit, ha]
    nlinarith only [hmain, ha, sq_nonneg (‖posPart hk y‖ : ℝ)]
  have hdiff : DifferentiableAt ℝ (fun z : MorseModel n => ‖posPart hk z‖ ^ 2) y := by
    exact (contDiff_posPart_normSq hk).differentiable (by
      exact_mod_cast (ne_top_of_lt zero_lt_one).symm) |>.differentiableAt
  have hdiffNeg : DifferentiableAt ℝ (fun z : MorseModel n => ‖negPart hk z‖ ^ 2) y := by
    exact (contDiff_negPart_normSq hk).differentiable (by
      exact_mod_cast (ne_top_of_lt zero_lt_one).symm) |>.differentiableAt
  have hfderiv : fderiv ℝ (morseNormalForm hk c) y =
      (1 / 2 : ℝ) • (fderiv ℝ (fun z : MorseModel n => ‖posPart hk z‖ ^ 2) y -
        fderiv ℝ (fun z : MorseModel n => ‖negPart hk z‖ ^ 2) y) := by
    have hmain : (fun z : MorseModel n =>
        c + (1 / 2) * (‖posPart hk z‖ ^ 2 - ‖negPart hk z‖ ^ 2)) =
        morseNormalForm hk c := by
      funext z
      exact (morseNormalForm_split hk c z).symm
    rw [← hmain]
    rw [fderiv_const_add]
    have hsub : DifferentiableAt ℝ (fun z : MorseModel n =>
        ‖posPart hk z‖ ^ 2 - ‖negPart hk z‖ ^ 2) y := hdiff.sub hdiffNeg
    have hmul : fderiv ℝ (fun z : MorseModel n =>
        (1 / 2 : ℝ) * (‖posPart hk z‖ ^ 2 - ‖negPart hk z‖ ^ 2)) y =
        (1 / 2 : ℝ) • fderiv ℝ (fun z : MorseModel n =>
          ‖posPart hk z‖ ^ 2 - ‖negPart hk z‖ ^ 2) y :=
      fderiv_const_mul hsub (1 / 2 : ℝ)
    rw [hmul]
    congr 1
    exact fderiv_sub (f := fun z : MorseModel n => ‖posPart hk z‖ ^ 2)
      (g := fun z : MorseModel n => ‖negPart hk z‖ ^ 2)
      (hf := hdiff) (hg := hdiffNeg)
  intro hzero
  have hw : fderiv ℝ (morseNormalForm hk c) y
      (recombine hk (negPart hk y) (0 : EuclideanSpace ℝ (Fin (n - k)))) = 0 := by
    exact congrArg (fun L : MorseModel n →L[ℝ] ℝ =>
      L (recombine hk (negPart hk y) (0 : EuclideanSpace ℝ (Fin (n - k))))) hzero
  rw [hfderiv] at hw
  have hd : (fderiv ℝ (fun z : MorseModel n => ‖posPart hk z‖ ^ 2) y)
      (recombine hk (negPart hk y) (0 : EuclideanSpace ℝ (Fin (n - k)))) = 0 :=
    fderiv_posPart_normSq_zero_direction hk y
  have hdNeg : (fderiv ℝ (fun z : MorseModel n => ‖negPart hk z‖ ^ 2) y)
      (recombine hk (negPart hk y) (0 : EuclideanSpace ℝ (Fin (n - k)))) =
      2 * ‖negPart hk y‖ ^ 2 :=
    fderiv_negPart_normSq_self hk y
  rw [smul_apply] at hw
  rw [sub_apply] at hw
  rw [hd, hdNeg] at hw
  have hw' : (1 / 2 : ℝ) * (0 - 2 * ‖negPart hk y‖ ^ 2) = 0 := by
    simpa using hw
  nlinarith only [hneg, hw']

theorem fderiv_morseNormalForm_ne_zero {n k : ℕ} (hk : k ≤ n) (c a : ℝ) (ha : 0 < a)
    (y : MorseModel n) (hy : morseNormalForm hk c y = c + a) :
    fderiv ℝ (morseNormalForm hk c) y ≠ 0 := by
  have hsplit : morseNormalForm hk c y = c + (1 / 2) * (‖posPart hk y‖ ^ 2 - ‖negPart hk y‖ ^ 2) :=
    morseNormalForm_split hk c y
  have hpos : 0 < ‖posPart hk y‖ ^ 2 := by
    have hmain : ‖posPart hk y‖ ^ 2 = ‖negPart hk y‖ ^ 2 + 2 * a := by
      nlinarith only [hy, hsplit, ha]
    nlinarith only [hmain, ha, sq_nonneg (‖negPart hk y‖ : ℝ)]
  have hdiff : DifferentiableAt ℝ (fun z : MorseModel n => ‖posPart hk z‖ ^ 2) y := by
    exact (contDiff_posPart_normSq hk).differentiable (by
      exact_mod_cast (ne_top_of_lt zero_lt_one).symm) |>.differentiableAt
  have hdiffNeg : DifferentiableAt ℝ (fun z : MorseModel n => ‖negPart hk z‖ ^ 2) y := by
    exact (contDiff_negPart_normSq hk).differentiable (by
      exact_mod_cast (ne_top_of_lt zero_lt_one).symm) |>.differentiableAt
  have hfderiv : fderiv ℝ (morseNormalForm hk c) y =
      (1 / 2 : ℝ) • (fderiv ℝ (fun z : MorseModel n => ‖posPart hk z‖ ^ 2) y -
        fderiv ℝ (fun z : MorseModel n => ‖negPart hk z‖ ^ 2) y) := by
    have hmain : (fun z : MorseModel n =>
        c + (1 / 2) * (‖posPart hk z‖ ^ 2 - ‖negPart hk z‖ ^ 2)) =
        morseNormalForm hk c := by
      funext z
      exact (morseNormalForm_split hk c z).symm
    rw [← hmain]
    rw [fderiv_const_add]
    have hsub : DifferentiableAt ℝ (fun z : MorseModel n =>
        ‖posPart hk z‖ ^ 2 - ‖negPart hk z‖ ^ 2) y := hdiff.sub hdiffNeg
    have hmul : fderiv ℝ (fun z : MorseModel n =>
        (1 / 2 : ℝ) * (‖posPart hk z‖ ^ 2 - ‖negPart hk z‖ ^ 2)) y =
        (1 / 2 : ℝ) • fderiv ℝ (fun z : MorseModel n =>
          ‖posPart hk z‖ ^ 2 - ‖negPart hk z‖ ^ 2) y :=
      fderiv_const_mul hsub (1 / 2 : ℝ)
    rw [hmul]
    congr 1
    exact fderiv_sub (f := fun z : MorseModel n => ‖posPart hk z‖ ^ 2)
      (g := fun z : MorseModel n => ‖negPart hk z‖ ^ 2)
      (hf := hdiff) (hg := hdiffNeg)
  intro hzero
  have hw : fderiv ℝ (morseNormalForm hk c) y
      (recombine hk (0 : EuclideanSpace ℝ (Fin k)) (posPart hk y)) = 0 := by
    exact congrArg (fun L : MorseModel n →L[ℝ] ℝ =>
      L (recombine hk (0 : EuclideanSpace ℝ (Fin k)) (posPart hk y))) hzero
  rw [hfderiv] at hw
  have hd : (fderiv ℝ (fun z : MorseModel n => ‖posPart hk z‖ ^ 2) y)
      (recombine hk (0 : EuclideanSpace ℝ (Fin k)) (posPart hk y)) = 2 * ‖posPart hk y‖ ^ 2 :=
    fderiv_posPart_normSq_self hk y
  have hdNeg : (fderiv ℝ (fun z : MorseModel n => ‖negPart hk z‖ ^ 2) y)
      (recombine hk (0 : EuclideanSpace ℝ (Fin k)) (posPart hk y)) = 0 :=
    fderiv_negPart_normSq_zero_direction hk y
  rw [smul_apply] at hw
  rw [sub_apply] at hw
  rw [hd, hdNeg] at hw
  have hw' : (1 / 2 : ℝ) * (2 * ‖posPart hk y‖ ^ 2) = 0 := by
    simpa using hw
  nlinarith only [hpos, hw']

theorem exists_reindexEquiv {n k : ℕ} (hk : k ≤ n) (w : Fin n → ℝ)
    (hw : ∀ i, w i = -1 ∨ w i = 1) (hcard : {i : Fin n | w i < 0}.ncard = k) :
    ∃ σe : Fin n ≃ Fin n,
      (∀ i : Fin k, w (σe (negIdx hk i)) = -1) ∧
      (∀ j : Fin (n - k), w (σe (posIdx hk j)) = 1) := by
  let negs : Finset (Fin n) := Finset.univ.filter (fun i => w i = -1)
  let poss : Finset (Fin n) := Finset.univ.filter (fun i => w i = 1)
  have hneg_card : negs.card = k := by
    have hset : {i : Fin n | w i < 0} = {i : Fin n | w i = -1} := by
      ext i
      constructor
      · intro hi
        rcases hw i with h | h
        · exact h
        · exfalso
          norm_num [h] at hi
      · intro hi
        change w i < 0
        rw [hi]
        norm_num
    have hcard' : ({i : Fin n | w i = -1} : Set (Fin n)).ncard = k := by
      simpa [hset] using hcard
    have hto : ({i : Fin n | w i = -1} : Set (Fin n)).toFinset = negs := by
      ext i
      simp [negs]
    have hncard := Set.ncard_eq_toFinset_card ({i : Fin n | w i = -1} : Set (Fin n)) (Set.toFinite _)
    have hto' : (Set.toFinite ({i : Fin n | w i = -1} : Set (Fin n))).toFinset = negs := by
      ext i
      simp [negs]
    rw [← hto']
    exact hncard.symm.trans hcard'
  have hdisj : Disjoint negs poss := by
    rw [Finset.disjoint_left]
    intro i hi hp
    have h1 : w i = -1 := (Finset.mem_filter.mp hi).2
    have h2 : w i = 1 := (Finset.mem_filter.mp hp).2
    linarith
  have hpos_card : poss.card = n - k := by
    have hunion : negs ∪ poss = Finset.univ := by
      ext i
      rcases hw i with h | h
      · simp [negs, poss, h]
      · simp [negs, poss, h]
    have hcard' : negs.card + poss.card = n := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
    omega
  let e0 : Sum (Fin k) (Fin (n - k)) ≃ Fin n :=
    { toFun := Sum.elim (negIdx hk) (posIdx hk)
      invFun := fun z => if h : z.val < k then Sum.inl ⟨z.val, h⟩ else Sum.inr ⟨z.val - k, by
        have hkle : k ≤ z.val := le_of_not_gt h
        have hz : z.val < n := z.isLt
        omega⟩
      left_inv := by
        intro s
        cases s with
        | inl i => simp [negIdx]
        | inr j => simp [posIdx]
      right_inv := by
        intro z
        by_cases h : z.val < k
        · simp [h, negIdx]
        · apply Fin.ext
          simp [h, posIdx]
          omega }
  let e1 : Sum (Fin k) (Fin (n - k)) ≃ Fin n :=
    { toFun := Sum.elim (fun i : Fin k => ((negs.orderIsoOfFin hneg_card) i : Fin n))
        (fun j : Fin (n - k) => ((poss.orderIsoOfFin hpos_card) j : Fin n))
      invFun := fun z => if h : z ∈ negs then
          Sum.inl ((negs.orderIsoOfFin hneg_card).symm ⟨z, h⟩)
        else
          Sum.inr ((poss.orderIsoOfFin hpos_card).symm ⟨z, by
            have hne : w z ≠ -1 := by
              intro hz
              exact h (by simp [negs, hz])
            rcases hw z with hwz | hwz
            · exact (hne hwz).elim
            · simp [poss, hwz]⟩)
      left_inv := by
        intro s
        cases s with
        | inl i =>
            have hmem : ((negs.orderIsoOfFin hneg_card) i : Fin n) ∈ negs :=
              ((negs.orderIsoOfFin hneg_card) i).2
            have hmem' : negs.orderEmbOfFin hneg_card i ∈ negs := by
              rw [← Finset.coe_orderIsoOfFin_apply]
              exact hmem
            dsimp
            rw [dite_eq_left hmem']
            apply congrArg Sum.inl
            exact (negs.orderIsoOfFin hneg_card).symm_apply_apply i
        | inr j =>
            have hmem : ((poss.orderIsoOfFin hpos_card) j : Fin n) ∈ poss :=
              ((poss.orderIsoOfFin hpos_card) j).2
            have hnot : ((poss.orderIsoOfFin hpos_card) j : Fin n) ∉ negs := by
              exact (Finset.disjoint_left.mp (Disjoint.symm hdisj)) hmem
            have hnot' : poss.orderEmbOfFin hpos_card j ∉ negs := by
              rw [← Finset.coe_orderIsoOfFin_apply]
              exact hnot
            dsimp
            rw [dite_eq_right hnot']
            apply congrArg Sum.inr
            calc
              (poss.orderIsoOfFin hpos_card).symm ⟨poss.orderEmbOfFin hpos_card j, _⟩ =
                  (poss.orderIsoOfFin hpos_card).symm ((poss.orderIsoOfFin hpos_card) j) := by
                    apply congrArg (poss.orderIsoOfFin hpos_card).symm
                    apply Subtype.ext
                    rfl
              _ = j := (poss.orderIsoOfFin hpos_card).symm_apply_apply j
      right_inv := by
        intro z
        by_cases h : z ∈ negs
        · dsimp
          rw [dite_eq_left h]
          exact congrArg (fun w : negs => (w : Fin n))
            ((negs.orderIsoOfFin hneg_card).apply_symm_apply ⟨z, h⟩)
        · have hposs' : z ∈ poss := by
            have hne : w z ≠ -1 := by
              intro hz
              exact h (by simp [negs, hz])
            rcases hw z with hwz | hwz
            · exact (hne hwz).elim
            · simp [poss, hwz]
          dsimp
          rw [dite_eq_right h]
          exact congrArg (fun w : poss => (w : Fin n))
            ((poss.orderIsoOfFin hpos_card).apply_symm_apply ⟨z, hposs'⟩) }
  refine ⟨e0.symm.trans e1, ?_, ?_⟩
  · intro i
    have hz : e0.symm (negIdx hk i) = Sum.inl i := by
      dsimp [e0]
      simp [negIdx]
    change w (e1 (e0.symm (negIdx hk i))) = -1
    rw [hz]
    change w ((negs.orderIsoOfFin hneg_card) i : Fin n) = -1
    exact (Finset.mem_filter.mp ((negs.orderIsoOfFin hneg_card) i).2).2
  · intro j
    have hz : e0.symm (posIdx hk j) = Sum.inr j := by
      dsimp [e0]
      simp [posIdx]
    change w (e1 (e0.symm (posIdx hk j))) = 1
    rw [hz]
    change w ((poss.orderIsoOfFin hpos_card) j : Fin n) = 1
    exact (Finset.mem_filter.mp ((poss.orderIsoOfFin hpos_card) j).2).2

theorem w_sum_reindexed {n k : ℕ} (hk : k ≤ n) (w : Fin n → ℝ)
    (σe : Fin n ≃ Fin n) (hwneg : ∀ i : Fin k, w (σe (negIdx hk i)) = -1)
    (hwpos : ∀ j : Fin (n - k), w (σe (posIdx hk j)) = 1) (y : MorseModel n) :
    (∑ i : Fin n, w i * (y (σe.symm i)) ^ 2) =
      (∑ i : Fin k, - (y (negIdx hk i)) ^ 2) + (∑ j : Fin (n - k), (y (posIdx hk j)) ^ 2) := by
  calc
    (∑ i : Fin n, w i * (y (σe.symm i)) ^ 2)
        = ∑ j : Fin n, w (σe j) * (y j) ^ 2 := by
          symm
          exact Fintype.sum_equiv σe
            (fun j : Fin n => w (σe j) * (y j) ^ 2)
            (fun i : Fin n => w i * (y (σe.symm i)) ^ 2)
            (by intro j; simp)
    _ = (∑ i : Fin k, - (y (negIdx hk i)) ^ 2) + (∑ j : Fin (n - k), (y (posIdx hk j)) ^ 2) := by
      rw [sum_split_fin hk (fun j : Fin n => w (σe j) * (y j) ^ 2)]
      congr 1
      · apply Finset.sum_congr rfl
        intro i hi
        rw [hwneg i]
        ring
      · apply Finset.sum_congr rfl
        intro j hj
        rw [hwpos j]
        simp

def addHomeo (n : ℕ) (a : MorseModel n) : MorseModel n ≃ₜ MorseModel n where
  toFun := fun z => a + z
  invFun := fun z => z - a
  left_inv := by intro z; simp
  right_inv := by intro z; simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def reindexHomeo {n : ℕ} (σe : Fin n ≃ Fin n) : MorseModel n ≃ₜ MorseModel n where
  toFun := fun y => y ∘ σe.symm
  invFun := fun y => y ∘ σe
  left_inv := by
    intro y
    funext i
    simp
  right_inv := by
    intro y
    funext i
    simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

end CellAttachment

end
end DifferentialGeometry.Topology.Morse
