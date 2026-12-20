/-
Project repository: https://github.com/optpku/ReasLib
-/

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Zichen Wang, Wanli Ma, Qiming Dai, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.MeasureTheory.BoxOuterMeasure
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Basic.ENNReal.Inv
import Mathlib.Data.Nat.Pairing
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Products for box outer measure

Concatenating the endpoints of two open coordinate boxes represents their
Cartesian product and multiplies their volumes. Pairing cover indices
gives corresponding product bounds for cover costs.

The box outer measure of a Cartesian product is at most the product of
the factor outer measures. A factor of zero outer measure makes the
product null, even when the other factor has infinite outer measure.
The bound also covers zero-dimensional factors.
-/

@[expose] public section

open scoped BigOperators

/-- Concatenating two pairs of ordered endpoints preserves the coordinatewise bounds. -/
private lemma OpenBox.prod_lower_le_upper
    {n m : ℕ} (U : OpenBox n) (V : OpenBox m) :
    ∀ i : Fin (n + m), Fin.append U.lower V.lower i ≤ Fin.append U.upper V.upper i := by
  intro i
  refine Fin.addCases ?_ ?_ i
  · intro j
    simpa [Fin.append_left] using U.lower_le_upper j
  · intro j
    simpa [Fin.append_right] using V.lower_le_upper j

/-- The product of two open coordinate boxes concatenates their lower and upper endpoints. -/
def OpenBox.prod
    {n m : ℕ} (U : OpenBox n) (V : OpenBox m) : OpenBox (n + m) :=
  { lower := Fin.append U.lower V.lower
    upper := Fin.append U.upper V.upper
    lower_le_upper := by exact OpenBox.prod_lower_le_upper U V }

/-- The set of a product box is the preimage of the Cartesian product under coordinate splitting. -/
lemma OpenBox.prod_toSet
    {n m : ℕ} (U : OpenBox n) (V : OpenBox m) :
    (OpenBox.prod U V).toSet =
      ((Fin.appendEquiv n m : (Fin n → ℝ) × (Fin m → ℝ) ≃ (Fin (n + m) → ℝ)).symm ⁻¹'
        (U.toSet ×ˢ V.toSet)) := by
  ext x
  constructor
  · intro hx
    change (Fin.appendEquiv n m).symm x ∈ U.toSet ×ˢ V.toSet
    refine ⟨?_, ?_⟩
    · intro i
      simpa [OpenBox.prod, OpenBox.toSet, Fin.append_left] using
        hx (Fin.castAdd m i)
    · intro i
      simpa [OpenBox.prod, OpenBox.toSet, Fin.append_right] using
        hx (Fin.natAdd n i)
  · intro hx
    change (Fin.appendEquiv n m).symm x ∈ U.toSet ×ˢ V.toSet at hx
    rcases hx with ⟨hxU, hxV⟩
    intro i
    refine Fin.addCases ?_ ?_ i
    · intro j
      simpa [OpenBox.prod, OpenBox.toSet, Fin.append_left] using hxU j
    · intro j
      simpa [OpenBox.prod, OpenBox.toSet, Fin.append_right] using hxV j

/-- The extended nonnegative volume of a product box is the product of the two volumes. -/
lemma OpenBox.prod_volume
    {n m : ℕ} (U : OpenBox n) (V : OpenBox m) :
    ENNReal.ofReal ((OpenBox.prod U V).volume) =
      ENNReal.ofReal U.volume * ENNReal.ofReal V.volume := by
  unfold OpenBox.volume OpenBox.prod
  rw [Fin.prod_univ_add]
  rw [ENNReal.ofReal_mul]
  · simp [Fin.append_left, Fin.append_right]
  · exact Finset.prod_nonneg (fun i _ => by
      have hle :
          Fin.append U.lower V.lower (Fin.castAdd m i) ≤
            Fin.append U.upper V.upper (Fin.castAdd m i) := by
        simpa [Fin.append_left] using U.lower_le_upper i
      exact sub_nonneg.mpr hle)

/-- The symmetric endpoints `-(k + 1)` and `k + 1` are ordered for natural `k`. -/
private lemma OpenBox.standard_lower_le_upper
    (k : ℕ) :
    -((k : ℝ) + 1) ≤ (k : ℝ) + 1 := by
  have hk : (0 : ℝ) ≤ (k : ℝ) := by
    exact_mod_cast (Nat.zero_le k)
  linarith

/-- The symmetric open box in dimension `d + 1` with endpoints `-(k + 1)` and `k + 1`
in each coordinate. -/
def OpenBox.standard (d k : ℕ) : OpenBox (d + 1) :=
  { lower := fun _ => -((k : ℝ) + 1)
    upper := fun _ => (k : ℝ) + 1
    lower_le_upper := by
      intro i
      exact OpenBox.standard_lower_le_upper k }

/-- The symmetric boxes of increasing integer radius cover the entire positive-dimensional
coordinate space. -/
lemma OpenBox.iUnion_standard
    (d : ℕ) :
    (Set.univ : Set (Fin (d + 1) → ℝ)) ⊆
      ⋃ k : ℕ, (OpenBox.standard d k).toSet := by
  intro x hx
  let k : ℕ := Nat.ceil (∑ i : Fin (d + 1), |x i|)
  refine Set.mem_iUnion.mpr ?_
  refine ⟨k, ?_⟩
  intro i
  have hAbsLeSum : |x i| ≤ ∑ j : Fin (d + 1), |x j| := by
    have hnonneg : ∀ j ∈ (Finset.univ : Finset (Fin (d + 1))), 0 ≤ |x j| := by
      intro j hj
      exact abs_nonneg (x j)
    have hi : i ∈ (Finset.univ : Finset (Fin (d + 1))) := by
      simp
    simpa using (Finset.single_le_sum hnonneg hi)
  have hSumLeCeil : ∑ j : Fin (d + 1), |x j| ≤ k := by
    exact Nat.le_ceil (∑ j : Fin (d + 1), |x j|)
  have hAbsLeK : |x i| ≤ (k : ℝ) := by
    exact le_trans hAbsLeSum (by exact_mod_cast hSumLeCeil)
  have hKlt : (k : ℝ) < (k : ℝ) + 1 := by
    linarith
  have hAbsLt : |x i| < (k : ℝ) + 1 := by
    exact lt_of_le_of_lt hAbsLeK hKlt
  simpa [OpenBox.standard] using (abs_lt.mp hAbsLt)

/-- Transport membership through a type cast of
`Fin`-indexed sets. -/
private lemma BoxOuterMeasure.mem_cast_set_iff
    {a b : ℕ} (h : a = b) (s : Set (Fin a → ℝ)) (x : Fin b → ℝ) :
    x ∈ cast (congrArg (fun t => Set (Fin t → ℝ)) h) s ↔
      (fun i : Fin a => x (Fin.cast h i)) ∈ s := by
  cases h
  rfl

/-- Transport `boxOuterMeasure` across a type cast
of `Fin`-indexed ambient spaces. -/
private lemma BoxOuterMeasure.cast_eq
    {a b : ℕ} (h : a = b) (s : Set (Fin a → ℝ)) :
    boxOuterMeasure b (cast (congrArg (fun t => Set (Fin t → ℝ)) h) s) =
      boxOuterMeasure a s := by
  cases h
  rfl

/-- In zero left dimension, the preimage of `univ × B` under
`Fin.appendEquiv` has the same outer measure as `B`. -/
private lemma BoxOuterMeasure.zero_left_preimage_univ_prod
    (m : ℕ) (B : Set (Fin m → ℝ)) :
    boxOuterMeasure (0 + m)
      ((Fin.appendEquiv 0 m : (Fin 0 → ℝ) × (Fin m → ℝ) ≃ (Fin (0 + m) → ℝ)).symm ⁻¹'
        ((Set.univ : Set (Fin 0 → ℝ)) ×ˢ B)) =
      boxOuterMeasure m B := by
  let hm : m = 0 + m := (Nat.zero_add m).symm
  have hSet :
      ((Fin.appendEquiv 0 m : (Fin 0 → ℝ) × (Fin m → ℝ) ≃ (Fin (0 + m) → ℝ)).symm ⁻¹'
        ((Set.univ : Set (Fin 0 → ℝ)) ×ˢ B)) =
        cast (congrArg (fun t => Set (Fin t → ℝ)) hm) B := by
    ext x
    constructor
    · intro hx
      rw [BoxOuterMeasure.mem_cast_set_iff (h := hm)]
      simpa [Fin.natAdd_zero] using hx.2
    · intro hx
      rw [BoxOuterMeasure.mem_cast_set_iff (h := hm)] at hx
      have hUniv : ((Fin.appendEquiv 0 m).symm x).1 ∈ (Set.univ : Set (Fin 0 → ℝ)) := by
        simp
      have hMemB : ((Fin.appendEquiv 0 m).symm x).2 ∈ B := by
        simpa [Fin.natAdd_zero] using hx
      exact And.intro hUniv hMemB
  have hCastMeasure :
      boxOuterMeasure (0 + m) (cast (congrArg (fun t => Set (Fin t → ℝ)) hm) B) =
        boxOuterMeasure m B :=
    BoxOuterMeasure.cast_eq (h := hm) (s := B)
  calc
    boxOuterMeasure (0 + m)
        ((Fin.appendEquiv 0 m : (Fin 0 → ℝ) × (Fin m → ℝ) ≃ (Fin (0 + m) → ℝ)).symm ⁻¹'
          ((Set.univ : Set (Fin 0 → ℝ)) ×ˢ B))
      = boxOuterMeasure (0 + m) (cast (congrArg (fun t => Set (Fin t → ℝ)) hm) B) := by
          rw [hSet]
    _ = boxOuterMeasure m B := hCastMeasure

/-- In zero right dimension, the preimage of `A × univ` under
`Fin.appendEquiv` has the same outer measure as `A`. -/
private lemma BoxOuterMeasure.zero_right_preimage_prod_univ
    (n : ℕ) (A : Set (Fin n → ℝ)) :
    boxOuterMeasure (n + 0)
      ((Fin.appendEquiv n 0 : (Fin n → ℝ) × (Fin 0 → ℝ) ≃ (Fin (n + 0) → ℝ)).symm ⁻¹'
        (A ×ˢ (Set.univ : Set (Fin 0 → ℝ)))) =
      boxOuterMeasure n A := by
  let hn : n = n + 0 := (Nat.add_zero n).symm
  have hSet :
      ((Fin.appendEquiv n 0 : (Fin n → ℝ) × (Fin 0 → ℝ) ≃ (Fin (n + 0) → ℝ)).symm ⁻¹'
        (A ×ˢ (Set.univ : Set (Fin 0 → ℝ)))) =
        cast (congrArg (fun t => Set (Fin t → ℝ)) hn) A := by
    ext x
    constructor
    · intro hx
      rw [BoxOuterMeasure.mem_cast_set_iff (h := hn)]
      have hMemA : (fun i => x (Fin.castAdd 0 i)) ∈ A := hx.1
      simpa [Fin.castAdd_zero, hn] using hMemA
    · intro hx
      rw [BoxOuterMeasure.mem_cast_set_iff (h := hn)] at hx
      have hMemA : ((Fin.appendEquiv n 0).symm x).1 ∈ A := by
        change (fun i => x (Fin.castAdd 0 i)) ∈ A
        simpa [Fin.castAdd_zero, hn] using hx
      have hUniv : ((Fin.appendEquiv n 0).symm x).2 ∈ (Set.univ : Set (Fin 0 → ℝ)) := by
        simp
      exact And.intro hMemA hUniv
  have hCastMeasure :
      boxOuterMeasure (n + 0) (cast (congrArg (fun t => Set (Fin t → ℝ)) hn) A) =
        boxOuterMeasure n A :=
    BoxOuterMeasure.cast_eq (h := hn) (s := A)
  calc
    boxOuterMeasure (n + 0)
        ((Fin.appendEquiv n 0 : (Fin n → ℝ) × (Fin 0 → ℝ) ≃ (Fin (n + 0) → ℝ)).symm ⁻¹'
          (A ×ˢ (Set.univ : Set (Fin 0 → ℝ))))
      = boxOuterMeasure (n + 0) (cast (congrArg (fun t => Set (Fin t → ℝ)) hn) A) := by
          rw [hSet]
    _ = boxOuterMeasure n A := hCastMeasure

/-- Zero on each left-slice of a cover implies zero on the full
product set. -/
private lemma BoxOuterMeasure.prod_eq_zero_of_left_cover
    (n m : ℕ) (A : Set (Fin n → ℝ)) (B : Set (Fin m → ℝ))
    (S : ℕ → Set (Fin n → ℝ))
    (hAcover : A ⊆ ⋃ k : ℕ, S k)
    (hSlices : ∀ k : ℕ,
      boxOuterMeasure (n + m)
        ((Fin.appendEquiv n m : (Fin n → ℝ) × (Fin m → ℝ) ≃ (Fin (n + m) → ℝ)).symm ⁻¹'
          (S k ×ˢ B)) = 0) :
    boxOuterMeasure (n + m)
      ((Fin.appendEquiv n m : (Fin n → ℝ) × (Fin m → ℝ) ≃ (Fin (n + m) → ℝ)).symm ⁻¹'
        (A ×ˢ B)) = 0 := by
  let e : (Fin (n + m) → ℝ) ≃ (Fin n → ℝ) × (Fin m → ℝ) :=
    (Fin.appendEquiv n m : (Fin n → ℝ) × (Fin m → ℝ) ≃ (Fin (n + m) → ℝ)).symm
  have hSubset : e ⁻¹' (A ×ˢ B) ⊆ ⋃ k : ℕ, e ⁻¹' (S k ×ˢ B) := by
    intro x hx
    have hxAB : e x ∈ A ×ˢ B := hx
    rcases hxAB with ⟨hxA, hxB⟩
    rcases Set.mem_iUnion.mp (hAcover hxA) with ⟨k, hk⟩
    refine Set.mem_iUnion.mpr ?_
    refine ⟨k, ?_⟩
    exact ⟨hk, hxB⟩
  have hMono :
      boxOuterMeasure (n + m) (e ⁻¹' (A ×ˢ B)) ≤
        boxOuterMeasure (n + m) (⋃ k : ℕ, e ⁻¹' (S k ×ˢ B)) :=
    (boxOuterMeasure (n + m)).mono hSubset
  have hUnion :
      boxOuterMeasure (n + m) (⋃ k : ℕ, e ⁻¹' (S k ×ˢ B)) ≤
        ∑' k : ℕ, boxOuterMeasure (n + m) (e ⁻¹' (S k ×ˢ B)) := by
    simpa using
      (MeasureTheory.measure_iUnion_le
        (μ := boxOuterMeasure (n + m))
        (s := fun k : ℕ => e ⁻¹' (S k ×ˢ B)))
  have hSliceEq : ∀ k : ℕ, boxOuterMeasure (n + m) (e ⁻¹' (S k ×ˢ B)) = 0 := by
    intro k
    simpa [e] using hSlices k
  have hTsumZero : (∑' k : ℕ, boxOuterMeasure (n + m) (e ⁻¹' (S k ×ˢ B))) = 0 := by
    simp [hSliceEq]
  have hLeZero : boxOuterMeasure (n + m) (e ⁻¹' (A ×ˢ B)) ≤ 0 := by
    calc
      boxOuterMeasure (n + m) (e ⁻¹' (A ×ˢ B))
          ≤ boxOuterMeasure (n + m) (⋃ k : ℕ, e ⁻¹' (S k ×ˢ B)) := hMono
      _ ≤ ∑' k : ℕ, boxOuterMeasure (n + m) (e ⁻¹' (S k ×ˢ B)) := hUnion
      _ = 0 := hTsumZero
  have hZeroLe : 0 ≤ boxOuterMeasure (n + m) (e ⁻¹' (A ×ˢ B)) := by
    exact bot_le
  have hEq : boxOuterMeasure (n + m) (e ⁻¹' (A ×ˢ B)) = 0 :=
    le_antisymm hLeZero hZeroLe
  simpa [e] using hEq

/-- Zero on each right-slice of a cover implies zero on the full
product set. -/
private lemma BoxOuterMeasure.prod_eq_zero_of_right_cover
    (n m : ℕ) (A : Set (Fin n → ℝ)) (B : Set (Fin m → ℝ))
    (T : ℕ → Set (Fin m → ℝ))
    (hBcover : B ⊆ ⋃ k : ℕ, T k)
    (hSlices : ∀ k : ℕ,
      boxOuterMeasure (n + m)
        ((Fin.appendEquiv n m : (Fin n → ℝ) × (Fin m → ℝ) ≃ (Fin (n + m) → ℝ)).symm ⁻¹'
          (A ×ˢ T k)) = 0) :
    boxOuterMeasure (n + m)
      ((Fin.appendEquiv n m : (Fin n → ℝ) × (Fin m → ℝ) ≃ (Fin (n + m) → ℝ)).symm ⁻¹'
        (A ×ˢ B)) = 0 := by
  let e : (Fin (n + m) → ℝ) ≃ (Fin n → ℝ) × (Fin m → ℝ) :=
    (Fin.appendEquiv n m : (Fin n → ℝ) × (Fin m → ℝ) ≃ (Fin (n + m) → ℝ)).symm
  have hSubset : e ⁻¹' (A ×ˢ B) ⊆ ⋃ k : ℕ, e ⁻¹' (A ×ˢ T k) := by
    intro x hx
    have hxAB : e x ∈ A ×ˢ B := hx
    rcases hxAB with ⟨hxA, hxB⟩
    rcases Set.mem_iUnion.mp (hBcover hxB) with ⟨k, hk⟩
    refine Set.mem_iUnion.mpr ?_
    refine ⟨k, ?_⟩
    exact ⟨hxA, hk⟩
  have hMono :
      boxOuterMeasure (n + m) (e ⁻¹' (A ×ˢ B)) ≤
        boxOuterMeasure (n + m) (⋃ k : ℕ, e ⁻¹' (A ×ˢ T k)) :=
    (boxOuterMeasure (n + m)).mono hSubset
  have hUnion :
      boxOuterMeasure (n + m) (⋃ k : ℕ, e ⁻¹' (A ×ˢ T k)) ≤
        ∑' k : ℕ, boxOuterMeasure (n + m) (e ⁻¹' (A ×ˢ T k)) := by
    simpa using
      (MeasureTheory.measure_iUnion_le
        (μ := boxOuterMeasure (n + m))
        (s := fun k : ℕ => e ⁻¹' (A ×ˢ T k)))
  have hSliceEq : ∀ k : ℕ, boxOuterMeasure (n + m) (e ⁻¹' (A ×ˢ T k)) = 0 := by
    intro k
    simpa [e] using hSlices k
  have hTsumZero : (∑' k : ℕ, boxOuterMeasure (n + m) (e ⁻¹' (A ×ˢ T k))) = 0 := by
    simp [hSliceEq]
  have hLeZero : boxOuterMeasure (n + m) (e ⁻¹' (A ×ˢ B)) ≤ 0 := by
    calc
      boxOuterMeasure (n + m) (e ⁻¹' (A ×ˢ B))
          ≤ boxOuterMeasure (n + m) (⋃ k : ℕ, e ⁻¹' (A ×ˢ T k)) := hMono
      _ ≤ ∑' k : ℕ, boxOuterMeasure (n + m) (e ⁻¹' (A ×ˢ T k)) := hUnion
      _ = 0 := hTsumZero
  have hZeroLe : 0 ≤ boxOuterMeasure (n + m) (e ⁻¹' (A ×ˢ B)) := by
    exact bot_le
  have hEq : boxOuterMeasure (n + m) (e ⁻¹' (A ×ˢ B)) = 0 :=
    le_antisymm hLeZero hZeroLe
  simpa [e] using hEq

/-- Paired-index covering sums for product boxes factor as a product
of covering sums. -/
private lemma BoxOuterMeasure.tsum_prod_boxes
    {n m : ℕ} (C : ℕ → OpenBox n) (D : ℕ → OpenBox m) :
    (∑' k : ℕ,
      ENNReal.ofReal
        ((OpenBox.prod (C k.unpair.1) (D k.unpair.2)).volume)) =
      (∑' i : ℕ, ENNReal.ofReal ((C i).volume)) *
        (∑' j : ℕ, ENNReal.ofReal ((D j).volume)) := by
  calc
    (∑' k : ℕ,
      ENNReal.ofReal
        ((OpenBox.prod (C k.unpair.1) (D k.unpair.2)).volume))
        = ∑' p : ℕ × ℕ,
            ENNReal.ofReal ((OpenBox.prod (C p.1) (D p.2)).volume) := by
          simpa [Nat.pairEquiv_symm_apply] using
            (Equiv.tsum_eq Nat.pairEquiv.symm
              (fun p : ℕ × ℕ =>
                ENNReal.ofReal ((OpenBox.prod (C p.1) (D p.2)).volume)))
    _ = ∑' i : ℕ, ∑' j : ℕ,
          ENNReal.ofReal ((OpenBox.prod (C i) (D j)).volume) := by
          simpa using
            (ENNReal.tsum_prod (f := fun i j : ℕ =>
              ENNReal.ofReal ((OpenBox.prod (C i) (D j)).volume)))
    _ = ∑' i : ℕ,
          ENNReal.ofReal ((C i).volume) *
            (∑' j : ℕ, ENNReal.ofReal ((D j).volume)) := by
          refine tsum_congr ?_
          intro i
          have hmul :
              (∑' j : ℕ,
                ENNReal.ofReal ((OpenBox.prod (C i) (D j)).volume)) =
                ∑' j : ℕ, ENNReal.ofReal ((C i).volume) * ENNReal.ofReal ((D j).volume) := by
            refine tsum_congr ?_
            intro j
            simpa using OpenBox.prod_volume (U := C i) (V := D j)
          rw [hmul, ENNReal.tsum_mul_left]
    _ = (∑' i : ℕ, ENNReal.ofReal ((C i).volume)) *
          (∑' j : ℕ, ENNReal.ofReal ((D j).volume)) := by
          rw [ENNReal.tsum_mul_right]

/-- Fixed box covers of `A` and `B` induce a product-cover bound for
`A × B` (viewed in `ℝ^(n+m)` via `Fin.appendEquiv`). -/
private lemma BoxOuterMeasure.le_of_box_covers
    {n m : ℕ} (A : Set (Fin n → ℝ)) (B : Set (Fin m → ℝ))
    (C : ℕ → OpenBox n) (D : ℕ → OpenBox m)
    (hA : IsCoveredByBoxes A C) (hB : IsCoveredByBoxes B D) :
    boxOuterMeasure (n + m)
      ((Fin.appendEquiv n m : (Fin n → ℝ) × (Fin m → ℝ) ≃ (Fin (n + m) → ℝ)).symm ⁻¹'
        (A ×ˢ B)) ≤
      (∑' i : ℕ, ENNReal.ofReal ((C i).volume)) *
        (∑' j : ℕ, ENNReal.ofReal ((D j).volume)) := by
  let E : ℕ → OpenBox (n + m) :=
    fun k => OpenBox.prod (C k.unpair.1) (D k.unpair.2)
  have hUnionEq :
      (⋃ k : ℕ, (E k).toSet) =
        ((Fin.appendEquiv n m : (Fin n → ℝ) × (Fin m → ℝ) ≃ (Fin (n + m) → ℝ)).symm ⁻¹'
          ((⋃ i : ℕ, (C i).toSet) ×ˢ (⋃ j : ℕ, (D j).toSet))) := by
    calc
      (⋃ k : ℕ, (E k).toSet)
          = ⋃ k : ℕ,
              ((Fin.appendEquiv n m : (Fin n → ℝ) × (Fin m → ℝ) ≃ (Fin (n + m) → ℝ)).symm ⁻¹'
                (((C k.unpair.1).toSet) ×ˢ ((D k.unpair.2).toSet))) := by
            refine Set.iUnion_congr ?_
            intro k
            simp [E, OpenBox.prod_toSet]
      _ = ((Fin.appendEquiv n m : (Fin n → ℝ) × (Fin m → ℝ) ≃ (Fin (n + m) → ℝ)).symm ⁻¹'
            (⋃ k : ℕ, ((C k.unpair.1).toSet ×ˢ (D k.unpair.2).toSet))) := by
            simp [Set.preimage_iUnion]
      _ = ((Fin.appendEquiv n m : (Fin n → ℝ) × (Fin m → ℝ) ≃ (Fin (n + m) → ℝ)).symm ⁻¹'
            ((⋃ i : ℕ, (C i).toSet) ×ˢ (⋃ j : ℕ, (D j).toSet))) := by
            have hUnpair :
                (⋃ k : ℕ, (C k.unpair.1).toSet ×ˢ (D k.unpair.2).toSet) =
                  (⋃ i : ℕ, (C i).toSet) ×ˢ (⋃ j : ℕ, (D j).toSet) := by
              simpa using
                (Set.iUnion_unpair_prod
                  (s := fun i : ℕ => (C i).toSet)
                  (t := fun j : ℕ => (D j).toSet))
            rw [hUnpair]
  have hcoverE : IsCoveredByBoxes
      ((Fin.appendEquiv n m : (Fin n → ℝ) × (Fin m → ℝ) ≃ (Fin (n + m) → ℝ)).symm ⁻¹'
        (A ×ˢ B)) E := by
    intro x hx
    rw [hUnionEq]
    change (Fin.appendEquiv n m).symm x ∈ (⋃ i : ℕ, (C i).toSet) ×ˢ (⋃ j : ℕ, (D j).toSet)
    refine ⟨?_, ?_⟩
    · exact hA hx.1
    · exact hB hx.2
  have hInfBound :
      boxOuterMeasure (n + m)
        ((Fin.appendEquiv n m : (Fin n → ℝ) × (Fin m → ℝ) ≃ (Fin (n + m) → ℝ)).symm ⁻¹'
          (A ×ˢ B)) ≤
        sInf
          {r : ENNReal |
            ∃ T : ℕ → OpenBox (n + m),
              IsCoveredByBoxes
                ((Fin.appendEquiv n m : (Fin n → ℝ) × (Fin m → ℝ) ≃ (Fin (n + m) → ℝ)).symm ⁻¹'
                  (A ×ˢ B)) T ∧
                r = ∑' j, ENNReal.ofReal ((T j).volume)} :=
    boxOuterMeasure_le_rawInf
      (Ω := ((Fin.appendEquiv n m :
        (Fin n → ℝ) × (Fin m → ℝ) ≃ (Fin (n + m) → ℝ)).symm ⁻¹' (A ×ˢ B)))
  have hSInfLe :
      sInf
          {r : ENNReal |
            ∃ T : ℕ → OpenBox (n + m),
              IsCoveredByBoxes
                ((Fin.appendEquiv n m : (Fin n → ℝ) × (Fin m → ℝ) ≃ (Fin (n + m) → ℝ)).symm ⁻¹'
                  (A ×ˢ B)) T ∧
                r = ∑' j, ENNReal.ofReal ((T j).volume)} ≤
        (∑' i : ℕ, ENNReal.ofReal ((C i).volume)) *
          (∑' j : ℕ, ENNReal.ofReal ((D j).volume)) := by
    refine sInf_le ?_
    refine ⟨E, hcoverE, ?_⟩
    exact (BoxOuterMeasure.tsum_prod_boxes (C := C) (D := D)).symm
  exact le_trans hInfBound hSInfLe

/-- A set of extended nonnegative reals with infimum below infinity contains a finite element. -/
private lemma BoxOuterMeasure.exists_ne_top_of_sInf_ne_top
    (S : Set ENNReal) (hS : sInf S ≠ ⊤) :
    ∃ x ∈ S, x ≠ ⊤ := by
  by_contra hNo
  push Not at hNo
  apply hS
  apply top_unique
  refine le_sInf ?_
  intro x hx
  simp [hNo x hx]

/-- A bound below every pairwise product is below the product of the infima when each set
contains a finite element. -/
private lemma BoxOuterMeasure.le_sInf_mul_sInf
    {a : ENNReal} {SA SB : Set ENNReal}
    (hRect : ∀ r ∈ SA, ∀ s ∈ SB, a ≤ r * s)
    (hAfinite : ∃ r ∈ SA, r ≠ ⊤)
    (hBfinite : ∃ s ∈ SB, s ≠ ⊤) :
    a ≤ sInf SA * sInf SB := by
  rcases hAfinite with ⟨r0, hr0S, hr0Top⟩
  rcases hBfinite with ⟨s0, hs0S, hs0Top⟩
  let f : SA → ENNReal := fun r => (r : ENNReal)
  let g : SB → ENNReal := fun s => (s : ENNReal)
  have hf : ∃ i : SA, f i ≠ ⊤ := by
    exact ⟨⟨r0, hr0S⟩, hr0Top⟩
  have hg : ∃ j : SB, g j ≠ ⊤ := by
    exact ⟨⟨s0, hs0S⟩, hs0Top⟩
  have hfg : ∀ i j, a ≤ f i * g j := by
    intro i j
    exact hRect i i.2 j j.2
  have hMain : a ≤ (⨅ i, f i) * ⨅ j, g j :=
    ENNReal.le_iInf_mul_iInf hf hg hfg
  simpa [f, g, sInf_eq_iInf, iInf_subtype] using hMain

/-- Rewrite the `sInf` over all set-cover costs as the corresponding
double `iInf` over covers. -/
private lemma BoxOuterMeasure.sInf_set_cover_cost_eq_iInf
    {d : ℕ} (Ω : Set (Fin d → ℝ)) :
    sInf
        {r : ENNReal | ∃ S : ℕ → Set (Fin d → ℝ), Ω ⊆ ⋃ i : ℕ, S i ∧
          r = ∑' i : ℕ, boxOuterMeasureCoverCost d (S i)}
      = ⨅ S : ℕ → Set (Fin d → ℝ), ⨅ (_ : Ω ⊆ ⋃ i : ℕ, S i),
          ∑' i : ℕ, boxOuterMeasureCoverCost d (S i) := by
  apply le_antisymm
  · refine le_iInf ?_
    intro S
    refine le_iInf ?_
    intro hS
    refine sInf_le ?_
    exact ⟨S, hS, rfl⟩
  · refine le_sInf ?_
    intro r hr
    rcases hr with ⟨S, hS, hrEq⟩
    rw [hrEq]
    exact iInf_le_of_le S (iInf_le_of_le hS le_rfl)

/-- The product of a positive-dimensional open box and a set of zero cover cost has
box outer measure zero. -/
private lemma BoxOuterMeasure.box_prod_eq_zero_of_coverCost_right
    (d m : ℕ) (U : OpenBox (d + 1)) (B : Set (Fin m → ℝ))
    (hBcost0 : boxOuterMeasureCoverCost m B = 0) :
    boxOuterMeasure ((d + 1) + m)
      ((Fin.appendEquiv (d + 1) m : (Fin (d + 1) → ℝ) × (Fin m → ℝ) ≃
          (Fin ((d + 1) + m) → ℝ)).symm ⁻¹' (U.toSet ×ˢ B)) = 0 := by
  let A : Set (Fin (d + 1) → ℝ) := U.toSet
  let Z : OpenBox (d + 1) := OpenBox.zero d
  let C : ℕ → OpenBox (d + 1) := fun j => if j = 0 then U else Z
  have hCcover : IsCoveredByBoxes A C := by
    intro x hx
    refine Set.mem_iUnion.mpr ?_
    refine ⟨0, ?_⟩
    simpa [A, C] using hx
  have hsumC : (∑' j, ENNReal.ofReal ((C j).volume)) = ENNReal.ofReal (U.volume) := by
    rw [tsum_eq_single 0]
    · simp [C]
    · intro j hj
      simp [C, hj, Z, OpenBox.volume_zero]
  by_cases hBempty : B = ∅
  · subst hBempty
    simp
  · let SB : Set ENNReal :=
      {s : ENNReal | ∃ D : ℕ → OpenBox m, IsCoveredByBoxes B D ∧
        s = ∑' j, ENNReal.ofReal ((D j).volume)}
    have hBne : B.Nonempty := Set.nonempty_iff_ne_empty.mpr hBempty
    have hBraw : boxOuterMeasureCoverCost m B = sInf SB := by
      simpa [SB] using
        boxOuterMeasureCoverCost_eq_rawInf_of_nonempty (d := m) (Ω := B) (hΩ := hBne)
    have hSBzero : sInf SB = 0 := by
      simpa [hBraw] using hBcost0
    have hSB_top : sInf SB ≠ ⊤ := by
      rw [hSBzero]
      simp
    have hBfinite : ∃ s ∈ SB, s ≠ ⊤ :=
      BoxOuterMeasure.exists_ne_top_of_sInf_ne_top SB hSB_top
    have hRect : ∀ s ∈ SB,
        boxOuterMeasure ((d + 1) + m)
          ((Fin.appendEquiv (d + 1) m : (Fin (d + 1) → ℝ) × (Fin m → ℝ) ≃
              (Fin ((d + 1) + m) → ℝ)).symm ⁻¹' (A ×ˢ B))
            ≤ ENNReal.ofReal U.volume * s := by
      intro s hs
      rcases hs with ⟨D, hD, hsEq⟩
      have hBound :=
        BoxOuterMeasure.le_of_box_covers (A := A) (B := B) (C := C) (D := D) hCcover hD
      rw [hsumC, ← hsEq] at hBound
      simpa [A] using hBound
    let f : Unit → ENNReal := fun _ => ENNReal.ofReal U.volume
    let g : SB → ENNReal := fun s => (s : ENNReal)
    have hf : ∃ i : Unit, f i ≠ ⊤ := by
      refine ⟨(), ?_⟩
      simp [f]
    have hg : ∃ j : SB, g j ≠ ⊤ := by
      rcases hBfinite with ⟨s, hs, hsTop⟩
      exact ⟨⟨s, hs⟩, hsTop⟩
    have hMain :
        boxOuterMeasure ((d + 1) + m)
          ((Fin.appendEquiv (d + 1) m : (Fin (d + 1) → ℝ) × (Fin m → ℝ) ≃
              (Fin ((d + 1) + m) → ℝ)).symm ⁻¹' (A ×ˢ B))
          ≤ (⨅ i, f i) * ⨅ j, g j := by
      refine ENNReal.le_iInf_mul_iInf hf hg ?_
      intro i j
      simpa [f, g, mul_comm] using hRect j j.2
    have hLe :
        boxOuterMeasure ((d + 1) + m)
          ((Fin.appendEquiv (d + 1) m : (Fin (d + 1) → ℝ) × (Fin m → ℝ) ≃
              (Fin ((d + 1) + m) → ℝ)).symm ⁻¹' (A ×ˢ B))
          ≤ ENNReal.ofReal U.volume * sInf SB := by
      simpa [f, g, sInf_eq_iInf, iInf_subtype, mul_comm] using hMain
    have hLeZero :
        boxOuterMeasure ((d + 1) + m)
          ((Fin.appendEquiv (d + 1) m : (Fin (d + 1) → ℝ) × (Fin m → ℝ) ≃
              (Fin ((d + 1) + m) → ℝ)).symm ⁻¹' (A ×ˢ B))
          ≤ 0 := by
      calc
        boxOuterMeasure ((d + 1) + m)
            ((Fin.appendEquiv (d + 1) m : (Fin (d + 1) → ℝ) × (Fin m → ℝ) ≃
                (Fin ((d + 1) + m) → ℝ)).symm ⁻¹' (A ×ˢ B))
            ≤ ENNReal.ofReal U.volume * sInf SB := hLe
        _ = ENNReal.ofReal U.volume * 0 := by rw [hSBzero]
        _ = 0 := by simp
    have hZeroLe :
        0 ≤ boxOuterMeasure ((d + 1) + m)
          ((Fin.appendEquiv (d + 1) m : (Fin (d + 1) → ℝ) × (Fin m → ℝ) ≃
              (Fin ((d + 1) + m) → ℝ)).symm ⁻¹' (A ×ˢ B)) := by
      exact bot_le
    have hEq :
        boxOuterMeasure ((d + 1) + m)
          ((Fin.appendEquiv (d + 1) m : (Fin (d + 1) → ℝ) × (Fin m → ℝ) ≃
              (Fin ((d + 1) + m) → ℝ)).symm ⁻¹' (A ×ˢ B)) = 0 :=
      le_antisymm hLeZero hZeroLe
    simpa [A] using hEq

/-- The product of a set of zero cover cost and a positive-dimensional open box has
box outer measure zero. -/
private lemma BoxOuterMeasure.prod_box_eq_zero_of_coverCost_left
    (n d : ℕ) (A : Set (Fin n → ℝ)) (V : OpenBox (d + 1))
    (hAcost0 : boxOuterMeasureCoverCost n A = 0) :
    boxOuterMeasure (n + (d + 1))
      ((Fin.appendEquiv n (d + 1) : (Fin n → ℝ) × (Fin (d + 1) → ℝ) ≃
          (Fin (n + (d + 1)) → ℝ)).symm ⁻¹' (A ×ˢ V.toSet)) = 0 := by
  let B : Set (Fin (d + 1) → ℝ) := V.toSet
  let Z : OpenBox (d + 1) := OpenBox.zero d
  let D : ℕ → OpenBox (d + 1) := fun j => if j = 0 then V else Z
  have hDcover : IsCoveredByBoxes B D := by
    intro y hy
    refine Set.mem_iUnion.mpr ?_
    refine ⟨0, ?_⟩
    simpa [B, D] using hy
  have hsumD : (∑' j, ENNReal.ofReal ((D j).volume)) = ENNReal.ofReal (V.volume) := by
    rw [tsum_eq_single 0]
    · simp [D]
    · intro j hj
      simp [D, hj, Z, OpenBox.volume_zero]
  by_cases hAempty : A = ∅
  · subst hAempty
    simp
  · let SA : Set ENNReal :=
      {r : ENNReal | ∃ C : ℕ → OpenBox n, IsCoveredByBoxes A C ∧
        r = ∑' j, ENNReal.ofReal ((C j).volume)}
    have hAne : A.Nonempty := Set.nonempty_iff_ne_empty.mpr hAempty
    have hAraw : boxOuterMeasureCoverCost n A = sInf SA := by
      simpa [SA] using
        boxOuterMeasureCoverCost_eq_rawInf_of_nonempty (d := n) (Ω := A) (hΩ := hAne)
    have hSAzero : sInf SA = 0 := by
      simpa [hAraw] using hAcost0
    have hSA_top : sInf SA ≠ ⊤ := by
      rw [hSAzero]
      simp
    have hAfinite : ∃ r ∈ SA, r ≠ ⊤ :=
      BoxOuterMeasure.exists_ne_top_of_sInf_ne_top SA hSA_top
    have hRect : ∀ r ∈ SA,
        boxOuterMeasure (n + (d + 1))
          ((Fin.appendEquiv n (d + 1) : (Fin n → ℝ) × (Fin (d + 1) → ℝ) ≃
              (Fin (n + (d + 1)) → ℝ)).symm ⁻¹' (A ×ˢ B))
            ≤ r * ENNReal.ofReal V.volume := by
      intro r hr
      rcases hr with ⟨C, hC, hrEq⟩
      have hBound :=
        BoxOuterMeasure.le_of_box_covers (A := A) (B := B) (C := C) (D := D) hC hDcover
      rw [← hrEq, hsumD] at hBound
      simpa [B] using hBound
    let f : SA → ENNReal := fun r => (r : ENNReal)
    let g : Unit → ENNReal := fun _ => ENNReal.ofReal V.volume
    have hf : ∃ i : SA, f i ≠ ⊤ := by
      rcases hAfinite with ⟨r, hr, hrTop⟩
      exact ⟨⟨r, hr⟩, hrTop⟩
    have hg : ∃ j : Unit, g j ≠ ⊤ := by
      refine ⟨(), ?_⟩
      simp [g]
    have hMain :
        boxOuterMeasure (n + (d + 1))
          ((Fin.appendEquiv n (d + 1) : (Fin n → ℝ) × (Fin (d + 1) → ℝ) ≃
              (Fin (n + (d + 1)) → ℝ)).symm ⁻¹' (A ×ˢ B))
          ≤ (⨅ i, f i) * ⨅ j, g j := by
      refine ENNReal.le_iInf_mul_iInf hf hg ?_
      intro i j
      simpa [f, g] using hRect i i.2
    have hLe :
        boxOuterMeasure (n + (d + 1))
          ((Fin.appendEquiv n (d + 1) : (Fin n → ℝ) × (Fin (d + 1) → ℝ) ≃
              (Fin (n + (d + 1)) → ℝ)).symm ⁻¹' (A ×ˢ B))
          ≤ sInf SA * ENNReal.ofReal V.volume := by
      simpa [f, g, sInf_eq_iInf, iInf_subtype] using hMain
    have hLeZero :
        boxOuterMeasure (n + (d + 1))
          ((Fin.appendEquiv n (d + 1) : (Fin n → ℝ) × (Fin (d + 1) → ℝ) ≃
              (Fin (n + (d + 1)) → ℝ)).symm ⁻¹' (A ×ˢ B))
          ≤ 0 := by
      calc
        boxOuterMeasure (n + (d + 1))
            ((Fin.appendEquiv n (d + 1) : (Fin n → ℝ) × (Fin (d + 1) → ℝ) ≃
                (Fin (n + (d + 1)) → ℝ)).symm ⁻¹' (A ×ˢ B))
            ≤ sInf SA * ENNReal.ofReal V.volume := hLe
        _ = 0 * ENNReal.ofReal V.volume := by rw [hSAzero]
        _ = 0 := by simp
    have hZeroLe :
        0 ≤ boxOuterMeasure (n + (d + 1))
          ((Fin.appendEquiv n (d + 1) : (Fin n → ℝ) × (Fin (d + 1) → ℝ) ≃
              (Fin (n + (d + 1)) → ℝ)).symm ⁻¹' (A ×ˢ B)) := by
      exact bot_le
    have hEq :
        boxOuterMeasure (n + (d + 1))
          ((Fin.appendEquiv n (d + 1) : (Fin n → ℝ) × (Fin (d + 1) → ℝ) ≃
              (Fin (n + (d + 1)) → ℝ)).symm ⁻¹' (A ×ˢ B)) = 0 :=
      le_antisymm hLeZero hZeroLe
    simpa [B] using hEq

/-- A right factor with zero box cover cost makes the product have box outer measure zero. -/
private lemma BoxOuterMeasure.prod_eq_zero_of_coverCost_right
    (n m : ℕ) (A : Set (Fin n → ℝ)) (B : Set (Fin m → ℝ))
    (hBcost0 : boxOuterMeasureCoverCost m B = 0) :
    boxOuterMeasure (n + m)
      ((Fin.appendEquiv n m : (Fin n → ℝ) × (Fin m → ℝ) ≃ (Fin (n + m) → ℝ)).symm ⁻¹'
        (A ×ˢ B)) = 0 := by
  cases n with
  | zero =>
      have hOuterLeCost : boxOuterMeasure m B ≤ boxOuterMeasureCoverCost m B := by
        simpa [boxOuterMeasure] using
          (MeasureTheory.OuterMeasure.ofFunction_le
            (m := boxOuterMeasureCoverCost m)
            (m_empty := boxOuterMeasureCoverCost_empty m)
            (s := B))
      have hBzero : boxOuterMeasure m B = 0 := by
        have hLeZero : boxOuterMeasure m B ≤ 0 := by
          simpa [hBcost0] using hOuterLeCost
        exact le_antisymm hLeZero bot_le
      have hSubset :
          ((Fin.appendEquiv 0 m : (Fin 0 → ℝ) × (Fin m → ℝ) ≃ (Fin (0 + m) → ℝ)).symm ⁻¹'
            (A ×ˢ B)) ⊆
            ((Fin.appendEquiv 0 m : (Fin 0 → ℝ) × (Fin m → ℝ) ≃ (Fin (0 + m) → ℝ)).symm ⁻¹'
              ((Set.univ : Set (Fin 0 → ℝ)) ×ˢ B)) := by
        intro x hx
        exact ⟨by simp, hx.2⟩
      have hMono :
          boxOuterMeasure (0 + m)
            ((Fin.appendEquiv 0 m : (Fin 0 → ℝ) × (Fin m → ℝ) ≃ (Fin (0 + m) → ℝ)).symm ⁻¹'
              (A ×ˢ B)) ≤
            boxOuterMeasure (0 + m)
              ((Fin.appendEquiv 0 m : (Fin 0 → ℝ) × (Fin m → ℝ) ≃ (Fin (0 + m) → ℝ)).symm ⁻¹'
                ((Set.univ : Set (Fin 0 → ℝ)) ×ˢ B)) :=
        (boxOuterMeasure (0 + m)).mono hSubset
      have hLeZero : boxOuterMeasure (0 + m)
          ((Fin.appendEquiv 0 m : (Fin 0 → ℝ) × (Fin m → ℝ) ≃ (Fin (0 + m) → ℝ)).symm ⁻¹'
            (A ×ˢ B)) ≤ 0 := by
        calc
          boxOuterMeasure (0 + m)
              ((Fin.appendEquiv 0 m : (Fin 0 → ℝ) × (Fin m → ℝ) ≃ (Fin (0 + m) → ℝ)).symm ⁻¹'
                (A ×ˢ B))
              ≤ boxOuterMeasure (0 + m)
                  ((Fin.appendEquiv 0 m :
                      (Fin 0 → ℝ) × (Fin m → ℝ) ≃ (Fin (0 + m) → ℝ)).symm ⁻¹'
                    ((Set.univ : Set (Fin 0 → ℝ)) ×ˢ B)) := hMono
          _ = boxOuterMeasure m B :=
            BoxOuterMeasure.zero_left_preimage_univ_prod m B
          _ = 0 := hBzero
      have hZeroLe : 0 ≤ boxOuterMeasure (0 + m)
          ((Fin.appendEquiv 0 m : (Fin 0 → ℝ) × (Fin m → ℝ) ≃ (Fin (0 + m) → ℝ)).symm ⁻¹'
            (A ×ˢ B)) := by
        exact bot_le
      have hEq : boxOuterMeasure (0 + m)
          ((Fin.appendEquiv 0 m : (Fin 0 → ℝ) × (Fin m → ℝ) ≃ (Fin (0 + m) → ℝ)).symm ⁻¹'
            (A ×ˢ B)) = 0 :=
        le_antisymm hLeZero hZeroLe
      simpa [Nat.zero_add] using hEq
  | succ d =>
      let S : ℕ → Set (Fin (d + 1) → ℝ) :=
        fun k => (OpenBox.standard d k).toSet
      have hCoverUniv :
          (Set.univ : Set (Fin (d + 1) → ℝ)) ⊆ ⋃ k : ℕ, S k := by
        simpa [S] using OpenBox.iUnion_standard d
      have hCoverA : A ⊆ ⋃ k : ℕ, S k := by
        intro x hxA
        exact hCoverUniv (by simp)
      have hSlices : ∀ k : ℕ,
          boxOuterMeasure ((d + 1) + m)
            ((Fin.appendEquiv (d + 1) m : (Fin (d + 1) → ℝ) × (Fin m → ℝ) ≃
                (Fin ((d + 1) + m) → ℝ)).symm ⁻¹' (S k ×ˢ B)) = 0 := by
        intro k
        simpa [S] using
          BoxOuterMeasure.box_prod_eq_zero_of_coverCost_right
            d m (OpenBox.standard d k) B hBcost0
      simpa using
        BoxOuterMeasure.prod_eq_zero_of_left_cover
          (n := d + 1) (m := m) (A := A) (B := B) (S := S) hCoverA hSlices

/-- A left factor with zero box cover cost makes the product have box outer measure zero. -/
private lemma BoxOuterMeasure.prod_eq_zero_of_coverCost_left
    (n m : ℕ) (A : Set (Fin n → ℝ)) (B : Set (Fin m → ℝ))
    (hAcost0 : boxOuterMeasureCoverCost n A = 0) :
    boxOuterMeasure (n + m)
      ((Fin.appendEquiv n m : (Fin n → ℝ) × (Fin m → ℝ) ≃ (Fin (n + m) → ℝ)).symm ⁻¹'
        (A ×ˢ B)) = 0 := by
  cases m with
  | zero =>
      have hOuterLeCost : boxOuterMeasure n A ≤ boxOuterMeasureCoverCost n A := by
        simpa [boxOuterMeasure] using
          (MeasureTheory.OuterMeasure.ofFunction_le
            (m := boxOuterMeasureCoverCost n)
            (m_empty := boxOuterMeasureCoverCost_empty n)
            (s := A))
      have hAzero : boxOuterMeasure n A = 0 := by
        have hLeZero : boxOuterMeasure n A ≤ 0 := by
          simpa [hAcost0] using hOuterLeCost
        exact le_antisymm hLeZero bot_le
      have hSubset :
          ((Fin.appendEquiv n 0 : (Fin n → ℝ) × (Fin 0 → ℝ) ≃ (Fin (n + 0) → ℝ)).symm ⁻¹'
            (A ×ˢ B)) ⊆
            ((Fin.appendEquiv n 0 : (Fin n → ℝ) × (Fin 0 → ℝ) ≃ (Fin (n + 0) → ℝ)).symm ⁻¹'
              (A ×ˢ (Set.univ : Set (Fin 0 → ℝ)))) := by
        intro x hx
        exact ⟨hx.1, by simp⟩
      have hMono :
          boxOuterMeasure (n + 0)
            ((Fin.appendEquiv n 0 : (Fin n → ℝ) × (Fin 0 → ℝ) ≃ (Fin (n + 0) → ℝ)).symm ⁻¹'
              (A ×ˢ B)) ≤
            boxOuterMeasure (n + 0)
              ((Fin.appendEquiv n 0 : (Fin n → ℝ) × (Fin 0 → ℝ) ≃ (Fin (n + 0) → ℝ)).symm ⁻¹'
                (A ×ˢ (Set.univ : Set (Fin 0 → ℝ)))) :=
        (boxOuterMeasure (n + 0)).mono hSubset
      have hLeZero : boxOuterMeasure (n + 0)
          ((Fin.appendEquiv n 0 : (Fin n → ℝ) × (Fin 0 → ℝ) ≃ (Fin (n + 0) → ℝ)).symm ⁻¹'
            (A ×ˢ B)) ≤ 0 := by
        calc
          boxOuterMeasure (n + 0)
              ((Fin.appendEquiv n 0 : (Fin n → ℝ) × (Fin 0 → ℝ) ≃ (Fin (n + 0) → ℝ)).symm ⁻¹'
                (A ×ˢ B))
              ≤ boxOuterMeasure (n + 0)
                  ((Fin.appendEquiv n 0 :
                      (Fin n → ℝ) × (Fin 0 → ℝ) ≃ (Fin (n + 0) → ℝ)).symm ⁻¹'
                    (A ×ˢ (Set.univ : Set (Fin 0 → ℝ)))) := hMono
          _ = boxOuterMeasure n A :=
            BoxOuterMeasure.zero_right_preimage_prod_univ n A
          _ = 0 := hAzero
      have hZeroLe : 0 ≤ boxOuterMeasure (n + 0)
          ((Fin.appendEquiv n 0 : (Fin n → ℝ) × (Fin 0 → ℝ) ≃ (Fin (n + 0) → ℝ)).symm ⁻¹'
            (A ×ˢ B)) := by
        exact bot_le
      have hEq : boxOuterMeasure (n + 0)
          ((Fin.appendEquiv n 0 : (Fin n → ℝ) × (Fin 0 → ℝ) ≃ (Fin (n + 0) → ℝ)).symm ⁻¹'
            (A ×ˢ B)) = 0 :=
        le_antisymm hLeZero hZeroLe
      simpa [Nat.add_zero] using hEq
  | succ d =>
      let T : ℕ → Set (Fin (d + 1) → ℝ) :=
        fun k => (OpenBox.standard d k).toSet
      have hCoverUniv :
          (Set.univ : Set (Fin (d + 1) → ℝ)) ⊆ ⋃ k : ℕ, T k := by
        simpa [T] using OpenBox.iUnion_standard d
      have hCoverB : B ⊆ ⋃ k : ℕ, T k := by
        intro y hyB
        exact hCoverUniv (by simp)
      have hSlices : ∀ k : ℕ,
          boxOuterMeasure (n + (d + 1))
            ((Fin.appendEquiv n (d + 1) : (Fin n → ℝ) × (Fin (d + 1) → ℝ) ≃
                (Fin (n + (d + 1)) → ℝ)).symm ⁻¹' (A ×ˢ T k)) = 0 := by
        intro k
        simpa [T] using
          BoxOuterMeasure.prod_box_eq_zero_of_coverCost_left
            n d A (OpenBox.standard d k) hAcost0
      simpa using
        BoxOuterMeasure.prod_eq_zero_of_right_cover
          (n := n) (m := d + 1) (A := A) (B := B) (T := T) hCoverB hSlices

/-- Rectangle preimages are bounded by the product of the
box-cover costs of the two factors. -/
lemma boxOuterMeasure_prod_le_coverCost_mul
    {n m : ℕ} (A : Set (Fin n → ℝ)) (B : Set (Fin m → ℝ)) :
    boxOuterMeasure (n + m)
      ((Fin.appendEquiv n m : (Fin n → ℝ) × (Fin m → ℝ) ≃ (Fin (n + m) → ℝ)).symm ⁻¹'
        (A ×ˢ B)) ≤
      boxOuterMeasureCoverCost n A * boxOuterMeasureCoverCost m B := by
  by_cases hA : A = ∅
  · subst hA
    simp [boxOuterMeasureCoverCost_empty]
  · by_cases hB : B = ∅
    · subst hB
      simp [boxOuterMeasureCoverCost_empty]
    · let SA : Set ENNReal :=
        {r : ENNReal | ∃ C : ℕ → OpenBox n, IsCoveredByBoxes A C ∧
          r = ∑' j, ENNReal.ofReal ((C j).volume)}
      let SB : Set ENNReal :=
        {r : ENNReal | ∃ D : ℕ → OpenBox m, IsCoveredByBoxes B D ∧
          r = ∑' j, ENNReal.ofReal ((D j).volume)}
      have hAne : A.Nonempty := Set.nonempty_iff_ne_empty.mpr hA
      have hBne : B.Nonempty := Set.nonempty_iff_ne_empty.mpr hB
      have hAraw : boxOuterMeasureCoverCost n A = sInf SA := by
        simpa [SA] using
          boxOuterMeasureCoverCost_eq_rawInf_of_nonempty (d := n) (Ω := A) (hΩ := hAne)
      have hBraw : boxOuterMeasureCoverCost m B = sInf SB := by
        simpa [SB] using
          boxOuterMeasureCoverCost_eq_rawInf_of_nonempty (d := m) (Ω := B) (hΩ := hBne)
      have hRect :
          ∀ r ∈ SA, ∀ s ∈ SB,
            boxOuterMeasure (n + m)
              ((Fin.appendEquiv n m : (Fin n → ℝ) × (Fin m → ℝ) ≃
                  (Fin (n + m) → ℝ)).symm ⁻¹' (A ×ˢ B)) ≤ r * s := by
        intro r hr s hs
        rcases hr with ⟨C, hC, hrEq⟩
        rcases hs with ⟨D, hD, hsEq⟩
        rw [hrEq, hsEq]
        exact BoxOuterMeasure.le_of_box_covers (A := A) (B := B) (C := C) (D := D) hC hD
      by_cases hSA_top : sInf SA = ⊤
      · have hCostA_top : boxOuterMeasureCoverCost n A = ⊤ := by
          simpa [hAraw] using hSA_top
        by_cases hCostB_zero : boxOuterMeasureCoverCost m B = 0
        · have hRectZero :
            boxOuterMeasure (n + m)
              ((Fin.appendEquiv n m : (Fin n → ℝ) × (Fin m → ℝ) ≃
                  (Fin (n + m) → ℝ)).symm ⁻¹' (A ×ˢ B)) = 0 :=
            BoxOuterMeasure.prod_eq_zero_of_coverCost_right
              n m A B hCostB_zero
          calc
            boxOuterMeasure (n + m)
                ((Fin.appendEquiv n m : (Fin n → ℝ) × (Fin m → ℝ) ≃
                    (Fin (n + m) → ℝ)).symm ⁻¹' (A ×ˢ B))
                = 0 := hRectZero
            _ ≤ boxOuterMeasureCoverCost n A * boxOuterMeasureCoverCost m B := by
                simp [hCostB_zero]
        · have hMulTop :
            boxOuterMeasureCoverCost n A * boxOuterMeasureCoverCost m B = ⊤ := by
            simpa [hCostA_top] using (ENNReal.top_mul hCostB_zero)
          calc
            boxOuterMeasure (n + m)
                ((Fin.appendEquiv n m : (Fin n → ℝ) × (Fin m → ℝ) ≃
                    (Fin (n + m) → ℝ)).symm ⁻¹' (A ×ˢ B))
                ≤ ⊤ := le_top
            _ = boxOuterMeasureCoverCost n A * boxOuterMeasureCoverCost m B := by
                symm
                exact hMulTop
      · by_cases hSB_top : sInf SB = ⊤
        · have hCostB_top : boxOuterMeasureCoverCost m B = ⊤ := by
            simpa [hBraw] using hSB_top
          by_cases hCostA_zero : boxOuterMeasureCoverCost n A = 0
          · have hRectZero :
              boxOuterMeasure (n + m)
                ((Fin.appendEquiv n m : (Fin n → ℝ) × (Fin m → ℝ) ≃
                    (Fin (n + m) → ℝ)).symm ⁻¹' (A ×ˢ B)) = 0 :=
              BoxOuterMeasure.prod_eq_zero_of_coverCost_left
                n m A B hCostA_zero
            calc
              boxOuterMeasure (n + m)
                  ((Fin.appendEquiv n m : (Fin n → ℝ) × (Fin m → ℝ) ≃
                      (Fin (n + m) → ℝ)).symm ⁻¹' (A ×ˢ B))
                  = 0 := hRectZero
              _ ≤ boxOuterMeasureCoverCost n A * boxOuterMeasureCoverCost m B := by
                  simp [hCostA_zero]
          · have hMulTop :
              boxOuterMeasureCoverCost n A * boxOuterMeasureCoverCost m B = ⊤ := by
              simpa [hCostB_top] using (ENNReal.mul_top hCostA_zero)
            calc
              boxOuterMeasure (n + m)
                  ((Fin.appendEquiv n m : (Fin n → ℝ) × (Fin m → ℝ) ≃
                      (Fin (n + m) → ℝ)).symm ⁻¹' (A ×ˢ B))
                  ≤ ⊤ := le_top
              _ = boxOuterMeasureCoverCost n A * boxOuterMeasureCoverCost m B := by
                  symm
                  exact hMulTop
        · have hAfinite : ∃ r ∈ SA, r ≠ ⊤ :=
            BoxOuterMeasure.exists_ne_top_of_sInf_ne_top SA hSA_top
          have hBfinite : ∃ s ∈ SB, s ≠ ⊤ :=
            BoxOuterMeasure.exists_ne_top_of_sInf_ne_top SB hSB_top
          have hBound : boxOuterMeasure (n + m)
              ((Fin.appendEquiv n m : (Fin n → ℝ) × (Fin m → ℝ) ≃
                  (Fin (n + m) → ℝ)).symm ⁻¹' (A ×ˢ B)) ≤ sInf SA * sInf SB :=
            BoxOuterMeasure.le_sInf_mul_sInf hRect hAfinite hBfinite
          calc
            boxOuterMeasure (n + m)
                ((Fin.appendEquiv n m : (Fin n → ℝ) × (Fin m → ℝ) ≃
                    (Fin (n + m) → ℝ)).symm ⁻¹' (A ×ˢ B))
                ≤ sInf SA * sInf SB := hBound
            _ = boxOuterMeasureCoverCost n A * boxOuterMeasureCoverCost m B := by
                rw [hAraw, hBraw]

/-- Fixed covers by arbitrary sets induce the corresponding
box-cover-cost product bound for rectangle preimages. -/
private lemma BoxOuterMeasure.le_of_set_covers
    {n m : ℕ} (A : Set (Fin n → ℝ)) (B : Set (Fin m → ℝ))
    (S : ℕ → Set (Fin n → ℝ)) (T : ℕ → Set (Fin m → ℝ))
    (hA : A ⊆ ⋃ i : ℕ, S i) (hB : B ⊆ ⋃ j : ℕ, T j) :
    boxOuterMeasure (n + m)
      ((Fin.appendEquiv n m : (Fin n → ℝ) × (Fin m → ℝ) ≃ (Fin (n + m) → ℝ)).symm ⁻¹'
        (A ×ˢ B)) ≤
      (∑' i : ℕ, boxOuterMeasureCoverCost n (S i)) *
        (∑' j : ℕ, boxOuterMeasureCoverCost m (T j)) := by
  let P : ℕ → Set (Fin (n + m) → ℝ) := fun k =>
    ((Fin.appendEquiv n m : (Fin n → ℝ) × (Fin m → ℝ) ≃
        (Fin (n + m) → ℝ)).symm ⁻¹' (S k.unpair.1 ×ˢ T k.unpair.2))
  have hSubset :
      ((Fin.appendEquiv n m : (Fin n → ℝ) × (Fin m → ℝ) ≃ (Fin (n + m) → ℝ)).symm ⁻¹'
        (A ×ˢ B)) ⊆ ⋃ k : ℕ, P k := by
    intro x hx
    rcases Set.mem_iUnion.mp (hA hx.1) with ⟨i, hi⟩
    rcases Set.mem_iUnion.mp (hB hx.2) with ⟨j, hj⟩
    refine Set.mem_iUnion.mpr ?_
    refine ⟨Nat.pair i j, ?_⟩
    change (Fin.appendEquiv n m).symm x ∈
      S (Nat.unpair (Nat.pair i j)).1 ×ˢ T (Nat.unpair (Nat.pair i j)).2
    simpa using And.intro hi hj
  have hMono :
      boxOuterMeasure (n + m)
        ((Fin.appendEquiv n m : (Fin n → ℝ) × (Fin m → ℝ) ≃ (Fin (n + m) → ℝ)).symm ⁻¹'
          (A ×ˢ B)) ≤
        boxOuterMeasure (n + m) (⋃ k : ℕ, P k) :=
    (boxOuterMeasure (n + m)).mono hSubset
  have hUnion :
      boxOuterMeasure (n + m) (⋃ k : ℕ, P k) ≤
        ∑' k : ℕ, boxOuterMeasure (n + m) (P k) :=
    MeasureTheory.measure_iUnion_le (μ := boxOuterMeasure (n + m)) (s := P)
  have hCell :
      ∀ k : ℕ, boxOuterMeasure (n + m) (P k) ≤
        boxOuterMeasureCoverCost n (S k.unpair.1) *
          boxOuterMeasureCoverCost m (T k.unpair.2) := by
    intro k
    simpa [P] using boxOuterMeasure_prod_le_coverCost_mul
      (n := n) (m := m) (A := S k.unpair.1) (B := T k.unpair.2)
  have hSumLe :
      (∑' k : ℕ, boxOuterMeasure (n + m) (P k)) ≤
        ∑' k : ℕ, boxOuterMeasureCoverCost n (S k.unpair.1) *
          boxOuterMeasureCoverCost m (T k.unpair.2) := by
    exact ENNReal.tsum_le_tsum hCell
  have hPair :
      (∑' k : ℕ, boxOuterMeasureCoverCost n (S k.unpair.1) *
          boxOuterMeasureCoverCost m (T k.unpair.2))
        = ∑' p : ℕ × ℕ, boxOuterMeasureCoverCost n (S p.1) *
            boxOuterMeasureCoverCost m (T p.2) := by
    simpa [Nat.pairEquiv_symm_apply] using
      (Equiv.tsum_eq Nat.pairEquiv.symm
        (fun p : ℕ × ℕ =>
          boxOuterMeasureCoverCost n (S p.1) * boxOuterMeasureCoverCost m (T p.2)))
  have hProd :
      (∑' p : ℕ × ℕ, boxOuterMeasureCoverCost n (S p.1) *
          boxOuterMeasureCoverCost m (T p.2))
        = ∑' i : ℕ, ∑' j : ℕ,
            boxOuterMeasureCoverCost n (S i) * boxOuterMeasureCoverCost m (T j) := by
    simpa using
      (ENNReal.tsum_prod (f := fun i j : ℕ =>
        boxOuterMeasureCoverCost n (S i) * boxOuterMeasureCoverCost m (T j)))
  have hMul :
      (∑' i : ℕ, ∑' j : ℕ,
          boxOuterMeasureCoverCost n (S i) * boxOuterMeasureCoverCost m (T j))
        = (∑' i : ℕ, boxOuterMeasureCoverCost n (S i)) *
            (∑' j : ℕ, boxOuterMeasureCoverCost m (T j)) := by
    calc
      (∑' i : ℕ, ∑' j : ℕ,
          boxOuterMeasureCoverCost n (S i) * boxOuterMeasureCoverCost m (T j))
          = ∑' i : ℕ,
              boxOuterMeasureCoverCost n (S i) *
                (∑' j : ℕ, boxOuterMeasureCoverCost m (T j)) := by
            refine tsum_congr ?_
            intro i
            rw [ENNReal.tsum_mul_left]
      _ = (∑' i : ℕ, boxOuterMeasureCoverCost n (S i)) *
            (∑' j : ℕ, boxOuterMeasureCoverCost m (T j)) := by
            rw [ENNReal.tsum_mul_right]
  calc
    boxOuterMeasure (n + m)
        ((Fin.appendEquiv n m : (Fin n → ℝ) × (Fin m → ℝ) ≃
            (Fin (n + m) → ℝ)).symm ⁻¹' (A ×ˢ B))
        ≤ boxOuterMeasure (n + m) (⋃ k : ℕ, P k) := hMono
    _ ≤ ∑' k : ℕ, boxOuterMeasure (n + m) (P k) := hUnion
    _ ≤ ∑' k : ℕ, boxOuterMeasureCoverCost n (S k.unpair.1) *
          boxOuterMeasureCoverCost m (T k.unpair.2) := hSumLe
    _ = ∑' p : ℕ × ℕ, boxOuterMeasureCoverCost n (S p.1) *
          boxOuterMeasureCoverCost m (T p.2) := hPair
    _ = ∑' i : ℕ, ∑' j : ℕ,
          boxOuterMeasureCoverCost n (S i) * boxOuterMeasureCoverCost m (T j) := hProd
    _ = (∑' i : ℕ, boxOuterMeasureCoverCost n (S i)) *
          (∑' j : ℕ, boxOuterMeasureCoverCost m (T j)) := hMul

/-- The product of a positive-dimensional open box and a set of box outer measure zero
has box outer measure zero. -/
private lemma BoxOuterMeasure.box_prod_eq_zero_of_right
    (d m : ℕ) (U : OpenBox (d + 1)) (B : Set (Fin m → ℝ))
    (hBzero : boxOuterMeasure m B = 0) :
    boxOuterMeasure ((d + 1) + m)
      ((Fin.appendEquiv (d + 1) m : (Fin (d + 1) → ℝ) × (Fin m → ℝ) ≃
          (Fin ((d + 1) + m) → ℝ)).symm ⁻¹' (U.toSet ×ˢ B)) = 0 := by
  let A : Set (Fin (d + 1) → ℝ) := U.toSet
  let SA : Set ENNReal :=
    {r : ENNReal | ∃ S : ℕ → Set (Fin (d + 1) → ℝ), A ⊆ ⋃ i : ℕ, S i ∧
      r = ∑' i : ℕ, boxOuterMeasureCoverCost (d + 1) (S i)}
  let SB : Set ENNReal :=
    {r : ENNReal | ∃ T : ℕ → Set (Fin m → ℝ), B ⊆ ⋃ j : ℕ, T j ∧
      r = ∑' j : ℕ, boxOuterMeasureCoverCost m (T j)}
  have hAeq : boxOuterMeasure (d + 1) A = sInf SA := by
    calc
      boxOuterMeasure (d + 1) A
          = ⨅ S : ℕ → Set (Fin (d + 1) → ℝ), ⨅ (_ : A ⊆ ⋃ i : ℕ, S i),
              ∑' i : ℕ, boxOuterMeasureCoverCost (d + 1) (S i) := by
            simpa using boxOuterMeasure_apply (d + 1) A
      _ = sInf SA := by
            simpa [SA] using
              (BoxOuterMeasure.sInf_set_cover_cost_eq_iInf (d := d + 1) (Ω := A)).symm
  have hBeq : boxOuterMeasure m B = sInf SB := by
    calc
      boxOuterMeasure m B
          = ⨅ T : ℕ → Set (Fin m → ℝ), ⨅ (_ : B ⊆ ⋃ j : ℕ, T j),
              ∑' j : ℕ, boxOuterMeasureCoverCost m (T j) := by
            simpa using boxOuterMeasure_apply m B
      _ = sInf SB := by
            simpa [SB] using
              (BoxOuterMeasure.sInf_set_cover_cost_eq_iInf (d := m) (Ω := B)).symm
  have hRect :
      ∀ r ∈ SA, ∀ s ∈ SB,
        boxOuterMeasure ((d + 1) + m)
          ((Fin.appendEquiv (d + 1) m : (Fin (d + 1) → ℝ) × (Fin m → ℝ) ≃
              (Fin ((d + 1) + m) → ℝ)).symm ⁻¹' (A ×ˢ B)) ≤ r * s := by
    intro r hr s hs
    rcases hr with ⟨S, hS, hrEq⟩
    rcases hs with ⟨T, hT, hsEq⟩
    rw [hrEq, hsEq]
    exact BoxOuterMeasure.le_of_set_covers (A := A) (B := B) (S := S) (T := T) hS hT
  have hAouter : boxOuterMeasure (d + 1) A = ENNReal.ofReal U.volume := by
    simpa [A] using boxOuterMeasure_toSet d U
  have hA_top : boxOuterMeasure (d + 1) A ≠ ⊤ := by
    rw [hAouter]
    exact ENNReal.ofReal_ne_top
  have hSA_top : sInf SA ≠ ⊤ := by
    simpa [hAeq] using hA_top
  have hAfinite : ∃ r ∈ SA, r ≠ ⊤ :=
    BoxOuterMeasure.exists_ne_top_of_sInf_ne_top SA hSA_top
  have hSB_top : sInf SB ≠ ⊤ := by
    rw [← hBeq, hBzero]
    simp
  have hBfinite : ∃ s ∈ SB, s ≠ ⊤ :=
    BoxOuterMeasure.exists_ne_top_of_sInf_ne_top SB hSB_top
  have hBound : boxOuterMeasure ((d + 1) + m)
      ((Fin.appendEquiv (d + 1) m : (Fin (d + 1) → ℝ) × (Fin m → ℝ) ≃
          (Fin ((d + 1) + m) → ℝ)).symm ⁻¹' (A ×ˢ B)) ≤
        sInf SA * sInf SB :=
    BoxOuterMeasure.le_sInf_mul_sInf hRect hAfinite hBfinite
  have hSBzero : sInf SB = 0 := by
    simpa [hBeq] using hBzero
  have hLeZero : boxOuterMeasure ((d + 1) + m)
      ((Fin.appendEquiv (d + 1) m : (Fin (d + 1) → ℝ) × (Fin m → ℝ) ≃
          (Fin ((d + 1) + m) → ℝ)).symm ⁻¹' (A ×ˢ B)) ≤ 0 := by
    calc
      boxOuterMeasure ((d + 1) + m)
          ((Fin.appendEquiv (d + 1) m : (Fin (d + 1) → ℝ) × (Fin m → ℝ) ≃
              (Fin ((d + 1) + m) → ℝ)).symm ⁻¹' (A ×ˢ B))
          ≤ sInf SA * sInf SB := hBound
      _ = sInf SA * 0 := by rw [hSBzero]
      _ = 0 := by simp
  have hZeroLe : 0 ≤ boxOuterMeasure ((d + 1) + m)
      ((Fin.appendEquiv (d + 1) m : (Fin (d + 1) → ℝ) × (Fin m → ℝ) ≃
          (Fin ((d + 1) + m) → ℝ)).symm ⁻¹' (A ×ˢ B)) := by
    exact bot_le
  have hEq : boxOuterMeasure ((d + 1) + m)
      ((Fin.appendEquiv (d + 1) m : (Fin (d + 1) → ℝ) × (Fin m → ℝ) ≃
          (Fin ((d + 1) + m) → ℝ)).symm ⁻¹' (A ×ˢ B)) = 0 :=
    le_antisymm hLeZero hZeroLe
  simpa [A] using hEq

/-- The product of a set of box outer measure zero and a positive-dimensional open box
has box outer measure zero. -/
private lemma BoxOuterMeasure.prod_box_eq_zero_of_left
    (n d : ℕ) (A : Set (Fin n → ℝ)) (V : OpenBox (d + 1))
    (hAzero : boxOuterMeasure n A = 0) :
    boxOuterMeasure (n + (d + 1))
      ((Fin.appendEquiv n (d + 1) : (Fin n → ℝ) × (Fin (d + 1) → ℝ) ≃
          (Fin (n + (d + 1)) → ℝ)).symm ⁻¹' (A ×ˢ V.toSet)) = 0 := by
  let SA : Set ENNReal :=
    {r : ENNReal | ∃ S : ℕ → Set (Fin n → ℝ), A ⊆ ⋃ i : ℕ, S i ∧
      r = ∑' i : ℕ, boxOuterMeasureCoverCost n (S i)}
  let B : Set (Fin (d + 1) → ℝ) := V.toSet
  let SB : Set ENNReal :=
    {r : ENNReal | ∃ T : ℕ → Set (Fin (d + 1) → ℝ), B ⊆ ⋃ j : ℕ, T j ∧
      r = ∑' j : ℕ, boxOuterMeasureCoverCost (d + 1) (T j)}
  have hAeq : boxOuterMeasure n A = sInf SA := by
    calc
      boxOuterMeasure n A
          = ⨅ S : ℕ → Set (Fin n → ℝ), ⨅ (_ : A ⊆ ⋃ i : ℕ, S i),
              ∑' i : ℕ, boxOuterMeasureCoverCost n (S i) := by
            simpa using boxOuterMeasure_apply n A
      _ = sInf SA := by
            simpa [SA] using
              (BoxOuterMeasure.sInf_set_cover_cost_eq_iInf (d := n) (Ω := A)).symm
  have hBeq : boxOuterMeasure (d + 1) B = sInf SB := by
    calc
      boxOuterMeasure (d + 1) B
          = ⨅ T : ℕ → Set (Fin (d + 1) → ℝ), ⨅ (_ : B ⊆ ⋃ j : ℕ, T j),
              ∑' j : ℕ, boxOuterMeasureCoverCost (d + 1) (T j) := by
            simpa using boxOuterMeasure_apply (d + 1) B
      _ = sInf SB := by
            simpa [SB] using
              (BoxOuterMeasure.sInf_set_cover_cost_eq_iInf (d := d + 1) (Ω := B)).symm
  have hRect :
      ∀ r ∈ SA, ∀ s ∈ SB,
        boxOuterMeasure (n + (d + 1))
          ((Fin.appendEquiv n (d + 1) : (Fin n → ℝ) × (Fin (d + 1) → ℝ) ≃
              (Fin (n + (d + 1)) → ℝ)).symm ⁻¹' (A ×ˢ B)) ≤ r * s := by
    intro r hr s hs
    rcases hr with ⟨S, hS, hrEq⟩
    rcases hs with ⟨T, hT, hsEq⟩
    rw [hrEq, hsEq]
    exact BoxOuterMeasure.le_of_set_covers (A := A) (B := B) (S := S) (T := T) hS hT
  have hBouter : boxOuterMeasure (d + 1) B = ENNReal.ofReal V.volume := by
    simpa [B] using boxOuterMeasure_toSet d V
  have hB_top : boxOuterMeasure (d + 1) B ≠ ⊤ := by
    rw [hBouter]
    exact ENNReal.ofReal_ne_top
  have hSB_top : sInf SB ≠ ⊤ := by
    simpa [hBeq] using hB_top
  have hBfinite : ∃ s ∈ SB, s ≠ ⊤ :=
    BoxOuterMeasure.exists_ne_top_of_sInf_ne_top SB hSB_top
  have hSA_top : sInf SA ≠ ⊤ := by
    rw [← hAeq, hAzero]
    simp
  have hAfinite : ∃ r ∈ SA, r ≠ ⊤ :=
    BoxOuterMeasure.exists_ne_top_of_sInf_ne_top SA hSA_top
  have hBound : boxOuterMeasure (n + (d + 1))
      ((Fin.appendEquiv n (d + 1) : (Fin n → ℝ) × (Fin (d + 1) → ℝ) ≃
          (Fin (n + (d + 1)) → ℝ)).symm ⁻¹' (A ×ˢ B)) ≤
        sInf SA * sInf SB :=
    BoxOuterMeasure.le_sInf_mul_sInf hRect hAfinite hBfinite
  have hSAzero : sInf SA = 0 := by
    simpa [hAeq] using hAzero
  have hLeZero : boxOuterMeasure (n + (d + 1))
      ((Fin.appendEquiv n (d + 1) : (Fin n → ℝ) × (Fin (d + 1) → ℝ) ≃
          (Fin (n + (d + 1)) → ℝ)).symm ⁻¹' (A ×ˢ B)) ≤ 0 := by
    calc
      boxOuterMeasure (n + (d + 1))
          ((Fin.appendEquiv n (d + 1) : (Fin n → ℝ) × (Fin (d + 1) → ℝ) ≃
              (Fin (n + (d + 1)) → ℝ)).symm ⁻¹' (A ×ˢ B))
          ≤ sInf SA * sInf SB := hBound
      _ = 0 * sInf SB := by rw [hSAzero]
      _ = 0 := by simp
  have hZeroLe : 0 ≤ boxOuterMeasure (n + (d + 1))
      ((Fin.appendEquiv n (d + 1) : (Fin n → ℝ) × (Fin (d + 1) → ℝ) ≃
          (Fin (n + (d + 1)) → ℝ)).symm ⁻¹' (A ×ˢ B)) := by
    exact bot_le
  have hEq : boxOuterMeasure (n + (d + 1))
      ((Fin.appendEquiv n (d + 1) : (Fin n → ℝ) × (Fin (d + 1) → ℝ) ≃
          (Fin (n + (d + 1)) → ℝ)).symm ⁻¹' (A ×ˢ B)) = 0 :=
    le_antisymm hLeZero hZeroLe
  simpa [B] using hEq

/-- If the right factor has zero box outer measure, then the product
set has zero box outer measure. -/
lemma boxOuterMeasure_prod_eq_zero_of_right
    (n m : ℕ) (A : Set (Fin n → ℝ)) (B : Set (Fin m → ℝ))
    (hBzero : boxOuterMeasure m B = 0) :
    boxOuterMeasure (n + m)
      ((Fin.appendEquiv n m : (Fin n → ℝ) × (Fin m → ℝ) ≃ (Fin (n + m) → ℝ)).symm ⁻¹'
        (A ×ˢ B)) = 0 := by
  cases n with
  | zero =>
      have hSubset :
          ((Fin.appendEquiv 0 m : (Fin 0 → ℝ) × (Fin m → ℝ) ≃ (Fin (0 + m) → ℝ)).symm ⁻¹'
            (A ×ˢ B)) ⊆
            ((Fin.appendEquiv 0 m : (Fin 0 → ℝ) × (Fin m → ℝ) ≃ (Fin (0 + m) → ℝ)).symm ⁻¹'
              ((Set.univ : Set (Fin 0 → ℝ)) ×ˢ B)) := by
        intro x hx
        exact ⟨by simp, hx.2⟩
      have hMono :
          boxOuterMeasure (0 + m)
            ((Fin.appendEquiv 0 m : (Fin 0 → ℝ) × (Fin m → ℝ) ≃ (Fin (0 + m) → ℝ)).symm ⁻¹'
              (A ×ˢ B)) ≤
            boxOuterMeasure (0 + m)
              ((Fin.appendEquiv 0 m : (Fin 0 → ℝ) × (Fin m → ℝ) ≃ (Fin (0 + m) → ℝ)).symm ⁻¹'
                ((Set.univ : Set (Fin 0 → ℝ)) ×ˢ B)) :=
        (boxOuterMeasure (0 + m)).mono hSubset
      have hLeZero : boxOuterMeasure (0 + m)
          ((Fin.appendEquiv 0 m : (Fin 0 → ℝ) × (Fin m → ℝ) ≃ (Fin (0 + m) → ℝ)).symm ⁻¹'
            (A ×ˢ B)) ≤ 0 := by
        calc
          boxOuterMeasure (0 + m)
              ((Fin.appendEquiv 0 m : (Fin 0 → ℝ) × (Fin m → ℝ) ≃ (Fin (0 + m) → ℝ)).symm ⁻¹'
                (A ×ˢ B))
              ≤ boxOuterMeasure (0 + m)
                  ((Fin.appendEquiv 0 m :
                      (Fin 0 → ℝ) × (Fin m → ℝ) ≃ (Fin (0 + m) → ℝ)).symm ⁻¹'
                    ((Set.univ : Set (Fin 0 → ℝ)) ×ˢ B)) := hMono
          _ = boxOuterMeasure m B :=
            BoxOuterMeasure.zero_left_preimage_univ_prod m B
          _ = 0 := hBzero
      have hZeroLe : 0 ≤ boxOuterMeasure (0 + m)
          ((Fin.appendEquiv 0 m : (Fin 0 → ℝ) × (Fin m → ℝ) ≃ (Fin (0 + m) → ℝ)).symm ⁻¹'
            (A ×ˢ B)) := by
        exact bot_le
      have hEq : boxOuterMeasure (0 + m)
          ((Fin.appendEquiv 0 m : (Fin 0 → ℝ) × (Fin m → ℝ) ≃ (Fin (0 + m) → ℝ)).symm ⁻¹'
            (A ×ˢ B)) = 0 :=
        le_antisymm hLeZero hZeroLe
      simpa [Nat.zero_add] using hEq
  | succ d =>
      let S : ℕ → Set (Fin (d + 1) → ℝ) :=
        fun k => (OpenBox.standard d k).toSet
      have hCoverUniv :
          (Set.univ : Set (Fin (d + 1) → ℝ)) ⊆ ⋃ k : ℕ, S k := by
        simpa [S] using OpenBox.iUnion_standard d
      have hCoverA : A ⊆ ⋃ k : ℕ, S k := by
        intro x hxA
        have hxUniv : x ∈ (Set.univ : Set (Fin (d + 1) → ℝ)) := by
          simp
        exact hCoverUniv hxUniv
      have hSlices : ∀ k : ℕ,
          boxOuterMeasure ((d + 1) + m)
            ((Fin.appendEquiv (d + 1) m : (Fin (d + 1) → ℝ) × (Fin m → ℝ) ≃
                (Fin ((d + 1) + m) → ℝ)).symm ⁻¹' (S k ×ˢ B)) = 0 := by
        intro k
        simpa [S] using
          BoxOuterMeasure.box_prod_eq_zero_of_right
            d m (OpenBox.standard d k) B hBzero
      simpa using
        BoxOuterMeasure.prod_eq_zero_of_left_cover
          (n := d + 1) (m := m) (A := A) (B := B) (S := S) hCoverA hSlices

/-- If the left factor has zero box outer measure, then the product
set has zero box outer measure. -/
lemma boxOuterMeasure_prod_eq_zero_of_left
    (n m : ℕ) (A : Set (Fin n → ℝ)) (B : Set (Fin m → ℝ))
    (hAzero : boxOuterMeasure n A = 0) :
    boxOuterMeasure (n + m)
      ((Fin.appendEquiv n m : (Fin n → ℝ) × (Fin m → ℝ) ≃ (Fin (n + m) → ℝ)).symm ⁻¹'
        (A ×ˢ B)) = 0 := by
  cases m with
  | zero =>
      have hSubset :
          ((Fin.appendEquiv n 0 : (Fin n → ℝ) × (Fin 0 → ℝ) ≃ (Fin (n + 0) → ℝ)).symm ⁻¹'
            (A ×ˢ B)) ⊆
            ((Fin.appendEquiv n 0 : (Fin n → ℝ) × (Fin 0 → ℝ) ≃ (Fin (n + 0) → ℝ)).symm ⁻¹'
              (A ×ˢ (Set.univ : Set (Fin 0 → ℝ)))) := by
        intro x hx
        exact ⟨hx.1, by simp⟩
      have hMono :
          boxOuterMeasure (n + 0)
            ((Fin.appendEquiv n 0 : (Fin n → ℝ) × (Fin 0 → ℝ) ≃ (Fin (n + 0) → ℝ)).symm ⁻¹'
              (A ×ˢ B)) ≤
            boxOuterMeasure (n + 0)
              ((Fin.appendEquiv n 0 : (Fin n → ℝ) × (Fin 0 → ℝ) ≃ (Fin (n + 0) → ℝ)).symm ⁻¹'
                (A ×ˢ (Set.univ : Set (Fin 0 → ℝ)))) :=
        (boxOuterMeasure (n + 0)).mono hSubset
      have hLeZero : boxOuterMeasure (n + 0)
          ((Fin.appendEquiv n 0 : (Fin n → ℝ) × (Fin 0 → ℝ) ≃ (Fin (n + 0) → ℝ)).symm ⁻¹'
            (A ×ˢ B)) ≤ 0 := by
        calc
          boxOuterMeasure (n + 0)
              ((Fin.appendEquiv n 0 : (Fin n → ℝ) × (Fin 0 → ℝ) ≃ (Fin (n + 0) → ℝ)).symm ⁻¹'
                (A ×ˢ B))
              ≤ boxOuterMeasure (n + 0)
                  ((Fin.appendEquiv n 0 :
                      (Fin n → ℝ) × (Fin 0 → ℝ) ≃ (Fin (n + 0) → ℝ)).symm ⁻¹'
                    (A ×ˢ (Set.univ : Set (Fin 0 → ℝ)))) := hMono
          _ = boxOuterMeasure n A :=
            BoxOuterMeasure.zero_right_preimage_prod_univ n A
          _ = 0 := hAzero
      have hZeroLe : 0 ≤ boxOuterMeasure (n + 0)
          ((Fin.appendEquiv n 0 : (Fin n → ℝ) × (Fin 0 → ℝ) ≃ (Fin (n + 0) → ℝ)).symm ⁻¹'
            (A ×ˢ B)) := by
        exact bot_le
      have hEq : boxOuterMeasure (n + 0)
          ((Fin.appendEquiv n 0 : (Fin n → ℝ) × (Fin 0 → ℝ) ≃ (Fin (n + 0) → ℝ)).symm ⁻¹'
            (A ×ˢ B)) = 0 :=
        le_antisymm hLeZero hZeroLe
      simpa [Nat.add_zero] using hEq
  | succ d =>
      let T : ℕ → Set (Fin (d + 1) → ℝ) :=
        fun k => (OpenBox.standard d k).toSet
      have hCoverUniv :
          (Set.univ : Set (Fin (d + 1) → ℝ)) ⊆ ⋃ k : ℕ, T k := by
        simpa [T] using OpenBox.iUnion_standard d
      have hCoverB : B ⊆ ⋃ k : ℕ, T k := by
        intro y hyB
        have hyUniv : y ∈ (Set.univ : Set (Fin (d + 1) → ℝ)) := by
          simp
        exact hCoverUniv hyUniv
      have hSlices : ∀ k : ℕ,
          boxOuterMeasure (n + (d + 1))
            ((Fin.appendEquiv n (d + 1) : (Fin n → ℝ) × (Fin (d + 1) → ℝ) ≃
                (Fin (n + (d + 1)) → ℝ)).symm ⁻¹' (A ×ˢ T k)) = 0 := by
        intro k
        simpa [T] using
          BoxOuterMeasure.prod_box_eq_zero_of_left
            n d A (OpenBox.standard d k) hAzero
      simpa using
        BoxOuterMeasure.prod_eq_zero_of_right_cover
          (n := n) (m := d + 1) (A := A) (B := B) (T := T) hCoverB hSlices

/-- For two factors of finite box outer measure, bounds by pairwise products of cover costs
yield a bound by the product of the outer measures. -/
private lemma BoxOuterMeasure.le_mul_of_ne_top
    {a : ENNReal} {n m : ℕ} {A : Set (Fin n → ℝ)} {B : Set (Fin m → ℝ)}
    {SA SB : Set ENNReal}
    (hAeq : boxOuterMeasure n A = sInf SA)
    (hBeq : boxOuterMeasure m B = sInf SB)
    (hRect : ∀ r ∈ SA, ∀ s ∈ SB, a ≤ r * s)
    (hA_top : boxOuterMeasure n A ≠ ⊤)
    (hB_top : boxOuterMeasure m B ≠ ⊤) :
    a ≤ boxOuterMeasure n A * boxOuterMeasure m B := by
  have hSA_top : sInf SA ≠ ⊤ := by
    simpa [hAeq] using hA_top
  have hSB_top : sInf SB ≠ ⊤ := by
    simpa [hBeq] using hB_top
  have hAfinite : ∃ r ∈ SA, r ≠ ⊤ :=
    BoxOuterMeasure.exists_ne_top_of_sInf_ne_top SA hSA_top
  have hBfinite : ∃ s ∈ SB, s ≠ ⊤ :=
    BoxOuterMeasure.exists_ne_top_of_sInf_ne_top SB hSB_top
  have hBound : a ≤ sInf SA * sInf SB :=
    BoxOuterMeasure.le_sInf_mul_sInf hRect hAfinite hBfinite
  simpa [hAeq, hBeq] using hBound

/-- The box outer measure of a Cartesian product, viewed in concatenated coordinates, is at most
the product of the two factor outer measures. The bound includes dimension zero and uses
the extended nonnegative real convention `0 * ⊤ = ⊤ * 0 = 0`. -/
theorem boxOuterMeasure_prod_le
    (n m : ℕ) (A : Set (Fin n → ℝ)) (B : Set (Fin m → ℝ)) :
    boxOuterMeasure (n + m)
        ((Fin.appendEquiv n m : (Fin n → ℝ) × (Fin m → ℝ) ≃ (Fin (n + m) → ℝ)).symm ⁻¹'
          (A ×ˢ B)) ≤
      boxOuterMeasure n A * boxOuterMeasure m B := by
  let SA : Set ENNReal :=
    {r : ENNReal | ∃ S : ℕ → Set (Fin n → ℝ), A ⊆ ⋃ i : ℕ, S i ∧
      r = ∑' i : ℕ, boxOuterMeasureCoverCost n (S i)}
  let SB : Set ENNReal :=
    {r : ENNReal | ∃ T : ℕ → Set (Fin m → ℝ), B ⊆ ⋃ j : ℕ, T j ∧
      r = ∑' j : ℕ, boxOuterMeasureCoverCost m (T j)}
  have hAeq : boxOuterMeasure n A = sInf SA := by
    calc
      boxOuterMeasure n A
          = ⨅ S : ℕ → Set (Fin n → ℝ), ⨅ (_ : A ⊆ ⋃ i : ℕ, S i),
              ∑' i : ℕ, boxOuterMeasureCoverCost n (S i) := by
            simpa using boxOuterMeasure_apply n A
      _ = sInf SA := by
            simpa [SA] using
              (BoxOuterMeasure.sInf_set_cover_cost_eq_iInf (d := n) (Ω := A)).symm
  have hBeq : boxOuterMeasure m B = sInf SB := by
    calc
      boxOuterMeasure m B
          = ⨅ T : ℕ → Set (Fin m → ℝ), ⨅ (_ : B ⊆ ⋃ j : ℕ, T j),
              ∑' j : ℕ, boxOuterMeasureCoverCost m (T j) := by
            simpa using boxOuterMeasure_apply m B
      _ = sInf SB := by
            simpa [SB] using
              (BoxOuterMeasure.sInf_set_cover_cost_eq_iInf (d := m) (Ω := B)).symm
  have hRect :
      ∀ r ∈ SA, ∀ s ∈ SB,
        boxOuterMeasure (n + m)
          ((Fin.appendEquiv n m : (Fin n → ℝ) × (Fin m → ℝ) ≃ (Fin (n + m) → ℝ)).symm ⁻¹'
            (A ×ˢ B)) ≤ r * s := by
    intro r hr s hs
    rcases hr with ⟨S, hS, hrEq⟩
    rcases hs with ⟨T, hT, hsEq⟩
    rw [hrEq, hsEq]
    exact BoxOuterMeasure.le_of_set_covers (A := A) (B := B) (S := S) (T := T) hS hT
  by_cases hAzero : boxOuterMeasure n A = 0
  · have hLeftZero :
        boxOuterMeasure (n + m)
          ((Fin.appendEquiv n m : (Fin n → ℝ) × (Fin m → ℝ) ≃ (Fin (n + m) → ℝ)).symm ⁻¹'
            (A ×ˢ B)) = 0 :=
      boxOuterMeasure_prod_eq_zero_of_left n m A B hAzero
    rw [hAzero, zero_mul]
    exact hLeftZero.le
  · by_cases hBzero : boxOuterMeasure m B = 0
    · have hRightZero :
          boxOuterMeasure (n + m)
            ((Fin.appendEquiv n m : (Fin n → ℝ) × (Fin m → ℝ) ≃ (Fin (n + m) → ℝ)).symm ⁻¹'
              (A ×ˢ B)) = 0 :=
        boxOuterMeasure_prod_eq_zero_of_right n m A B hBzero
      rw [hBzero, mul_zero]
      exact hRightZero.le
    · by_cases hAtop : boxOuterMeasure n A = ⊤
      · rw [hAtop, ENNReal.top_mul hBzero]
        exact le_top
      · by_cases hBtop : boxOuterMeasure m B = ⊤
        · rw [hBtop, ENNReal.mul_top hAzero]
          exact le_top
        · exact BoxOuterMeasure.le_mul_of_ne_top
            (hAeq := hAeq) (hBeq := hBeq) (hRect := hRect) hAtop hBtop
