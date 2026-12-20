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
public import Mathlib.Tactic.Continuity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Box outer measure of coordinate intervals

In positive dimension, the box outer measure of a closed coordinate box with
coordinatewise ordered endpoints is the product of its side lengths. The upper bound
comes from open boxes obtained by thickening each side. The same formula holds for the
open interval in the pointwise partial order, which differs from imposing strict
inequalities in every coordinate. In dimension zero this open interval is empty, while
the empty product is one.
-/

@[expose] public section

open scoped BigOperators

/-- Thickening each side of a closed coordinate box by `ε > 0` bounds its box outer measure by the
product of the thickened side lengths. -/
lemma boxOuterMeasure_Icc_le_thickened
    {d : ℕ} (a b : Fin (d + 1) → ℝ) (h : ∀ i, a i ≤ b i)
    {ε : ℝ} (hε : 0 < ε) :
    boxOuterMeasure (d + 1) (Set.Icc a b) ≤
      ENNReal.ofReal (∏ i : Fin (d + 1), ((b i - a i) + 2 * ε)) := by
  have hLowerUpper : ∀ i : Fin (d + 1), a i - ε ≤ b i + ε := by
    intro i
    linarith [h i, hε]
  let EpsBox : OpenBox (d + 1) := {
    lower := fun i => a i - ε
    upper := fun i => b i + ε
    lower_le_upper := hLowerUpper
  }
  let Z : OpenBox (d + 1) := OpenBox.zero d
  let C : ℕ → OpenBox (d + 1) := fun j => if j = 0 then EpsBox else Z
  have hcoverC : IsCoveredByBoxes (Set.Icc a b) C := by
    intro x hx
    refine Set.mem_iUnion.mpr ?_
    refine ⟨0, ?_⟩
    have hxInEps : x ∈ EpsBox.toSet := by
      intro i
      have hleft : a i ≤ x i := hx.1 i
      have hright : x i ≤ b i := hx.2 i
      have hltLeft : a i - ε < x i := by
        linarith [hleft, hε]
      have hltRight : x i < b i + ε := by
        linarith [hright, hε]
      exact ⟨hltLeft, hltRight⟩
    simpa [C] using hxInEps
  have hEpsVolume :
      EpsBox.volume = ∏ i : Fin (d + 1), ((b i - a i) + 2 * ε) := by
    unfold OpenBox.volume
    refine Finset.prod_congr rfl ?_
    intro i hi
    ring
  have hsumC :
      (∑' j, ENNReal.ofReal ((C j).volume)) =
        ENNReal.ofReal (∏ i : Fin (d + 1), ((b i - a i) + 2 * ε)) := by
    rw [tsum_eq_single 0]
    · simp [C, Z, hEpsVolume]
    · intro j hj
      simp [C, hj, Z, OpenBox.volume_zero]
  have hCoverCostUpper :
      boxOuterMeasureCoverCost (d + 1) (Set.Icc a b) ≤
        ENNReal.ofReal (∏ i : Fin (d + 1), ((b i - a i) + 2 * ε)) := by
    by_cases hIcc : Set.Icc a b = ∅
    · simp [boxOuterMeasureCoverCost, hIcc]
    · simp only [boxOuterMeasureCoverCost, hIcc]
      refine sInf_le ?_
      exact ⟨C, hcoverC, hsumC.symm⟩
  have hOfLe :
      boxOuterMeasure (d + 1) (Set.Icc a b) ≤
        boxOuterMeasureCoverCost (d + 1) (Set.Icc a b) := by
    simpa [boxOuterMeasure] using
      (MeasureTheory.OuterMeasure.ofFunction_le
        (m := boxOuterMeasureCoverCost (d + 1))
        (m_empty := boxOuterMeasureCoverCost_empty (d + 1))
        (s := Set.Icc a b))
  exact le_trans hOfLe hCoverCostUpper

/-- In successor dimension, the box outer measure of a closed coordinate box with ordered endpoints
is at most the product of its side lengths. -/
lemma boxOuterMeasure_Icc_le_volume
    {d : ℕ} (a b : Fin (d + 1) → ℝ) (h : ∀ i, a i ≤ b i) :
    boxOuterMeasure (d + 1) (Set.Icc a b) ≤
      ENNReal.ofReal (∏ i : Fin (d + 1), (b i - a i)) := by
  refine ENNReal.le_of_forall_pos_le_add ?_
  intro η hη _hfinite
  let f : ℝ → ℝ := fun t => ∏ i : Fin (d + 1), ((b i - a i) + 2 * t)
  have hfCont : Continuous f := by
    continuity
  have hηReal : 0 < (η : ℝ) := by
    exact_mod_cast hη
  have hMetricCont : ∀ ε' > 0, ∃ δ > 0, ∀ x : ℝ, dist x 0 < δ → dist (f x) (f 0) < ε' :=
    Metric.continuousAt_iff.mp hfCont.continuousAt
  rcases hMetricCont (η : ℝ) hηReal with ⟨δ, hδPos, hδClose⟩
  have hHalfPos : 0 < δ / 2 := by
    linarith
  have hHalfLt : dist (δ / 2) 0 < δ := by
    have hDistEq : dist (δ / 2) 0 = δ / 2 := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hHalfPos]
    rw [hDistEq]
    linarith
  have hDistBound : dist (f (δ / 2)) (f 0) < (η : ℝ) := hδClose (δ / 2) hHalfLt
  have hRealLe : f (δ / 2) ≤ f 0 + (η : ℝ) := by
    have hAbsLe : |f (δ / 2) - f 0| < (η : ℝ) := by
      simpa [Real.dist_eq] using hDistBound
    linarith [abs_lt.mp hAbsLe |>.2]
  have hOuterLeThick :
      boxOuterMeasure (d + 1) (Set.Icc a b) ≤ ENNReal.ofReal (f (δ / 2)) := by
    simpa [f] using
      boxOuterMeasure_Icc_le_thickened
        (a := a) (b := b) h (ε := δ / 2) hHalfPos
  have hProdNonneg : 0 ≤ ∏ i : Fin (d + 1), (b i - a i) := by
    refine Finset.prod_nonneg ?_
    intro i hi
    exact sub_nonneg.mpr (h i)
  have hOfRealLe :
      ENNReal.ofReal (f (δ / 2)) ≤
        ENNReal.ofReal (∏ i : Fin (d + 1), (b i - a i)) + η := by
    have hRealLe' :
        f (δ / 2) ≤ (∏ i : Fin (d + 1), (b i - a i)) + (η : ℝ) := by
      simpa [f] using hRealLe
    calc
      ENNReal.ofReal (f (δ / 2))
          ≤ ENNReal.ofReal ((∏ i : Fin (d + 1), (b i - a i)) + (η : ℝ)) :=
            ENNReal.ofReal_le_ofReal hRealLe'
      _ = ENNReal.ofReal (∏ i : Fin (d + 1), (b i - a i)) + η := by
            simpa using
              (ENNReal.ofReal_add hProdNonneg (show 0 ≤ (η : ℝ) by exact η.2))
  exact le_trans hOuterLeThick hOfRealLe

/-- In positive dimension, a closed coordinate box with `a i ≤ b i` has box outer measure equal to
the product of its side lengths. -/
theorem boxOuterMeasure_Icc
    (n : ℕ) (_hn : 0 < n) (a b : Fin n → ℝ) (h : ∀ i, a i ≤ b i) :
    boxOuterMeasure n (Set.Icc a b) = ENNReal.ofReal (∏ i, (b i - a i)) := by
  cases n with
  | zero => exact (Nat.lt_irrefl 0 _hn).elim
  | succ d =>
    exact le_antisymm
      (boxOuterMeasure_Icc_le_volume (a := a) (b := b) h)
      (closedBox_volume_le_boxOuterMeasure (a := a) (b := b) h)

/-- In dimension `0`, every function-order open interval `Set.Ioo a b` is empty. -/
private lemma BoxOuterMeasure.zeroDim_Ioo_eq_empty (a b : Fin 0 → ℝ) :
    (Set.Ioo a b : Set (Fin 0 → ℝ)) = ∅ := by
  ext x
  constructor
  · intro hx
    exact (not_lt_of_subsingleton (a := a) (b := x) hx.1).elim
  · intro hx
    exact False.elim (Set.notMem_empty x hx)

/-- The function-order open interval in dimension zero is empty and has box outer measure zero. -/
lemma boxOuterMeasure_zero_Ioo (a b : Fin 0 → ℝ) :
    (boxOuterMeasure 0) (Set.Ioo a b) = (0 : ENNReal) := by
  simp

/-- In dimension `0`, the right-hand side product equals one. -/
private lemma BoxOuterMeasure.zeroDim_product_eq_one (a b : Fin 0 → ℝ) :
    ENNReal.ofReal (∏ i : Fin 0, (b i - a i)) = (1 : ENNReal) := by
  simp

/-- In dimension `0`, the left side is strictly smaller than the right side in the open-interval
product equality. -/
private lemma BoxOuterMeasure.zeroDim_Ioo_lt_product (a b : Fin 0 → ℝ) :
    (boxOuterMeasure 0) (Set.Ioo a b) < ENNReal.ofReal (∏ i : Fin 0, (b i - a i)) := by
  calc
    (boxOuterMeasure 0) (Set.Ioo a b) = (0 : ENNReal) :=
      boxOuterMeasure_zero_Ioo (a := a) (b := b)
    _ < (1 : ENNReal) := by simp
    _ = ENNReal.ofReal (∏ i : Fin 0, (b i - a i)) :=
      (BoxOuterMeasure.zeroDim_product_eq_one (a := a) (b := b)).symm

/-- In dimension `0`, the right-hand side minus the left-hand side equals `1`, quantitatively
witnessing the gap in the open-interval product formula. -/
private lemma BoxOuterMeasure.zeroDim_product_sub_Ioo_eq_one (a b : Fin 0 → ℝ) :
    ENNReal.ofReal (∏ i : Fin 0, (b i - a i)) -
      (boxOuterMeasure 0) (Set.Ioo a b) = (1 : ENNReal) := by
  calc
    ENNReal.ofReal (∏ i : Fin 0, (b i - a i)) - (boxOuterMeasure 0) (Set.Ioo a b)
        = (1 : ENNReal) - (0 : ENNReal) := by
          rw [BoxOuterMeasure.zeroDim_product_eq_one (a := a) (b := b),
            boxOuterMeasure_zero_Ioo (a := a) (b := b)]
    _ = (1 : ENNReal) := by simp

/-- In dimension `0`, the right-hand side product is nonzero. -/
private lemma BoxOuterMeasure.zeroDim_product_ne_zero (a b : Fin 0 → ℝ) :
    ENNReal.ofReal (∏ i : Fin 0, (b i - a i)) ≠ (0 : ENNReal) := by
  rw [BoxOuterMeasure.zeroDim_product_eq_one (a := a) (b := b)]
  exact one_ne_zero

/-- In dimension `0`, the open-interval product equality is equivalent to the right-hand side being
`0`. -/
private lemma BoxOuterMeasure.zeroDim_Ioo_eq_product_iff_product_eq_zero (a b : Fin 0 → ℝ) :
    ((boxOuterMeasure 0) (Set.Ioo a b) = ENNReal.ofReal (∏ i : Fin 0, (b i - a i))) ↔
      (ENNReal.ofReal (∏ i : Fin 0, (b i - a i)) = (0 : ENNReal)) := by
  constructor
  · intro hEq
    calc
      ENNReal.ofReal (∏ i : Fin 0, (b i - a i))
          = (boxOuterMeasure 0) (Set.Ioo a b) := hEq.symm
      _ = 0 := boxOuterMeasure_zero_Ioo (a := a) (b := b)
  · intro hRhsZero
    calc
      (boxOuterMeasure 0) (Set.Ioo a b) = 0 :=
        boxOuterMeasure_zero_Ioo (a := a) (b := b)
      _ = ENNReal.ofReal (∏ i : Fin 0, (b i - a i)) := hRhsZero.symm

/-- In dimension zero, the function-order open interval has outer measure zero, whereas the empty
product of side lengths is one. -/
lemma boxOuterMeasure_zero_Ioo_ne_volume (a b : Fin 0 → ℝ) :
    (boxOuterMeasure 0) (Set.Ioo a b) ≠ ENNReal.ofReal (∏ i : Fin 0, (b i - a i)) := by
  exact ne_of_lt (BoxOuterMeasure.zeroDim_Ioo_lt_product (a := a) (b := b))

/-- There is an explicit zero-dimensional pair `(a, b)` satisfying the order hypothesis while
refuting the function-order open-interval equality. -/
private lemma BoxOuterMeasure.zeroDim_Ioo_counterexample :
    ∃ a b : Fin 0 → ℝ,
      (∀ i : Fin 0, a i ≤ b i) ∧
      ((boxOuterMeasure 0) (Set.Ioo a b) ≠ ENNReal.ofReal (∏ i : Fin 0, (b i - a i))) := by
  let a : Fin 0 → ℝ := fun i => Fin.elim0 i
  let b : Fin 0 → ℝ := fun i => Fin.elim0 i
  refine ⟨a, b, ?_⟩
  constructor
  · intro i
    exact Fin.elim0 i
  · exact boxOuterMeasure_zero_Ioo_ne_volume (a := a) (b := b)

/-- Any claimed zero-dimensional function-order open-interval equality yields a contradiction in
the box-cover normalization. -/
private lemma BoxOuterMeasure.zeroDim_Ioo_eq_product_implies_false
    (a b : Fin 0 → ℝ)
    (hEq : (boxOuterMeasure 0) (Set.Ioo a b) = ENNReal.ofReal (∏ i : Fin 0, (b i - a i))) :
    False := by
  exact (boxOuterMeasure_zero_Ioo_ne_volume (a := a) (b := b)) hEq

/-- In dimension `0`, the hypothesis `a i ≤ b i` is vacuous. -/
private lemma BoxOuterMeasure.zeroDim_le (a b : Fin 0 → ℝ) :
    ∀ i : Fin 0, a i ≤ b i := by
  intro i
  exact Fin.elim0 i

/-- In dimension `0`, the coordinatewise order hypothesis is equivalent to `True`. -/
private lemma BoxOuterMeasure.zeroDim_le_iff_true (a b : Fin 0 → ℝ) :
    (∀ i : Fin 0, a i ≤ b i) ↔ True := by
  constructor
  · intro _
    trivial
  · intro _
    exact BoxOuterMeasure.zeroDim_le (a := a) (b := b)

/-- In dimension `0`, a formula claiming the function-order open-interval equality for every pair
`(a, b)` is inconsistent with the box-cover construction. -/
private lemma BoxOuterMeasure.zeroDim_not_forall_Ioo_eq_product :
    ¬ (∀ a b : Fin 0 → ℝ, (∀ i : Fin 0, a i ≤ b i) →
      (boxOuterMeasure 0 (Set.Ioo a b) = ENNReal.ofReal (∏ i : Fin 0, (b i - a i)))) := by
  intro hAll
  rcases BoxOuterMeasure.zeroDim_Ioo_counterexample with ⟨a, b, hLe, hNe⟩
  exact hNe (hAll a b hLe)

/-- Any fully quantified function-order open-interval formula forces `(0 : ENNReal) = 1` by
specializing to dimension `0`. -/
private lemma BoxOuterMeasure.forall_Ioo_eq_product_implies_zero_eq_one
    (hAll : ∀ n (a b : Fin n → ℝ), (∀ i, a i ≤ b i) →
      boxOuterMeasure n (Set.Ioo a b) = ENNReal.ofReal (∏ i, (b i - a i))) :
    (0 : ENNReal) = 1 := by
  let a : Fin 0 → ℝ := fun i => Fin.elim0 i
  let b : Fin 0 → ℝ := fun i => Fin.elim0 i
  have hEqZero :
      (boxOuterMeasure 0) (Set.Ioo a b) =
        ENNReal.ofReal (∏ i : Fin 0, (b i - a i)) :=
    hAll 0 a b (BoxOuterMeasure.zeroDim_le (a := a) (b := b))
  calc
    (0 : ENNReal) = (boxOuterMeasure 0) (Set.Ioo a b) :=
      (boxOuterMeasure_zero_Ioo (a := a) (b := b)).symm
    _ = ENNReal.ofReal (∏ i : Fin 0, (b i - a i)) := hEqZero
    _ = 1 := BoxOuterMeasure.zeroDim_product_eq_one (a := a) (b := b)

/-- The fully quantified function-order open-interval formula is impossible in the box-cover
construction because the `n = 0` instance contradicts `0 ≠ 1`. -/
private lemma BoxOuterMeasure.not_forall_Ioo_eq_product :
    ¬ (∀ n (a b : Fin n → ℝ), (∀ i, a i ≤ b i) →
      boxOuterMeasure n (Set.Ioo a b) = ENNReal.ofReal (∏ i, (b i - a i))) := by
  intro hAll
  exact BoxOuterMeasure.zeroDim_not_forall_Ioo_eq_product (fun a b hab => hAll 0 a b hab)

/-- In positive dimension, the self-difference product vanishes. -/
private lemma BoxOuterMeasure.product_self_sub_eq_zero
    {n : ℕ} (hn : 0 < n) (a : Fin n → ℝ) :
    ENNReal.ofReal (∏ i, (a i - a i)) = 0 := by
  cases n with
  | zero => exact (Nat.lt_irrefl 0 hn).elim
  | succ d => simp

/-- In positive dimension, every singleton has box outer measure zero. -/
lemma boxOuterMeasure_singleton
    {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) :
    boxOuterMeasure n ({x} : Set (Fin n → ℝ)) = 0 := by
  have hIcc : ({x} : Set (Fin n → ℝ)) = Set.Icc x x := by
    simpa using (Set.Icc_self x).symm
  calc
    boxOuterMeasure n ({x} : Set (Fin n → ℝ))
        = boxOuterMeasure n (Set.Icc x x) := by rw [hIcc]
    _ = ENNReal.ofReal (∏ i, (x i - x i)) := by
      exact boxOuterMeasure_Icc n hn x x (fun i => le_rfl)
    _ = 0 := BoxOuterMeasure.product_self_sub_eq_zero hn x

/-- In positive dimension, removing the two endpoints `a` and `b` costs zero outer measure. -/
private lemma BoxOuterMeasure.endpoints_measure_zero
    {n : ℕ} (hn : 0 < n) (a b : Fin n → ℝ) :
    boxOuterMeasure n (({a} : Set (Fin n → ℝ)) ∪ ({b} : Set (Fin n → ℝ))) = 0 := by
  have hA : boxOuterMeasure n ({a} : Set (Fin n → ℝ)) = 0 :=
    boxOuterMeasure_singleton hn a
  have hB : boxOuterMeasure n ({b} : Set (Fin n → ℝ)) = 0 :=
    boxOuterMeasure_singleton hn b
  have hUnionLe :
      boxOuterMeasure n (({a} : Set (Fin n → ℝ)) ∪ ({b} : Set (Fin n → ℝ))) ≤
        boxOuterMeasure n ({a} : Set (Fin n → ℝ)) +
          boxOuterMeasure n ({b} : Set (Fin n → ℝ)) :=
    MeasureTheory.measure_union_le (μ := boxOuterMeasure n)
      ({a} : Set (Fin n → ℝ)) ({b} : Set (Fin n → ℝ))
  have hUnionLeZero :
      boxOuterMeasure n (({a} : Set (Fin n → ℝ)) ∪ ({b} : Set (Fin n → ℝ))) ≤ 0 := by
    simpa [hA, hB] using hUnionLe
  exact le_antisymm hUnionLeZero bot_le

/-- Every point of `Set.Icc a b` is either in `Set.Ioo a b` or is one of the two endpoints. -/
private lemma BoxOuterMeasure.Icc_subset_Ioo_union_endpoints
    {n : ℕ} (a b : Fin n → ℝ) :
    Set.Icc a b ⊆ Set.Ioo a b ∪ (({a} : Set (Fin n → ℝ)) ∪ ({b} : Set (Fin n → ℝ))) := by
  intro x hxIcc
  by_cases hxEnds : x ∈ (({a} : Set (Fin n → ℝ)) ∪ ({b} : Set (Fin n → ℝ)))
  · exact Or.inr hxEnds
  · have hax : a ≤ x := hxIcc.1
    have hxb : x ≤ b := hxIcc.2
    have hx_ne_a : x ≠ a := by
      intro hxa
      exact hxEnds (Or.inl hxa)
    have hx_ne_b : x ≠ b := by
      intro hxbEq
      exact hxEnds (Or.inr hxbEq)
    have ha_ne_x : a ≠ x := by
      simpa [eq_comm] using hx_ne_a
    have hax_lt : a < x := lt_of_le_of_ne hax ha_ne_x
    have hxb_lt : x < b := lt_of_le_of_ne hxb hx_ne_b
    exact Or.inl ⟨hax_lt, hxb_lt⟩

/-- Monotonicity gives the easy inequality `boxOuterMeasure n (Set.Ioo a b) ≤ boxOuterMeasure n
(Set.Icc a b)`. -/
private lemma BoxOuterMeasure.Ioo_measure_le_Icc
    {n : ℕ} (a b : Fin n → ℝ) :
    boxOuterMeasure n (Set.Ioo a b) ≤ boxOuterMeasure n (Set.Icc a b) := by
  exact (boxOuterMeasure n).mono Set.Ioo_subset_Icc_self

/-- In positive dimension, function-order open and closed intervals have the same box outer
measure: they differ by at most their two endpoints. -/
lemma boxOuterMeasure_Ioo_eq_Icc
    {n : ℕ} (hn : 0 < n) (a b : Fin n → ℝ) :
    boxOuterMeasure n (Set.Ioo a b) = boxOuterMeasure n (Set.Icc a b) := by
  let E : Set (Fin n → ℝ) := ({a} : Set (Fin n → ℝ)) ∪ ({b} : Set (Fin n → ℝ))
  have hIooLeIcc :
      boxOuterMeasure n (Set.Ioo a b) ≤ boxOuterMeasure n (Set.Icc a b) :=
    BoxOuterMeasure.Ioo_measure_le_Icc (a := a) (b := b)
  have hIccSubset :
      Set.Icc a b ⊆ Set.Ioo a b ∪ E := by
    intro x hx
    have hx' :=
      BoxOuterMeasure.Icc_subset_Ioo_union_endpoints (a := a) (b := b) hx
    simpa [E] using hx'
  have hIccLeUnion :
      boxOuterMeasure n (Set.Icc a b) ≤
        boxOuterMeasure n (Set.Ioo a b ∪ E) :=
    (boxOuterMeasure n).mono hIccSubset
  have hUnionLe :
      boxOuterMeasure n (Set.Ioo a b ∪ E) ≤
        boxOuterMeasure n (Set.Ioo a b) + boxOuterMeasure n E :=
    MeasureTheory.measure_union_le (μ := boxOuterMeasure n) (Set.Ioo a b) E
  have hEZero : boxOuterMeasure n E = 0 := by
    simpa [E] using
      BoxOuterMeasure.endpoints_measure_zero (hn := hn) (a := a) (b := b)
  have hIccLeIoo :
      boxOuterMeasure n (Set.Icc a b) ≤ boxOuterMeasure n (Set.Ioo a b) := by
    calc
      boxOuterMeasure n (Set.Icc a b)
          ≤ boxOuterMeasure n (Set.Ioo a b ∪ E) :=
            hIccLeUnion
      _ ≤ boxOuterMeasure n (Set.Ioo a b) + boxOuterMeasure n E := hUnionLe
      _ = boxOuterMeasure n (Set.Ioo a b) := by simp [hEZero]
  exact le_antisymm hIooLeIcc hIccLeIoo

/-- The function-order open-interval outer-measure formula holds in positive dimension. -/
private lemma BoxOuterMeasure.Ioo_eq_product
    {n : ℕ} (hn : 0 < n) (a b : Fin n → ℝ) (h : ∀ i, a i ≤ b i) :
    boxOuterMeasure n (Set.Ioo a b) = ENNReal.ofReal (∏ i, (b i - a i)) := by
  calc
    boxOuterMeasure n (Set.Ioo a b) = boxOuterMeasure n (Set.Icc a b) :=
      boxOuterMeasure_Ioo_eq_Icc (hn := hn) (a := a) (b := b)
    _ = ENNReal.ofReal (∏ i, (b i - a i)) := boxOuterMeasure_Icc n hn a b h

/-- In dimension `0`, the function-order open-interval equality is equivalent to the impossible
equality `0 = 1` in `ENNReal`. -/
private lemma BoxOuterMeasure.zeroDim_Ioo_eq_product_iff_zero_eq_one (a b : Fin 0 → ℝ) :
    ((boxOuterMeasure 0) (Set.Ioo a b) = ENNReal.ofReal (∏ i : Fin 0, (b i - a i))) ↔
      ((0 : ENNReal) = 1) := by
  constructor
  · intro hEq
    calc
      (0 : ENNReal) = (boxOuterMeasure 0) (Set.Ioo a b) :=
        (boxOuterMeasure_zero_Ioo (a := a) (b := b)).symm
      _ = ENNReal.ofReal (∏ i : Fin 0, (b i - a i)) := hEq
      _ = 1 := BoxOuterMeasure.zeroDim_product_eq_one (a := a) (b := b)
  · intro hZeroOne
    calc
      (boxOuterMeasure 0) (Set.Ioo a b) = 0 :=
        boxOuterMeasure_zero_Ioo (a := a) (b := b)
      _ = 1 := hZeroOne
      _ = ENNReal.ofReal (∏ i : Fin 0, (b i - a i)) :=
        (BoxOuterMeasure.zeroDim_product_eq_one (a := a) (b := b)).symm

/-- In dimension `0`, the function-order open-interval equality is equivalent to `False`. -/
private lemma BoxOuterMeasure.zeroDim_Ioo_eq_product_iff_false (a b : Fin 0 → ℝ) :
    ((boxOuterMeasure 0) (Set.Ioo a b) = ENNReal.ofReal (∏ i : Fin 0, (b i - a i))) ↔ False := by
  constructor
  · intro hEq
    have hZeroOne : (0 : ENNReal) = 1 := by
      exact (BoxOuterMeasure.zeroDim_Ioo_eq_product_iff_zero_eq_one (a := a) (b := b)).mp hEq
    exact zero_ne_one hZeroOne
  · intro hFalse
    exact False.elim hFalse

/-- In dimension `0`, any proof of the open-interval product equality forces the contradictory
identity `0 = 1` in `ENNReal`. -/
private lemma BoxOuterMeasure.zeroDim_Ioo_eq_product_implies_zero_eq_one (a b : Fin 0 → ℝ)
    (hEq : (boxOuterMeasure 0) (Set.Ioo a b) = ENNReal.ofReal (∏ i : Fin 0, (b i - a i))) :
    (0 : ENNReal) = 1 := by
  exact (BoxOuterMeasure.zeroDim_Ioo_eq_product_iff_zero_eq_one (a := a) (b := b)).mp hEq

/-- In dimension `0`, any proof of the open-interval product equality forces the quantitative gap
`rhs - lhs` to be simultaneously `0` and `1`, hence impossible. -/
private lemma BoxOuterMeasure.zeroDim_Ioo_eq_product_implies_false_via_sub
    (a b : Fin 0 → ℝ)
    (hEq : (boxOuterMeasure 0) (Set.Ioo a b) = ENNReal.ofReal (∏ i : Fin 0, (b i - a i))) :
    False := by
  have hSubZero :
      ENNReal.ofReal (∏ i : Fin 0, (b i - a i)) - (boxOuterMeasure 0) (Set.Ioo a b) = 0 := by
    rw [← hEq, tsub_self]
  have hSubOne :
      ENNReal.ofReal (∏ i : Fin 0, (b i - a i)) - (boxOuterMeasure 0) (Set.Ioo a b) = 1 :=
    BoxOuterMeasure.zeroDim_product_sub_Ioo_eq_one (a := a) (b := b)
  have hZeroEqOne : (0 : ENNReal) = 1 := by
    calc
      (0 : ENNReal) = ENNReal.ofReal (∏ i : Fin 0, (b i - a i)) - (boxOuterMeasure 0) (Set.Ioo a b) :=
        hSubZero.symm
      _ = 1 := hSubOne
  exact zero_ne_one hZeroEqOne

/-- In dimension `0`, the open-interval product equality is refutable. -/
private lemma BoxOuterMeasure.zeroDim_not_Ioo_eq_product (a b : Fin 0 → ℝ) :
    ¬ ((boxOuterMeasure 0) (Set.Ioo a b) = ENNReal.ofReal (∏ i : Fin 0, (b i - a i))) := by
  intro hEq
  have hRhsZero :
      ENNReal.ofReal (∏ i : Fin 0, (b i - a i)) = (0 : ENNReal) :=
    (BoxOuterMeasure.zeroDim_Ioo_eq_product_iff_product_eq_zero (a := a) (b := b)).mp hEq
  exact BoxOuterMeasure.zeroDim_product_ne_zero (a := a) (b := b) hRhsZero

/-- Even with the vacuous order hypothesis in dimension `0`, the function-order open-interval
equality cannot be obtained. -/
private lemma BoxOuterMeasure.zeroDim_not_le_implies_Ioo_eq_product
    (a b : Fin 0 → ℝ) :
    ¬ ((∀ i : Fin 0, a i ≤ b i) →
      ((boxOuterMeasure 0) (Set.Ioo a b) = ENNReal.ofReal (∏ i : Fin 0, (b i - a i)))) := by
  intro hImp
  have hLe : ∀ i : Fin 0, a i ≤ b i :=
    BoxOuterMeasure.zeroDim_le (a := a) (b := b)
  exact BoxOuterMeasure.zeroDim_not_Ioo_eq_product (a := a) (b := b) (hImp hLe)

/-- In dimension `0`, combining the vacuous order hypothesis with the open-interval product
equality yields a contradiction. -/
private lemma BoxOuterMeasure.zeroDim_le_Ioo_eq_product_implies_false
    (a b : Fin 0 → ℝ)
    (hLe : ∀ i : Fin 0, a i ≤ b i)
    (hEq : (boxOuterMeasure 0) (Set.Ioo a b) = ENNReal.ofReal (∏ i : Fin 0, (b i - a i))) :
    False := by
  have hImp :
      (∀ i : Fin 0, a i ≤ b i) →
        ((boxOuterMeasure 0) (Set.Ioo a b) =
          ENNReal.ofReal (∏ i : Fin 0, (b i - a i))) := by
    intro _
    exact hEq
  have hEqFromLe :
      (boxOuterMeasure 0) (Set.Ioo a b) = ENNReal.ofReal (∏ i : Fin 0, (b i - a i)) :=
    hImp hLe
  exact BoxOuterMeasure.zeroDim_not_Ioo_eq_product (a := a) (b := b) hEqFromLe

/-- In dimension `0`, under the order hypothesis, the function-order open-interval equality is
equivalent to `False`. -/
private lemma BoxOuterMeasure.zeroDim_Ioo_eq_product_iff_false_of_le
    (a b : Fin 0 → ℝ) (h : ∀ i : Fin 0, a i ≤ b i) :
    ((boxOuterMeasure 0) (Set.Ioo a b) = ENNReal.ofReal (∏ i : Fin 0, (b i - a i))) ↔ False := by
  constructor
  · intro hEq
    exact BoxOuterMeasure.zeroDim_le_Ioo_eq_product_implies_false (a := a) (b := b) h hEq
  · intro hFalse
    exact False.elim hFalse

/-- In dimension `0`, the order hypothesis implies the function-order open-interval equality is
impossible. -/
private lemma BoxOuterMeasure.zeroDim_not_Ioo_eq_product_of_le
    (a b : Fin 0 → ℝ) (h : ∀ i : Fin 0, a i ≤ b i) :
    ¬ ((boxOuterMeasure 0) (Set.Ioo a b) = ENNReal.ofReal (∏ i : Fin 0, (b i - a i))) := by
  intro hEq
  exact (BoxOuterMeasure.zeroDim_Ioo_eq_product_iff_false_of_le (a := a) (b := b) h).mp hEq

/-- In dimension `0`, the conjunction of the order hypothesis and the open-interval product
equality is equivalent to `False`. -/
private lemma BoxOuterMeasure.zeroDim_le_and_Ioo_eq_product_iff_false
    (a b : Fin 0 → ℝ) :
    ((∀ i : Fin 0, a i ≤ b i) ∧
      ((boxOuterMeasure 0) (Set.Ioo a b) = ENNReal.ofReal (∏ i : Fin 0, (b i - a i)))) ↔
      False := by
  constructor
  · intro hPair
    exact BoxOuterMeasure.zeroDim_le_Ioo_eq_product_implies_false
      (a := a) (b := b) hPair.1 hPair.2
  · intro hFalse
    exact False.elim hFalse

/-- In dimension `0`, no pair of endpoints can satisfy both the order hypothesis and the open-
interval product equality. -/
private lemma BoxOuterMeasure.zeroDim_not_exists_le_and_Ioo_eq_product :
    ¬ ∃ a b : Fin 0 → ℝ,
      (∀ i : Fin 0, a i ≤ b i) ∧
      ((boxOuterMeasure 0) (Set.Ioo a b) = ENNReal.ofReal (∏ i : Fin 0, (b i - a i))) := by
  intro hExists
  rcases hExists with ⟨a, b, hPair⟩
  exact (BoxOuterMeasure.zeroDim_le_and_Ioo_eq_product_iff_false (a := a) (b := b)).mp hPair

/-- For fixed `a, b : Fin 0 → ℝ`, there is no witness `h : ∀ i, a i ≤ b i` for which the function-
order open-interval equality holds. -/
private lemma BoxOuterMeasure.zeroDim_not_exists_le_witness_Ioo_eq_product
    (a b : Fin 0 → ℝ) :
    ¬ ∃ _h : ∀ i : Fin 0, a i ≤ b i,
      ((boxOuterMeasure 0) (Set.Ioo a b) = ENNReal.ofReal (∏ i : Fin 0, (b i - a i))) := by
  intro hExists
  rcases hExists with ⟨hLe, hEq⟩
  exact BoxOuterMeasure.zeroDim_not_Ioo_eq_product_of_le (a := a) (b := b) (h := hLe) hEq

/-- In dimension `0`, once witness nonexistence is known, any fixed order hypothesis immediately
rules out the open-interval product equality. -/
private lemma BoxOuterMeasure.zeroDim_not_Ioo_eq_product_of_no_witness
    (a b : Fin 0 → ℝ)
    (h : ∀ i : Fin 0, a i ≤ b i)
    (hNoWitness :
      ¬ ∃ _h' : ∀ i : Fin 0, a i ≤ b i,
        ((boxOuterMeasure 0) (Set.Ioo a b) = ENNReal.ofReal (∏ i : Fin 0, (b i - a i)))) :
    ¬ ((boxOuterMeasure 0) (Set.Ioo a b) = ENNReal.ofReal (∏ i : Fin 0, (b i - a i))) := by
  intro hEq
  exact hNoWitness ⟨h, hEq⟩

/-- Any proof of the fully quantified function-order open-interval formula immediately yields a
contradiction in the box-cover construction. -/
private lemma BoxOuterMeasure.forall_Ioo_eq_product_implies_false
    (hAll : ∀ n (a b : Fin n → ℝ), (∀ i, a i ≤ b i) →
      boxOuterMeasure n (Set.Ioo a b) = ENNReal.ofReal (∏ i, (b i - a i))) :
    False := by
  exact BoxOuterMeasure.not_forall_Ioo_eq_product hAll

/-- In dimension `0`, any proof of the open-interval product equality forces the contradiction `(1
: ENNReal) = 0`. -/
private lemma BoxOuterMeasure.zeroDim_Ioo_eq_product_implies_one_eq_zero
    (a b : Fin 0 → ℝ)
    (hEq : (boxOuterMeasure 0) (Set.Ioo a b) = ENNReal.ofReal (∏ i : Fin 0, (b i - a i))) :
    (1 : ENNReal) = 0 := by
  rw [← BoxOuterMeasure.zeroDim_product_eq_one (a := a) (b := b)]
  rw [hEq.symm]
  exact boxOuterMeasure_zero_Ioo (a := a) (b := b)

/-- The fully quantified function-order open-interval product formula is false in the box-cover
construction. -/
private lemma BoxOuterMeasure.not_forall_Ioo_formula :
    ¬ (∀ n (a b : Fin n → ℝ), (∀ i, a i ≤ b i) →
      boxOuterMeasure n (Set.Ioo a b) = ENNReal.ofReal (∏ i, (b i - a i))) := by
  intro hAll
  exact BoxOuterMeasure.forall_Ioo_eq_product_implies_false hAll

/-- If the ambient dimension is identified with `0`, the function-order open-interval equality is
impossible under the coordinatewise order hypothesis. -/
private lemma BoxOuterMeasure.not_Ioo_eq_product_of_dim_eq_zero
    {n : ℕ} (hn : n = 0) (a b : Fin n → ℝ) (h : ∀ i, a i ≤ b i) :
    ¬ (boxOuterMeasure n (Set.Ioo a b) = ENNReal.ofReal (∏ i, (b i - a i))) := by
  subst hn
  exact BoxOuterMeasure.zeroDim_not_Ioo_eq_product_of_le (a := a) (b := b) (h := h)

/-- If the ambient dimension is not positive, then in fact the left side is strictly smaller than
the right side in the open-interval product formula. -/
private lemma BoxOuterMeasure.Ioo_lt_product_of_not_pos
    {n : ℕ} (hn : ¬ 0 < n) (a b : Fin n → ℝ) :
    boxOuterMeasure n (Set.Ioo a b) < ENNReal.ofReal (∏ i, (b i - a i)) := by
  have hn0 : n = 0 := Nat.eq_zero_of_not_pos hn
  subst hn0
  exact BoxOuterMeasure.zeroDim_Ioo_lt_product (a := a) (b := b)

/-- In nonpositive dimension, the quantitative gap `rhs - lhs` in the open-interval product formula
equals `1`. -/
private lemma BoxOuterMeasure.product_sub_Ioo_eq_one_of_not_pos
    {n : ℕ} (hn : ¬ 0 < n) (a b : Fin n → ℝ) :
    ENNReal.ofReal (∏ i, (b i - a i)) - boxOuterMeasure n (Set.Ioo a b) = (1 : ENNReal) := by
  have hn0 : n = 0 := Nat.eq_zero_of_not_pos hn
  subst hn0
  exact BoxOuterMeasure.zeroDim_product_sub_Ioo_eq_one (a := a) (b := b)

/-- In nonpositive dimension, the quantitative gap `rhs - lhs` in the open-interval product formula
is nonzero. -/
private lemma BoxOuterMeasure.product_sub_Ioo_ne_zero_of_not_pos
    {n : ℕ} (hn : ¬ 0 < n) (a b : Fin n → ℝ) :
    ENNReal.ofReal (∏ i, (b i - a i)) - boxOuterMeasure n (Set.Ioo a b) ≠ 0 := by
  rw [BoxOuterMeasure.product_sub_Ioo_eq_one_of_not_pos
    (hn := hn) (a := a) (b := b)]
  exact one_ne_zero

/-- In nonpositive dimension, any claimed open-interval product equality forces a contradiction via
`rhs - lhs = 0` versus `rhs - lhs = 1`. -/
private lemma BoxOuterMeasure.Ioo_eq_product_implies_false_of_not_pos_via_sub
    {n : ℕ} (hn : ¬ 0 < n) (a b : Fin n → ℝ)
    (hEq : boxOuterMeasure n (Set.Ioo a b) = ENNReal.ofReal (∏ i, (b i - a i))) :
    False := by
  have hSubZero :
      ENNReal.ofReal (∏ i, (b i - a i)) - boxOuterMeasure n (Set.Ioo a b) = 0 := by
    rw [← hEq, tsub_self]
  have hSubOne :
      ENNReal.ofReal (∏ i, (b i - a i)) - boxOuterMeasure n (Set.Ioo a b) = 1 :=
    BoxOuterMeasure.product_sub_Ioo_eq_one_of_not_pos
      (hn := hn) (a := a) (b := b)
  have hZeroEqOne : (0 : ENNReal) = 1 := by
    calc
      (0 : ENNReal) =
          ENNReal.ofReal (∏ i, (b i - a i)) - boxOuterMeasure n (Set.Ioo a b) :=
        hSubZero.symm
      _ = 1 := hSubOne
  exact zero_ne_one hZeroEqOne

/-- If the ambient dimension is not positive, then the function-order open-interval equality is
impossible under the coordinatewise order hypothesis. -/
private lemma BoxOuterMeasure.not_Ioo_eq_product_of_not_pos
    {n : ℕ} (hn : ¬ 0 < n) (a b : Fin n → ℝ) (h : ∀ i, a i ≤ b i) :
    ¬ (boxOuterMeasure n (Set.Ioo a b) = ENNReal.ofReal (∏ i, (b i - a i))) := by
  let _ := h
  intro hEq
  exact BoxOuterMeasure.Ioo_eq_product_implies_false_of_not_pos_via_sub
    (hn := hn) (a := a) (b := b) hEq

/-- In nonpositive dimension, the order hypothesis and the function-order open-interval equality
are jointly equivalent to `False`. -/
private lemma BoxOuterMeasure.le_and_Ioo_eq_product_iff_false_of_not_pos
    {n : ℕ} (hn : ¬ 0 < n) (a b : Fin n → ℝ) :
    ((∀ i, a i ≤ b i) ∧
      (boxOuterMeasure n (Set.Ioo a b) = ENNReal.ofReal (∏ i, (b i - a i)))) ↔ False := by
  constructor
  · intro hPair
    exact (BoxOuterMeasure.not_Ioo_eq_product_of_not_pos
      (hn := hn) (a := a) (b := b) (h := hPair.1)) hPair.2
  · intro hFalse
    exact False.elim hFalse

/-- In nonpositive dimension, there is no order-hypothesis `h` witnessing the function-order open-
interval equality. -/
private lemma BoxOuterMeasure.not_exists_le_witness_Ioo_eq_product_of_not_pos
    {n : ℕ} (hn : ¬ 0 < n) (a b : Fin n → ℝ) :
    ¬ ∃ _h : ∀ i, a i ≤ b i,
      (boxOuterMeasure n (Set.Ioo a b) = ENNReal.ofReal (∏ i, (b i - a i))) := by
  intro hExists
  rcases hExists with ⟨hLe, hEq⟩
  exact (BoxOuterMeasure.le_and_Ioo_eq_product_iff_false_of_not_pos
    (hn := hn) (a := a) (b := b)).mp ⟨hLe, hEq⟩

/-- For coordinatewise ordered endpoints, the function-order open interval has box outer measure
equal to the product of side lengths exactly when the dimension is positive. -/
lemma boxOuterMeasure_Ioo_eq_volume_iff_pos
    {n : ℕ} (a b : Fin n → ℝ) (h : ∀ i, a i ≤ b i) :
    (boxOuterMeasure n (Set.Ioo a b) = ENNReal.ofReal (∏ i, (b i - a i))) ↔ 0 < n := by
  constructor
  · intro hEq
    by_contra hn
    exact (BoxOuterMeasure.not_Ioo_eq_product_of_not_pos
      (hn := hn) (a := a) (b := b) (h := h)) hEq
  · intro hn
    exact BoxOuterMeasure.Ioo_eq_product (hn := hn) (a := a) (b := b) h

/-- In nonpositive dimension, the function-order open-interval equality is equivalent to `False`. -/
private lemma BoxOuterMeasure.Ioo_eq_product_iff_false_of_not_pos
    {n : ℕ} (hn : ¬ 0 < n) (a b : Fin n → ℝ) (h : ∀ i, a i ≤ b i) :
    (boxOuterMeasure n (Set.Ioo a b) = ENNReal.ofReal (∏ i, (b i - a i))) ↔ False := by
  constructor
  · intro hEq
    exact (BoxOuterMeasure.not_Ioo_eq_product_of_not_pos
      (hn := hn) (a := a) (b := b) (h := h)) hEq
  · intro hFalse
    exact False.elim hFalse

/-- In positive dimension, for `a i ≤ b i`, the function-order open interval `Set.Ioo a b` has box
outer measure equal to the product of side lengths. This interval uses strictness in the
pointwise partial order, rather than strictness in every coordinate. -/
theorem boxOuterMeasure_Ioo
    (n : ℕ) (a b : Fin n → ℝ) (hn : 0 < n) (h : ∀ i, a i ≤ b i) :
    boxOuterMeasure n (Set.Ioo a b) = ENNReal.ofReal (∏ i, (b i - a i)) := by
  exact BoxOuterMeasure.Ioo_eq_product (hn := hn) (a := a) (b := b) h
