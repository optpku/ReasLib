/-
Copyright (c) 2026 Wanli Ma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wanli Ma
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Bases
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Sequences

/-!
# Coordinate open boxes in finite real products

Every point of an open set in a finite product of real lines belongs to a
product of open intervals contained in that set. Second countability gives
a countable subcover by such boxes. The homeomorphism between the finite
product and real Euclidean space transports the countable-union description
to Euclidean space.

Boxes defined by absolute coordinate bounds are closed and bounded.
They retain limits of sequences that eventually lie in them, and any
sequence with uniform absolute bounds in each coordinate has a convergent
subsequence.

## References

* Terence Tao, *Analysis II*, Chapter 7, Section 4.
-/

namespace CoordinateBox

/-- Every point of an open set in a finite real product lies in a coordinate open box contained in
that set. -/
public lemma exists_subset_of_mem_open (n : ℕ)
    (E : Set (Fin n → ℝ)) (hE : IsOpen E) {x : Fin n → ℝ} (hx : x ∈ E) :
    ∃ a b : Fin n → ℝ,
      x ∈ {y : Fin n → ℝ | ∀ i : Fin n, a i < y i ∧ y i < b i} ∧
      {y : Fin n → ℝ | ∀ i : Fin n, a i < y i ∧ y i < b i} ⊆ E := by
  rcases (Metric.isOpen_iff.mp hE) x hx with ⟨ε, hεpos, hBall⟩
  refine ⟨fun i => x i - ε / 2, fun i => x i + ε / 2, ?_, ?_⟩
  · intro i
    constructor <;> linarith
  · intro y hy
    have hεhalfPos : 0 < ε / 2 := by
      linarith
    have hyCoord : ∀ i : Fin n, dist (y i) (x i) < ε / 2 := by
      intro i
      rcases hy i with ⟨hleft, hright⟩
      have hAbs : |y i - x i| < ε / 2 := by
        rw [abs_lt]
        constructor <;> linarith
      simpa [Real.dist_eq] using hAbs
    have hyDistHalf : dist y x < ε / 2 := by
      exact (dist_pi_lt_iff hεhalfPos).2 hyCoord
    have hHalfLt : ε / 2 < ε := by
      linarith
    have hyDist : dist y x < ε := lt_trans hyDistHalf hHalfLt
    have hyBall : y ∈ Metric.ball x ε := Metric.mem_ball.mpr hyDist
    exact hBall hyBall

/-- An open set in a finite real product is the union of the coordinate open boxes contained in it. -/
private lemma eq_iUnion_boxes_subset (n : ℕ)
    (E : Set (Fin n → ℝ)) (hE : IsOpen E) :
    let I0 := {ab : (Fin n → ℝ) × (Fin n → ℝ) |
      {x : Fin n → ℝ | ∀ i : Fin n, ab.1 i < x i ∧ x i < ab.2 i} ⊆ E}
    E = ⋃ k : I0, {x : Fin n → ℝ | ∀ i : Fin n, k.1.1 i < x i ∧ x i < k.1.2 i} := by
  ext x
  constructor
  · intro hx
    rcases exists_subset_of_mem_open n E hE hx with
      ⟨a, b, hxBox, hBoxSubset⟩
    refine Set.mem_iUnion.mpr ?_
    refine ⟨⟨(a, b), hBoxSubset⟩, ?_⟩
    exact hxBox
  · intro hx
    rcases Set.mem_iUnion.mp hx with ⟨k, hxk⟩
    exact k.2 hxk

/-- An open set in a finite real product has a countable subcover by coordinate open boxes
contained in it. -/
private lemma exists_countable_subcover (n : ℕ)
    (E : Set (Fin n → ℝ)) (hE : IsOpen E) :
    ∃ T : Set {ab : (Fin n → ℝ) × (Fin n → ℝ) |
          {x : Fin n → ℝ | ∀ i : Fin n, ab.1 i < x i ∧ x i < ab.2 i} ⊆ E},
      T.Countable ∧
      E = ⋃ k ∈ T, {x : Fin n → ℝ | ∀ i : Fin n, k.1.1 i < x i ∧ x i < k.1.2 i} := by
  let I0 := {ab : (Fin n → ℝ) × (Fin n → ℝ) |
      {x : Fin n → ℝ | ∀ i : Fin n, ab.1 i < x i ∧ x i < ab.2 i} ⊆ E}
  let s : I0 → Set (Fin n → ℝ) :=
    fun k => {x : Fin n → ℝ | ∀ i : Fin n, k.1.1 i < x i ∧ x i < k.1.2 i}
  have hsOpen : ∀ k : I0, IsOpen (s k) := by
    intro k
    exact by
      simpa only [Set.pi, Set.mem_univ, forall_const, Set.mem_Ioo] using
        (isOpen_set_pi (Set.toFinite (Set.univ : Set (Fin n)))
          (fun i _ => isOpen_Ioo (a := k.1.1 i) (b := k.1.2 i)))
  rcases TopologicalSpace.isOpen_iUnion_countable s hsOpen with ⟨T, hTCount, hTUnion⟩
  have hAll : E = ⋃ k : I0, s k := by
    simpa [I0, s] using eq_iUnion_boxes_subset n E hE
  refine ⟨T, hTCount, ?_⟩
  calc
    E = ⋃ k : I0, s k := hAll
    _ = ⋃ k ∈ T, s k := hTUnion.symm
    _ = ⋃ k ∈ T, {x : Fin n → ℝ | ∀ i : Fin n, k.1.1 i < x i ∧ x i < k.1.2 i} := by
          rfl

/-- Every open set in a finite real product is a union of countably many coordinate open boxes. -/
public lemma isOpen_eq_iUnion_countable (n : ℕ)
    (E : Set (Fin n → ℝ)) (hE : IsOpen E) :
    ∃ (I : Type) (_hI : Countable I) (a b : I → Fin n → ℝ),
      E = ⋃ k : I, {x : Fin n → ℝ | ∀ i : Fin n, a k i < x i ∧ x i < b k i} := by
  rcases exists_countable_subcover n E hE with ⟨T, hTCount, hCover⟩
  refine ⟨T, hTCount.to_subtype, fun k => k.1.1.1, fun k => k.1.1.2, ?_⟩
  calc
    E = ⋃ k ∈ T, {x : Fin n → ℝ | ∀ i : Fin n, k.1.1 i < x i ∧ x i < k.1.2 i} := hCover
    _ = ⋃ k : T, {x : Fin n → ℝ | ∀ i : Fin n, k.1.1.1 i < x i ∧ x i < k.1.1.2 i} := by
          ext x
          simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
          constructor
          · rintro ⟨k, hk, hx⟩
            exact ⟨⟨k, hk⟩, hx⟩
          · rintro ⟨⟨k, hk⟩, hx⟩
            exact ⟨k, hk, hx⟩

open scoped Topology

private theorem abs_le_set_eq_Icc {n : Nat} (M : Fin n → Real) :
    {q : Fin n → Real | ∀ j, |q j| ≤ M j} = Set.Icc (-M) M := by
  ext q
  change (∀ j, |q j| ≤ M j) ↔ (∀ j, -M j ≤ q j) ∧ (∀ j, q j ≤ M j)
  exact ⟨fun h => ⟨fun j => (abs_le.mp (h j)).1, fun j => (abs_le.mp (h j)).2⟩,
    fun h j => abs_le.mpr ⟨h.1 j, h.2 j⟩⟩

/-- The coordinate box given by the absolute bounds `|q j| ≤ M j` is closed. -/
public theorem isClosed_abs_le
    {n : Nat} (M : Fin n → Real) :
    IsClosed {q : Fin n → Real | ∀ j : Fin n, |q j| ≤ M j} := by
  rw [abs_le_set_eq_Icc]
  exact isClosed_Icc

/-- The coordinate box given by the absolute bounds `|q j| ≤ M j` is bounded. -/
public theorem isBounded_abs_le
    {n : Nat} (M : Fin n → Real) :
    Bornology.IsBounded {q : Fin n → Real | ∀ j : Fin n, |q j| ≤ M j} := by
  rw [abs_le_set_eq_Icc]
  exact isCompact_Icc.isBounded

/-- If a convergent sequence eventually lies in an absolute coordinate box, its limit
satisfies the same coordinate bounds. -/
public theorem abs_le_of_tendsto_eventually
    {n : Nat} {q : Fin n → Real} {qSeq : ℕ → Fin n → Real} {M : Fin n → Real}
    (hq : Filter.Tendsto qSeq Filter.atTop (nhds q))
    (hEventually :
      ∀ᶠ i in Filter.atTop, qSeq i ∈ {p : Fin n → Real | ∀ j : Fin n, |p j| ≤ M j}) :
    ∀ j : Fin n, |q j| ≤ M j := by
  exact (isClosed_abs_le M).mem_of_tendsto hq hEventually

/-- A sequence in a finite real coordinate space with uniform absolute bounds in each
coordinate has a convergent subsequence indexed by a strictly increasing map. -/
public theorem exists_tendsto_subseq_of_abs_le
    {n : Nat} (qSeq : ℕ → Fin n → Real) {M : Fin n → Real}
    (hMnonneg : ∀ j : Fin n, 0 ≤ M j)
    (hbound : ∀ i : ℕ, ∀ j : Fin n, |qSeq i j| ≤ M j) :
    ∃ φ : ℕ → ℕ, ∃ q : Fin n → Real,
      StrictMono φ ∧
      Filter.Tendsto (fun k : ℕ => qSeq (φ k)) Filter.atTop (nhds q) := by
  have hmem (i : ℕ) : qSeq i ∈ Set.Icc (-M) M := by
    rw [← abs_le_set_eq_Icc]
    exact hbound i
  obtain ⟨q, _, φ, hφ, hq⟩ := isCompact_Icc.tendsto_subseq hmem
  exact ⟨φ, q, hφ, hq⟩

end CoordinateBox

namespace EuclideanSpace

/-- Every open set in a finite-dimensional real Euclidean space is a union of countably many
coordinate open boxes. -/
public theorem isOpen_eq_iUnion_countable_coordinateBoxes (n : ℕ)
    (E : Set (EuclideanSpace ℝ (Fin n))) (hE : IsOpen E) :
    ∃ (I : Type) (_hI : Countable I) (a b : I → Fin n → ℝ),
      E = ⋃ k : I, {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, a k i < x i ∧ x i < b k i} := by
  let e : EuclideanSpace ℝ (Fin n) ≃ₜ (Fin n → ℝ) :=
    PiLp.homeomorph (p := (2 : ENNReal)) (β := fun _ : Fin n => ℝ)
  let Efun : Set (Fin n → ℝ) := e '' E
  have hEfun : IsOpen Efun := e.isOpenMap E hE
  rcases CoordinateBox.isOpen_eq_iUnion_countable n Efun hEfun with
    ⟨I, hICount, a, b, hCoverFun⟩
  refine ⟨I, hICount, a, b, ?_⟩
  ext x
  constructor
  · intro hx
    have hxFun : e x ∈ Efun := by
      exact ⟨x, hx, rfl⟩
    rw [hCoverFun] at hxFun
    rcases Set.mem_iUnion.mp hxFun with ⟨k, hk⟩
    exact Set.mem_iUnion.mpr ⟨k, hk⟩
  · intro hx
    have hxFun : e x ∈ Efun := by
      rw [hCoverFun]
      rcases Set.mem_iUnion.mp hx with ⟨k, hk⟩
      exact Set.mem_iUnion.mpr ⟨k, hk⟩
    rcases hxFun with ⟨y, hyE, hyx⟩
    have hxy : x = y := by
      exact e.injective hyx.symm
    exact hxy ▸ hyE

end EuclideanSpace
