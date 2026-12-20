/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.LinearAlgebra.Matrix.UniqueDisjointness
public import ReasLib.Optimization.IntegerProgramming.RectangleCover
import ReasLib.Combinatorics.DisjointPairs

/-!
# Rectangle covers of the unique disjointness matrix

Rows and columns are indexed by subsets of an `n`-element ground set. The
support excludes pairs whose intersection has size one and contains all
`3^n` disjoint pairs. Each rectangle contained in the support covers at most
`2^n` disjoint pairs, so covering the support requires at least `(3 / 2)^n`
rectangles.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Section 4.10.1.
-/

open scoped UniqueDisjointnessMatrixNotation BigOperators

/-- The disjoint pairs drawn from row family `A` and column family `B`. -/
private def disjointPairs {n : ℕ} (A B : Finset (Finset (Fin n))) :
    Finset (Finset (Fin n) × Finset (Fin n)) :=
  (A.product B).filter (fun p ↦ Disjoint p.1 p.2)

/-- The finite family of all disjoint row and column index pairs for `U^n`. -/
private def allDisjointPairs (n : ℕ) : Finset (Finset (Fin n) × Finset (Fin n)) :=
  disjointPairs Finset.univ Finset.univ

/-- A pair of subsets belongs to the support of `U^n` exactly when its intersection
does not have cardinality one. -/
private theorem uniqueDisjointnessMatrix_memSupport_iff {n : ℕ}
    {a b : Finset (Fin n)} :
    (a, b) ∈ matrix_support (U^n) ↔ (a ∩ b).card ≠ 1 := by
  -- Rewrite support membership to the entrywise zero test from the matrix definition.
  rw [mem_matrix_support_iff, Ne, unique_disjointness_matrix_eq_zero_iff]

/-- Disjoint pairs automatically lie in the support of `U^n`. -/
private theorem disjoint_memSupport_uniqueDisjointnessMatrix {n : ℕ}
    {a b : Finset (Fin n)} (h : Disjoint a b) :
    (a, b) ∈ matrix_support (U^n) := by
  -- A disjoint pair has intersection cardinality `0`, hence certainly not `1`.
  rw [uniqueDisjointnessMatrix_memSupport_iff]
  have hcard : (a ∩ b).card = 0 := by
    simpa using congrArg Finset.card h.eq_bot
  omega

/-- Membership in `disjointPairs` expands to row membership, column
membership, and disjointness. -/
private theorem mem_disjointPairs_iff {n : ℕ} {A B : Finset (Finset (Fin n))}
    {a : Finset (Fin n)} {b : Finset (Fin n)} :
    (a, b) ∈ disjointPairs A B ↔ a ∈ A ∧ b ∈ B ∧ Disjoint a b := by
  simp [disjointPairs, and_left_comm, and_assoc]

/-- `disjointPairs` distributes over a union of row families. -/
private theorem disjointPairs_union_left {n : ℕ}
    (A₁ A₂ B : Finset (Finset (Fin n))) :
    disjointPairs (A₁ ∪ A₂) B = disjointPairs A₁ B ∪ disjointPairs A₂ B := by
  ext p
  rcases p with ⟨a, b⟩
  constructor
  · intro hp
    have hp' := (mem_disjointPairs_iff).1 hp
    have haUnion : a ∈ A₁ ∪ A₂ := hp'.1
    rw [Finset.mem_union] at haUnion
    rcases haUnion with ha | ha
    · exact Finset.mem_union.mpr <| Or.inl <| (mem_disjointPairs_iff).2 ⟨ha, hp'.2.1, hp'.2.2⟩
    · exact Finset.mem_union.mpr <| Or.inr <| (mem_disjointPairs_iff).2 ⟨ha, hp'.2.1, hp'.2.2⟩
  · intro hp
    rcases Finset.mem_union.mp hp with hp | hp
    · exact (mem_disjointPairs_iff).2 <| by
        rw [mem_disjointPairs_iff] at hp
        exact ⟨Finset.mem_union.mpr <| Or.inl hp.1, hp.2.1, hp.2.2⟩
    · exact (mem_disjointPairs_iff).2 <| by
        rw [mem_disjointPairs_iff] at hp
        exact ⟨Finset.mem_union.mpr <| Or.inr hp.1, hp.2.1, hp.2.2⟩

/-- `disjointPairs` distributes over a union of column families. -/
private theorem disjointPairs_union_right {n : ℕ}
    (A B₁ B₂ : Finset (Finset (Fin n))) :
    disjointPairs A (B₁ ∪ B₂) = disjointPairs A B₁ ∪ disjointPairs A B₂ := by
  ext p
  rcases p with ⟨a, b⟩
  constructor
  · intro hp
    have hp' := (mem_disjointPairs_iff).1 hp
    have hbUnion : b ∈ B₁ ∪ B₂ := hp'.2.1
    rw [Finset.mem_union] at hbUnion
    rcases hbUnion with hb | hb
    · exact Finset.mem_union.mpr <| Or.inl <| (mem_disjointPairs_iff).2 ⟨hp'.1, hb, hp'.2.2⟩
    · exact Finset.mem_union.mpr <| Or.inr <| (mem_disjointPairs_iff).2 ⟨hp'.1, hb, hp'.2.2⟩
  · intro hp
    rcases Finset.mem_union.mp hp with hp | hp
    · exact (mem_disjointPairs_iff).2 <| by
        rw [mem_disjointPairs_iff] at hp
        exact ⟨hp.1, Finset.mem_union.mpr <| Or.inl hp.2.1, hp.2.2⟩
    · exact (mem_disjointPairs_iff).2 <| by
        rw [mem_disjointPairs_iff] at hp
        exact ⟨hp.1, Finset.mem_union.mpr <| Or.inr hp.2.1, hp.2.2⟩

/-- Decode a `Fin 3`-valued function as the left/right/neither choice
for a disjoint pair of subsets. -/
private def decodeDisjointPair {n : ℕ} (f : Fin n → Fin 3) :
    Finset (Fin n) × Finset (Fin n) :=
  (Finset.univ.filter (fun i ↦ f i = 0), Finset.univ.filter (fun i ↦ f i = 1))

/-- The decoder from `Fin n → Fin 3` always produces a disjoint pair. -/
private theorem decodeDisjointPair_disjoint {n : ℕ} (f : Fin n → Fin 3) :
    Disjoint (decodeDisjointPair f).1 (decodeDisjointPair f).2 := by
  -- A coordinate cannot be coded simultaneously as both the left and the right choice.
  rw [Finset.disjoint_left]
  intro i hiLeft hiRight
  simp [decodeDisjointPair] at hiLeft hiRight
  rw [hiLeft] at hiRight
  norm_num at hiRight

/-- Disjoint pairs of subsets of `Fin n` are equivalent to
three-way choices on each coordinate. -/
private def disjointPairSubtypeEquivFinThreeFunctions (n : ℕ) :
    {p : Finset (Fin n) × Finset (Fin n) // Disjoint p.1 p.2} ≃ (Fin n → Fin 3) := by
  refine
    { toFun := fun p i ↦ if i ∈ p.1.1 then 0 else if i ∈ p.1.2 then 1 else 2
      invFun := fun f ↦ ⟨decodeDisjointPair f, decodeDisjointPair_disjoint f⟩
      left_inv := ?_
      right_inv := ?_ }
  · intro p
    rcases p with ⟨⟨a, b⟩, hab⟩
    change Disjoint a b at hab
    have hab' := Finset.disjoint_left.mp hab
    apply Subtype.ext
    -- Reconstruct the original pair by checking whether each coordinate was coded left, right,
    -- or neither.
    apply Prod.ext
    · ext i
      by_cases hiA : i ∈ a
      · have hiB : i ∉ b := by
          intro hiB
          exact hab' hiA hiB
        simp [decodeDisjointPair, hiA, hiB]
      · by_cases hiB : i ∈ b
        · simp [decodeDisjointPair, hiA, hiB]
        · simp [decodeDisjointPair, hiA, hiB]
    · ext i
      by_cases hiA : i ∈ a
      · have hiB : i ∉ b := by
          intro hiB
          exact hab' hiA hiB
        simp [decodeDisjointPair, hiA, hiB]
      · by_cases hiB : i ∈ b
        · simp [decodeDisjointPair, hiA, hiB]
        · simp [decodeDisjointPair, hiA, hiB]
  · intro f
    -- Every `Fin 3` code is one of the three constructors used by the decoder.
    ext i
    have hcases : (f i).1 = 0 ∨ (f i).1 = 1 ∨ (f i).1 = 2 := by
      omega
    rcases hcases with h0 | h1 | h2
    · have h : f i = 0 := Fin.ext h0
      simp [decodeDisjointPair, h]
    · have h : f i = 1 := Fin.ext h1
      simp [decodeDisjointPair, h]
    · have h : f i = 2 := Fin.ext h2
      simp [decodeDisjointPair, h]

/-- There are exactly `3^n` disjoint pairs of subsets of `Fin n`. -/
private theorem allDisjointPairs_card : ∀ n : ℕ, (allDisjointPairs n).card = 3 ^ n
  := by
    intro n
    rw [← Fintype.card_ofFinset
      (p := {p : Finset (Fin n) × Finset (Fin n) | Disjoint p.1 p.2})
      (s := allDisjointPairs n)]
    · calc
        Fintype.card {p : Finset (Fin n) × Finset (Fin n) // Disjoint p.1 p.2}
            = Fintype.card (Fin n → Fin 3) :=
              Fintype.card_congr (disjointPairSubtypeEquivFinThreeFunctions n)
        _ = 3 ^ n := by
          simpa using (Fintype.card_fun (α := Fin n) (β := Fin 3))
    · intro p
      rcases p with ⟨a, b⟩
      simp [allDisjointPairs, disjointPairs]

open Classical in
/-- The disjoint support pairs inside one rectangle matrix supported in
`U^n` form a valid family of size at most `2^n`. -/
private theorem rectangleDisjointPairs_card_le {n : ℕ}
    {M : Matrix (Finset (Fin n)) (Finset (Fin n)) ℕ}
    (hRect : is_rectangle_matrix M)
    (hSupport : matrix_support M ⊆ matrix_support (U^n)) :
    (((Finset.univ.product Finset.univ).filter
        (fun p ↦ Disjoint p.1 p.2 ∧ p ∈ matrix_support M)).card) ≤ 2 ^ n := by
  classical
  rcases (is_rectangle_matrix_iff.mp hRect).2 with ⟨I, J, hI, hJ, hRectSupport⟩
  let A : Finset (Finset (Fin n)) := Finset.univ.filter (fun a ↦ a ∈ I)
  let B : Finset (Finset (Fin n)) := Finset.univ.filter (fun b ↦ b ∈ J)
  have hPairs :
      ((Finset.univ.product Finset.univ).filter
          (fun p ↦ Disjoint p.1 p.2 ∧ p ∈ matrix_support M)) =
        disjointPairs A B := by
    -- Rewrite the rectangle support as a product of finite row and column families.
    ext p
    rcases p with ⟨a, b⟩
    simp [A, B, disjointPairs, hRectSupport, and_assoc]
    constructor
    · rintro ⟨hDisjoint, hI, hJ⟩
      exact ⟨hI, hJ, hDisjoint⟩
    · rintro ⟨hI, hJ, hDisjoint⟩
      exact ⟨hDisjoint, hI, hJ⟩
  rw [hPairs]
  refine Finset.card_disjointPairFamily_le n (disjointPairs A B) ?_ ?_
  · intro p hp
    exact (mem_disjointPairs_iff.mp hp).2.2
  · intro a ha b hb
    rcases Finset.mem_image.mp ha with ⟨p, hp, hpEq⟩
    rcases Finset.mem_image.mp hb with ⟨q, hq, hqEq⟩
    rcases p with ⟨a', b'⟩
    rcases q with ⟨a'', b''⟩
    have haMem : a' ∈ A := (mem_disjointPairs_iff.mp hp).1
    have hbMem : b'' ∈ B := (mem_disjointPairs_iff.mp hq).2.1
    have hIMem : a' ∈ I := by simpa [A] using haMem
    have hJMem : b'' ∈ J := by simpa [B] using hbMem
    have haEq : a' = a := by simpa using hpEq
    have hbEq : b'' = b := by simpa using hqEq
    have hMemM : (a', b'') ∈ matrix_support M := by
      rw [hRectSupport]
      exact Set.mem_prod.mpr ⟨hIMem, hJMem⟩
    -- The support inclusion turns the cross-condition into the unique-disjointness predicate.
    have hMemU : (a', b'') ∈ matrix_support (U^n) := hSupport hMemM
    simpa [haEq, hbEq] using (uniqueDisjointnessMatrix_memSupport_iff.mp hMemU)

open Classical in
/-- Every disjoint pair in `U^n` can be assigned to one covering
rectangle, yielding a sum bound over the rectangle-local disjoint families. -/
private theorem coverDisjointPairs_card_le_sum {n : ℕ} {k : ℕ}
    {R : Fin k → Matrix (Finset (Fin n)) (Finset (Fin n)) ℕ}
    (hR : is_rectangle_cover (U^n) R) :
    (allDisjointPairs n).card ≤
      ∑ t, (((Finset.univ.product Finset.univ).filter
        (fun p ↦ Disjoint p.1 p.2 ∧ p ∈ matrix_support (R t))).card) := by
  classical
  let localPairs : Fin k → Finset (Finset (Fin n) × Finset (Fin n)) := fun t ↦
    ((Finset.univ.product Finset.univ).filter
      (fun p ↦ Disjoint p.1 p.2 ∧ p ∈ matrix_support (R t)))
  let source : Finset {p : Finset (Fin n) × Finset (Fin n) // p ∈ allDisjointPairs n} :=
    (allDisjointPairs n).attach
  have hCovered :
      ∀ p : {p : Finset (Fin n) × Finset (Fin n) // p ∈ allDisjointPairs n},
        ∃ t : Fin k, p.1 ∈ localPairs t := by
    intro p
    rcases p with ⟨⟨a, b⟩, hp⟩
    have hp' : a ∈ Finset.univ ∧ b ∈ Finset.univ ∧ Disjoint a b := by
      simpa [allDisjointPairs] using
        ((mem_disjointPairs_iff (A := Finset.univ) (B := Finset.univ) (a := a) (b := b)).1 hp)
    have hMemU : (a, b) ∈ matrix_support (U^n) :=
      disjoint_memSupport_uniqueDisjointnessMatrix hp'.2.2
    rw [hR.support_eq] at hMemU
    rcases Set.mem_iUnion.mp hMemU with ⟨t, ht⟩
    refine ⟨t, ?_⟩
    simpa [localPairs, ht, hp'.2.2]
  let chooseRect :
      {p : Finset (Fin n) × Finset (Fin n) // p ∈ allDisjointPairs n} → Fin k :=
    fun p ↦ Classical.choose (hCovered p)
  have hChooseRect :
      ∀ p : {p : Finset (Fin n) × Finset (Fin n) // p ∈ allDisjointPairs n},
        p.1 ∈ localPairs (chooseRect p) := by
    intro p
    exact Classical.choose_spec (hCovered p)
  let embed :
      {p : Finset (Fin n) × Finset (Fin n) // p ∈ allDisjointPairs n} →
        Σ t, {p // p ∈ localPairs t} := fun p ↦
        ⟨chooseRect p, ⟨p.1, hChooseRect p⟩⟩
  let target : Finset (Σ t, {p // p ∈ localPairs t}) :=
    (Finset.univ : Finset (Fin k)).sigma (fun t ↦ (localPairs t).attach)
  have hMaps :
      Set.MapsTo embed
        ((↑source :
          Set {p : Finset (Fin n) × Finset (Fin n) // p ∈ allDisjointPairs n}))
        (↑target : Set (Σ t, {p // p ∈ localPairs t})) := by
    intro p hp
    refine Finset.mem_sigma.mpr ?_
    refine ⟨by simp, ?_⟩
    simpa [embed] using
      (Finset.mem_attach (localPairs (chooseRect p)) ⟨p.1, hChooseRect p⟩)
  have hInj :
      Set.InjOn embed
        ((↑source :
          Set {p : Finset (Fin n) × Finset (Fin n) // p ∈ allDisjointPairs n})) := by
    intro p hp q hq hEq
    apply Subtype.ext
    simpa [embed] using congrArg (fun x ↦ x.2.1) hEq
  have hCard : source.card ≤ target.card :=
    Finset.card_le_card_of_injOn embed hMaps hInj
  -- The sigma target counts exactly the sum of the rectangle-local disjoint families.
  simpa [source, target, localPairs, Finset.card_attach] using hCard

/-- The rectangle covering number of `U^n` is at least `(3 / 2)^n`. -/
public theorem unique_disjointness_matrix_rectangle_covering_number_lower_bound
    (n : ℕ) :
    ((3 : ℚ) / 2) ^ n ≤
      rectangle_covering_number (U^n) := by
  classical
  obtain ⟨R, hR⟩ := rectangle_covering_number_spec (U^n)
  let localPairs :
      Fin (rectangle_covering_number (U^n)) →
        Finset (Finset (Fin n) × Finset (Fin n)) := fun t ↦
    ((Finset.univ.product Finset.univ).filter
      (fun p ↦ Disjoint p.1 p.2 ∧ p ∈ matrix_support (R t)))
  have hCount :
      (allDisjointPairs n).card ≤ ∑ t, (localPairs t).card := by
    simpa [localPairs] using coverDisjointPairs_card_le_sum hR
  have hLocal : ∀ t, (localPairs t).card ≤ 2 ^ n := by
    intro t
    refine rectangleDisjointPairs_card_le (hR.rectangles t) ?_
    intro p hp
    rw [hR.support_eq]
    exact Set.mem_iUnion.mpr ⟨t, hp⟩
  have hSum :
      ∑ t, (localPairs t).card ≤ rectangle_covering_number (U^n) * 2 ^ n := by
    calc
      ∑ t, (localPairs t).card ≤ ∑ t, 2 ^ n := by
        exact Finset.sum_le_sum fun t _ ↦ hLocal t
      _ = rectangle_covering_number (U^n) * 2 ^ n := by simp
  have hNat : 3 ^ n ≤ rectangle_covering_number (U^n) * 2 ^ n := by
    calc
      3 ^ n = (allDisjointPairs n).card := (allDisjointPairs_card n).symm
      _ ≤ ∑ t, (localPairs t).card := hCount
      _ ≤ rectangle_covering_number (U^n) * 2 ^ n := hSum
  have hQ : (3 : ℚ) ^ n ≤ (rectangle_covering_number (U^n) : ℚ) * (2 : ℚ) ^ n := by
    exact_mod_cast hNat
  have hPos : 0 < (2 : ℚ) ^ n := by positivity
  -- Finish by dividing the nat inequality through by the positive factor `(2 : ℚ)^n`.
  rw [div_pow]
  exact (div_le_iff₀ hPos).2 hQ
