/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Finsupp.Multiset
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.List.FinRange
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.GroupTheory.Perm.DomMulAct
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Word histograms and multinomial coefficients

The histogram of a finite word counts occurrences of each symbol, and its entries
sum to the word length. The histogram also gives the exponents when regrouping
a product over word positions into a product over symbols.

Words with a fixed histogram form an orbit under permutations of positions.
The size of the orbit is the corresponding multinomial coefficient. For words
of length `n` on `m` symbols, there are at most `(n + 1)^m` histograms.
-/

@[expose] public section

open scoped BigOperators

universe u

variable {Ω : Type u} {m n : ℕ}

/-- The count vector recording how often each value in `Fin m` appears among the samples
`X 0 ω, …, X (n - 1) ω`. -/
def multinomialCount (X : Fin n → Ω → Fin m) (ω : Ω) : Fin m → ℕ :=
  fun i ↦ Finset.card <| Finset.univ.filter fun j ↦ X j ω = i

/-- The entries of the count vector sum to the sample size. -/
theorem sum_multinomialCount (X : Fin n → Ω → Fin m) (ω : Ω) :
    ∑ i, multinomialCount X ω i = n := by
  let f : Fin n → Fin m := fun j ↦ X j ω
  have h_mapsTo :
      ((Finset.univ : Finset (Fin n)) : Set (Fin n)).MapsTo f (Finset.univ : Finset (Fin m)) :=
    fun _ _ ↦ Finset.mem_univ _
  simpa [multinomialCount] using
    (Finset.card_eq_sum_card_fiberwise h_mapsTo).symm

namespace Fin

/-- `wordHistogram x` is the deterministic histogram of a word
`x : Fin n → Fin m`. -/
def wordHistogram (x : Fin n → Fin m) : Fin m → ℕ :=
  multinomialCount (fun j ↦ fun y : Fin n → Fin m ↦ y j) x

/-- The multiplicities of a finite word sum to its length. -/
theorem sum_wordHistogram {m n : ℕ} (x : Fin m → Fin n) :
    ∑ i, wordHistogram x i = m :=
  sum_multinomialCount (fun j (y : Fin m → Fin n) ↦ y j) x

/-- The deterministic histogram of a word is the multiplicity function of
its associated list. -/
theorem wordHistogram_eq_listCount (x : Fin n → Fin m) (i : Fin m) :
    wordHistogram x i = (List.ofFn x).count i := by
  -- Proof comment: rewrite the histogram as a cardinality of coordinate fibers, then use the
  -- standard `Fin` lemma relating that cardinality to the count of `i` in the word list.
  simpa [wordHistogram, multinomialCount] using
    Fin.card_filter_univ_eq_vector_get_eq_count i (List.Vector.ofFn x)

/-- Every admissible count vector is realized by at least one word of
length `n`. -/
private theorem exists_word_with_tupleCount (k : Fin m → ℕ) (hk : ∑ i, k i = n) :
    ∃ x : Fin n → Fin m, wordHistogram x = k := by
  classical
  let s : Sym (Fin m) n := (Sym.equivNatSumOfFintype (Fin m) n).symm ⟨k, hk⟩
  let v : List.Vector (Fin m) n :=
    ⟨(s : Multiset (Fin m)).toList, by simp [Sym.card_coe]⟩
  refine ⟨v.get, ?_⟩
  ext i
  -- Proof comment: choose the canonical list representative of the symmetric word attached to `k`;
  -- its multiplicity function is exactly `k`.
  calc
    wordHistogram v.get i = (List.ofFn v.get).count i := wordHistogram_eq_listCount v.get i
    _ = v.toList.count i := by
      have hlist : List.ofFn v.get = v.toList := by
        exact (List.Vector.toList_ofFn v.get).symm.trans
          (congrArg Subtype.val (List.Vector.ofFn_get v))
      exact congrArg (List.count i) hlist
    _ = (s : Multiset (Fin m)).count i := by
      rw [show v.toList = (s : Multiset (Fin m)).toList by rfl]
      rw [← Multiset.coe_count]
      exact congrArg (Multiset.count i) (Multiset.coe_toList (s : Multiset (Fin m)))
    _ = k i := by
      simpa [s] using
        (Sym.coe_equivNatSumOfFintype_apply_apply (α := Fin m) (n := n) s i).symm

/-- The type synonym `((Equiv.Perm (Fin n))ᵈᵐᵃ)` is finite because it
is equivalent to `Equiv.Perm (Fin n)`. -/
@[reducible]
private def fintypeDomMulActPermFin : Fintype ((Equiv.Perm (Fin n))ᵈᵐᵃ) :=
  Fintype.ofEquiv (Equiv.Perm (Fin n)) DomMulAct.mk

/-- The histogram entry `wordHistogram x i` is the cardinality of the
fiber `{j // x j = i}`. -/
theorem wordHistogram_eq_card_fiber {m n : ℕ} (x : Fin m → Fin n) (i : Fin n) :
    wordHistogram x i = Fintype.card {j // x j = i} := by
  -- Proof comment: identify the fiber subtype with the filtered universal finset used in the
  -- definition of `wordHistogram`.
  rw [Fintype.card_of_subtype (s := Finset.univ.filter fun j : Fin m ↦ x j = i)]
  · simp [wordHistogram, multinomialCount]
  · intro j
    simp

/-- Regrouping a tuple product by the fibers of the indexing word
turns it into a product of powers. -/
theorem prod_comp_eq_prod_pow_wordHistogram {R : Type*} [CommSemiring R]
    {m n : ℕ} (u : Fin m → Fin n) (x : Fin n → R) :
    (∏ j : Fin m, x (u j)) = ∏ i : Fin n, x i ^ wordHistogram u i := by
  classical
  -- Proof comment: switch once to the subtype-fiber cardinality normal form used by
  -- `Fintype.prod_fiberwise'`, then rewrite those exponents back to `wordHistogram`.
  simpa [wordHistogram_eq_card_fiber] using (Fintype.prod_fiberwise' u x).symm

/-- If a color does not appear in a word, then its histogram entry is
zero. -/
private theorem tupleCount_eq_zero_of_not_mem_image (x : Fin n → Fin m) {i : Fin m}
    (hi : i ∉ Finset.univ.image x) :
    wordHistogram x i = 0 := by
  -- Proof comment: rewrite the histogram entry as a list count and use that `i` is absent from the
  -- word exactly when it is absent from the image of `x`.
  rw [wordHistogram_eq_listCount]
  apply List.count_eq_zero_of_not_mem
  simpa [List.mem_ofFn', Set.mem_range, Finset.mem_image] using hi

/-- Coordinate permutations preserve the histogram `wordHistogram`. -/
private theorem tupleCount_eq_of_mem_coordinatePermutationOrbit
    (x x₀ : Fin n → Fin m)
    (hx : x ∈ MulAction.orbit ((Equiv.Perm (Fin n))ᵈᵐᵃ) x₀) :
    wordHistogram x = wordHistogram x₀ := by
  obtain ⟨g, rfl⟩ := MulAction.mem_orbit_iff.mp hx
  ext i
  -- Proof comment: passing from `x₀` to `g • x₀` only reorders coordinates, so the associated
  -- word lists are permutations and therefore have identical letter counts.
  rw [wordHistogram_eq_listCount, wordHistogram_eq_listCount]
  have reorder : g • x₀ = x₀ ∘ ⇑(DomMulAct.mk.symm g : Equiv.Perm (Fin n)) :=
    funext fun j ↦ DomMulAct.smul_apply g x₀ j
  rw [reorder]
  exact (Equiv.Perm.ofFn_comp_perm (DomMulAct.mk.symm g) x₀).count_eq i

/-- Words with the same histogram differ by a permutation of their
coordinates. -/
private theorem mem_coordinatePermutationOrbit_of_tupleCount_eq
    (x x₀ : Fin n → Fin m) (hx : wordHistogram x = wordHistogram x₀) :
    x ∈ MulAction.orbit ((Equiv.Perm (Fin n))ᵈᵐᵃ) x₀ := by
  classical
  have hcard :
      ∀ i : Fin m, Fintype.card {j // x j = i} = Fintype.card {j // x₀ j = i} := by
    intro i
    -- Proof comment: equal histograms mean the color fibers of `x` and `x₀` have the same size.
    rw [← wordHistogram_eq_card_fiber, ← wordHistogram_eq_card_fiber]
    exact congrArg (fun f => f i) hx
  let e : ∀ i : Fin m, {j // x j = i} ≃ {j // x₀ j = i} := fun i ↦
    Classical.choice (Fintype.card_eq.mp (hcard i))
  let σFun : Fin n → Fin n := fun j ↦ (e (x j) ⟨j, rfl⟩).1
  let σInv : Fin n → Fin n := fun j ↦ ((e (x₀ j)).symm ⟨j, rfl⟩).1
  have hσFun_eq :
      ∀ {j : Fin n} {i : Fin m} (h : x j = i), σFun j = (e i ⟨j, h⟩).1 := by
    intro j i h
    subst h
    rfl
  have hσInv_eq :
      ∀ {j : Fin n} {i : Fin m} (h : x₀ j = i), σInv j = ((e i).symm ⟨j, h⟩).1 := by
    intro j i h
    subst h
    rfl
  have hLeft : Function.LeftInverse σInv σFun := by
    intro j
    -- Proof comment: by construction, `σFun` sends the `x`-fiber of `j` to the corresponding
    -- `x₀`-fiber, and `σInv` applies the inverse equivalence on that same fiber.
    rw [hσInv_eq ((e (x j) ⟨j, rfl⟩).2)]
    exact congrArg Subtype.val ((e (x j)).left_inv ⟨j, rfl⟩)
  have hRight : Function.RightInverse σInv σFun := by
    intro j
    -- Proof comment: the same fiberwise inverse argument proves the opposite composition is the
    -- identity as well.
    rw [hσFun_eq (((e (x₀ j)).symm ⟨j, rfl⟩).2)]
    exact congrArg Subtype.val (((e (x₀ j)).symm).left_inv ⟨j, rfl⟩)
  let sigmaPerm : Equiv.Perm (Fin n) :=
    ⟨σFun, σInv, hLeft, hRight⟩
  refine MulAction.mem_orbit_iff.mpr ?_
  refine ⟨DomMulAct.mk sigmaPerm, ?_⟩
  ext j
  -- Proof comment: the assembled permutation sends each coordinate of `x` to a coordinate of
  -- `x₀` carrying the same color.
  simpa [sigmaPerm, σFun, DomMulAct.smul_apply] using congrArg Fin.val ((e (x j) ⟨j, rfl⟩).2)

/-- The stabilizer of a word under coordinate permutations has
cardinality `∏ i, (wordHistogram x i)!`. -/
private theorem coordinatePermutationStabilizerCard_eq_prodFactorial
    (x : Fin n → Fin m) :
    Nat.card (MulAction.stabilizer ((Equiv.Perm (Fin n))ᵈᵐᵃ) x) =
      ∏ i, Nat.factorial (wordHistogram x i) := by
  classical
  have hcard :
      Nat.card (MulAction.stabilizer ((Equiv.Perm (Fin n))ᵈᵐᵃ) x) =
        ∏ i ∈ Finset.univ.image x, Nat.factorial (wordHistogram x i) := by
    -- Proof comment: rewrite the stabilizer as the subtype of permutations preserving `x`, then
    -- apply the dedicated `DomMulAct.stabilizer_card'` theorem.
    rw [Nat.card_congr
        ((DomMulAct.mk.symm : ((Equiv.Perm (Fin n))ᵈᵐᵃ) ≃ Equiv.Perm (Fin n)).subtypeEquiv
          (p := fun g ↦ g ∈ MulAction.stabilizer ((Equiv.Perm (Fin n))ᵈᵐᵃ) x)
          (q := fun g : Equiv.Perm (Fin n) ↦ x ∘ g = x)
          (fun g ↦ DomMulAct.mem_stabilizer_iff (f := x) (g := g))),
      Nat.card_eq_fintype_card]
    simpa [Function.comp, ← wordHistogram_eq_card_fiber] using
      (DomMulAct.stabilizer_card' (f := x))
  calc
    Nat.card (MulAction.stabilizer ((Equiv.Perm (Fin n))ᵈᵐᵃ) x) =
        ∏ i ∈ Finset.univ.image x, Nat.factorial (wordHistogram x i) := hcard
    _ = ∏ i, Nat.factorial (wordHistogram x i) := by
      -- Proof comment: colors outside the image contribute `0! = 1`, so the product can be
      -- extended from the image of `x` to all colors.
      exact Finset.prod_subset (by simp) fun i _ hi ↦ by
        simp [tupleCount_eq_zero_of_not_mem_image x hi]

/-- The coordinate permutation orbit of a word with histogram `k` has cardinality
`Nat.multinomial Finset.univ k`. -/
private theorem card_coordinatePermutationOrbit_eq_multinomial
    (x₀ : Fin n → Fin m) (k : Fin m → ℕ) (hx₀ : wordHistogram x₀ = k) :
    Nat.card (MulAction.orbit ((Equiv.Perm (Fin n))ᵈᵐᵃ) x₀) = Nat.multinomial Finset.univ k := by
  classical
  have hk_sum : ∑ i, k i = n := by
    rw [← hx₀]
    exact sum_multinomialCount (fun j (x : Fin n → Fin m) ↦ x j) x₀
  have hgroup : Nat.card ((Equiv.Perm (Fin n))ᵈᵐᵃ) = Nat.factorial n := by
    rw [@Nat.card_eq_fintype_card _ fintypeDomMulActPermFin]
    calc
      _ = Fintype.card (Equiv.Perm (Fin n)) :=
        @Fintype.card_congr _ _ fintypeDomMulActPermFin _
          (DomMulAct.mk : Equiv.Perm (Fin n) ≃ ((Equiv.Perm (Fin n))ᵈᵐᵃ)).symm
      _ = Nat.factorial n := by simpa using (Fintype.card_perm (α := Fin n))
  have horbit :
      Nat.card (MulAction.orbit ((Equiv.Perm (Fin n))ᵈᵐᵃ) x₀) *
          ∏ i, Nat.factorial (wordHistogram x₀ i) = Nat.factorial n := by
    -- Orbit-stabilizer identifies the product of the orbit and stabilizer with the group.
    rw [← coordinatePermutationStabilizerCard_eq_prodFactorial, ← Nat.card_prod]
    exact (Nat.card_congr
      (MulAction.orbitProdStabilizerEquivGroup ((Equiv.Perm (Fin n))ᵈᵐᵃ) x₀)).trans hgroup
  have hmultinomial :
      Nat.multinomial Finset.univ k * ∏ i, Nat.factorial (wordHistogram x₀ i) =
        Nat.factorial n := by
    rw [hx₀, mul_comm]
    simpa [hk_sum] using (Nat.multinomial_spec (s := Finset.univ) (f := k))
  have hpos : 0 < ∏ i, Nat.factorial (wordHistogram x₀ i) :=
    Finset.prod_pos fun i _ ↦ Nat.factorial_pos _
  exact Nat.mul_right_cancel hpos (horbit.trans hmultinomial.symm)

/-- The number of words of length `n` with multiplicities `k` summing to `n` is the
multinomial coefficient `Nat.multinomial Finset.univ k`. -/
theorem card_wordHistogram_fiber (k : Fin m → ℕ) (hk : ∑ i, k i = n) :
    Nat.card {x : Fin n → Fin m // wordHistogram x = k} = Nat.multinomial Finset.univ k := by
  obtain ⟨x₀, hx₀⟩ := exists_word_with_tupleCount k hk
  -- The words with histogram `k` are exactly the coordinate permutations of `x₀`.
  have fiberEquiv :
      {x : Fin n → Fin m // wordHistogram x = k} ≃
        MulAction.orbit ((Equiv.Perm (Fin n))ᵈᵐᵃ) x₀ :=
    Equiv.subtypeEquivRight fun x ↦
      ⟨fun hx ↦ mem_coordinatePermutationOrbit_of_tupleCount_eq x x₀ (hx.trans hx₀.symm),
        fun hx ↦ (tupleCount_eq_of_mem_coordinatePermutationOrbit x x₀ hx).trans hx₀⟩
  exact (Nat.card_congr fiberEquiv).trans (card_coordinatePermutationOrbit_eq_multinomial x₀ k hx₀)

end Fin

namespace ProbabilityTheory

variable {S : Type u} [DecidableEq S]

/-- The number of coordinates of a word `x : Fin n → S` equal to the symbol `a`. -/
def empiricalCount (n : ℕ) (x : Fin n → S) (a : S) : ℕ :=
  Fintype.card {i // x i = a}

/-- On a finite alphabet, the empirical counts sum to the word length. -/
theorem sum_empiricalCount [Fintype S] (n : ℕ) (x : Fin n → S) :
    ∑ a, empiricalCount n x a = n := by
  let f : Fin n → S := x
  have hMapsTo :
      ((Finset.univ : Finset (Fin n)) : Set (Fin n)).MapsTo f (Finset.univ : Finset S) :=
    fun _ _ ↦ Finset.mem_univ _
  -- Proof comment: partition the coordinates by their image under `x`.
  calc
    ∑ a, empiricalCount n x a = ∑ a, (Finset.univ.filter fun i : Fin n ↦ x i = a).card := by
      refine Finset.sum_congr rfl ?_
      intro a _
      exact Fintype.card_subtype (fun i : Fin n ↦ x i = a)
    _ = n := by
      simpa [f] using (Finset.card_eq_sum_card_fiberwise hMapsTo).symm

end ProbabilityTheory

/-- There are at most `(n + 1)^m` histograms on `Fin m` with total count `n`. -/
theorem Fin.card_histograms_le (m n : ℕ) :
    Nat.card {ℓ : Fin m → ℕ // ∑ i, ℓ i = n} ≤ (n + 1) ^ m := by
  classical
  let f : {ℓ : Fin m → ℕ // ∑ i, ℓ i = n} → (Fin m → Fin (n + 1)) := fun ℓ i ↦
    ⟨ℓ.1 i, by
      have hle : ℓ.1 i ≤ ∑ j : Fin m, ℓ.1 j := by
        simpa using (Finset.single_le_sum (fun j _ ↦ Nat.zero_le _) (by simp : i ∈ Finset.univ))
      exact Nat.lt_succ_iff.mpr (hle.trans (by simp [ℓ.2]))⟩
  have hf : Function.Injective f := by
    intro ℓ₁ ℓ₂ h
    apply Subtype.ext
    funext i
    simpa [f] using congrArg Fin.val (congrFun h i)
  simpa [Nat.card_eq_fintype_card (α := Fin m → Fin (n + 1))] using
    Nat.card_le_card_of_injective f hf
