/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.InformationTheory.Entropy
public import Mathlib.Data.List.Infix
public import Mathlib.InformationTheory.Coding.UniquelyDecodable
import Mathlib.Tactic.Ring

/-!
# Prefix codes and expected code length

A prefix code assigns a word to each source symbol such that a symbol's
word is never a prefix of a different symbol's word. This implies that
the encoding is injective and, when every codeword is nonempty, that a
concatenation of codewords can be decoded uniquely.

For a finite source alphabet, the expected length is the average of the
codeword lengths weighted by the source probabilities. Relabeling the
code alphabet preserves these lengths. The module expresses binary
expected length as a logarithmic sum of code weights and proves the
base-`b` entropy lower bound under Kraft's inequality.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 5.
-/

@[expose] public section

open scoped BigOperators

namespace InformationTheory

/-- A prefix code assigns a codeword to each symbol so that no codeword
is a prefix of the word assigned to any other symbol. -/
structure PrefixCode (α : Type*) (E : Type*) where
  encode : E → List α
  prefix_free : Pairwise (fun e₁ e₂ ↦ ¬ (encode e₁ <+: encode e₂))

namespace PrefixCode

variable {α E : Type*}

/-- Prefix-freeness forces the encoding map of a prefix code to be injective. -/
theorem injective (C : PrefixCode α E) : Function.Injective C.encode := by
  intro e₁ e₂ hencode
  by_contra hne
  exact (C.prefix_free hne) (hencode ▸ by simp)

/-- The image of a prefix code is uniquely decodable as soon as no codeword is empty. -/
theorem uniquelyDecodable (C : PrefixCode α E) (hε : ∀ e, C.encode e ≠ []) :
    IsUniquelyDecodable (Set.range C.encode) := by
  intro L₁
  induction L₁ with
  | nil =>
      intro L₂ _ h₂ hflat
      cases L₂ with
      | nil => rfl
      | cons w₂ t₂ =>
          rcases h₂ w₂ (by simp) with ⟨e₂, rfl⟩
          simp [hε e₂] at hflat
  | cons w₁ t₁ ih =>
      intro L₂ h₁ h₂ hflat
      rcases h₁ w₁ (by simp) with ⟨e₁, rfl⟩
      cases L₂ with
      | nil =>
          simp [hε e₁] at hflat
      | cons w₂ t₂ =>
          rcases h₂ w₂ (by simp) with ⟨e₂, rfl⟩
          let W := C.encode e₁ ++ t₁.flatten
          have hW : W = C.encode e₂ ++ t₂.flatten := hflat
          have hcompare : C.encode e₁ <+: C.encode e₂ ∨ C.encode e₂ <+: C.encode e₁ := by
            by_cases hlen : (C.encode e₁).length ≤ (C.encode e₂).length
            · left
              have htake₁ : W.take (C.encode e₁).length = C.encode e₁ := by
                simp [W]
              have htake₂ : W.take (C.encode e₂).length = C.encode e₂ := by
                rw [hW]
                simp
              rw [← htake₁, ← htake₂]
              exact (List.take_isPrefix_take).2 (Or.inl hlen)
            · right
              have hlen' : (C.encode e₂).length ≤ (C.encode e₁).length := le_of_not_ge hlen
              have htake₁ : W.take (C.encode e₁).length = C.encode e₁ := by
                simp [W]
              have htake₂ : W.take (C.encode e₂).length = C.encode e₂ := by
                rw [hW]
                simp
              rw [← htake₂, ← htake₁]
              exact (List.take_isPrefix_take).2 (Or.inl hlen')
          have heq : e₁ = e₂ := by
            by_contra hne
            cases hcompare with
            | inl hprefix => exact (C.prefix_free hne) hprefix
            | inr hprefix => exact (C.prefix_free (fun h ↦ hne h.symm)) hprefix
          subst heq
          have htail : t₁.flatten = t₂.flatten := by
            exact (List.append_right_injective (C.encode e₁)) hflat
          have h₁tail : ∀ w ∈ t₁, w ∈ Set.range C.encode := by
            intro w hw
            exact h₁ w (by simp [hw])
          have h₂tail : ∀ w ∈ t₂, w ∈ Set.range C.encode := by
            intro w hw
            exact h₂ w (by simp [hw])
          simpa using congrArg (List.cons (C.encode e₁)) (ih _ h₁tail h₂tail htail)

/-- Relabel a prefix code by applying the alphabet equivalence to each letter of each word. -/
def mapAlphabet {β : Type*} (C : PrefixCode α E) (f : α ≃ β) : PrefixCode β E where
  encode := fun e ↦ (C.encode e).map f
  prefix_free := by
    intro e₁ e₂ hne hprefix
    obtain ⟨tail, htail⟩ := hprefix
    apply C.prefix_free hne
    refine ⟨tail.map f.symm, ?_⟩
    simpa [List.map_append, List.map_map, Function.comp_def] using
      congrArg (List.map f.symm) htail

/-- Encoding after alphabet relabeling maps the equivalence over the original codeword. -/
@[simp] theorem encode_mapAlphabet {β : Type*} (C : PrefixCode α E) (f : α ≃ β) (e : E) :
    (C.mapAlphabet f).encode e = (C.encode e).map f := rfl

/-- Relabeling the alphabet preserves the length of every codeword. -/
@[simp] theorem length_encode_mapAlphabet {β : Type*}
    (C : PrefixCode α E) (f : α ≃ β) (e : E) :
    ((C.mapAlphabet f).encode e).length = (C.encode e).length := by
  rw [encode_mapAlphabet, List.length_map]

variable [Fintype E]

/-- The expected code length is the `p`-weighted sum of the codeword
lengths. -/
noncomputable def expectedLength (C : PrefixCode α E) (p : PMF E) : ℝ :=
  ∑ e : E, (p e).toReal * (C.encode e).length

/-- Unfolding `expectedLength` gives the defining finite sum. -/
@[simp] theorem expectedLength_def (C : PrefixCode α E) (p : PMF E) :
    C.expectedLength p = ∑ e : E, (p e).toReal * (C.encode e).length := rfl

/-- Relabeling the code alphabet preserves expected length for every source law. -/
@[simp] theorem expectedLength_mapAlphabet {β : Type*}
    (C : PrefixCode α E) (f : α ≃ β) (p : PMF E) :
    (C.mapAlphabet f).expectedLength p = C.expectedLength p := by
  simp only [expectedLength_def, length_encode_mapAlphabet]

/-- Using weights `b^{-length}`, the base-`b` logarithmic codeweight sum equals expected length. -/
private theorem expectedLength_eq_neg_sum_mul_logb_codeWeight (b : ℕ) (hb : 2 ≤ b)
    (p : PMF E) (C : PrefixCode α E) :
    C.expectedLength p =
      -∑ e : E, (p e).toReal *
        Real.logb (LogBase.ofNat b hb).val ((1 / b : ℝ) ^ (C.encode e).length) := by
  rw [PrefixCode.expectedLength_def]
  have hself : Real.logb (LogBase.ofNat b hb).val (b : ℝ) = 1 := by
    have hb' : (1 : ℝ) < b := by
      exact_mod_cast (show (1 : ℕ) < b from lt_of_lt_of_le one_lt_two hb)
    exact Real.logb_self_eq_one hb'
  calc
    ∑ e : E, (p e).toReal * (C.encode e).length =
        ∑ e : E,
          -((p e).toReal *
            Real.logb (LogBase.ofNat b hb).val ((1 / b : ℝ) ^ (C.encode e).length)) := by
      apply Finset.sum_congr rfl
      intro e he
      calc
        (p e).toReal * (C.encode e).length = -((p e).toReal * (-(C.encode e).length : ℝ)) := by
          ring
        _ = -((p e).toReal *
            Real.logb (LogBase.ofNat b hb).val ((1 / b : ℝ) ^ (C.encode e).length)) := by
          rw [Real.logb_pow, one_div, Real.logb_inv, hself]
          ring
    _ = -∑ e : E, (p e).toReal *
          Real.logb (LogBase.ofNat b hb).val ((1 / b : ℝ) ^ (C.encode e).length) := by
      rw [← Finset.sum_neg_distrib]

/-- The finite binary cross-entropy sum against the code weights `2^{-length}` equals the
expected length of a binary prefix code. -/
theorem binary_logSum_eq_expectedLength (p : PMF E) (C : PrefixCode Bool E) :
    (-∑ e : E, (p e).toReal * Real.logb 2 ((1 / 2 : ℝ) ^ (C.encode e).length) : ℝ) =
      C.expectedLength p := by
  simpa [LogBase.ofNat] using (expectedLength_eq_neg_sum_mul_logb_codeWeight 2 le_rfl p C).symm

/-- For a finite source alphabet, the base-`b` entropy of `p` is at most the expected length
of the radix-`b` prefix code `C` when `b ≥ 2` and its source-indexed Kraft sum is at most one. -/
theorem entropyInBase_le_expectedLength_of_kraft (b : ℕ) (hb : 2 ≤ b) (p : PMF E)
    (C : PrefixCode (Fin b) E)
    (hkraft : ∑ e : E, (1 / (b : ℝ)) ^ (C.encode e).length ≤ 1) :
    (p.entropyInBase (LogBase.ofNat b hb)).toReal ≤ C.expectedLength p := by
  have hb' : (1 : ℝ) < b := by
    exact_mod_cast (show (1 : ℕ) < b from lt_of_lt_of_le one_lt_two hb)
  have hb_pos : (0 : ℝ) < b := zero_lt_one.trans hb'
  have hweight_pos (e : E) : 0 < (1 / (b : ℝ)) ^ (C.encode e).length := by
    exact pow_pos (div_pos zero_lt_one hb_pos) _
  exact (p.entropyInBase_toReal_le_logSum_of_subprobability (LogBase.ofNat b hb) hb'
    _ hweight_pos hkraft).trans_eq (expectedLength_eq_neg_sum_mul_logb_codeWeight b hb p C).symm

end PrefixCode

end InformationTheory
