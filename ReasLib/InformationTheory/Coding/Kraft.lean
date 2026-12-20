/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.InformationTheory.Coding.PrefixCode
import Batteries.Data.Nat.Lemmas
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.InformationTheory.Coding.KraftMcMillan
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NthRewrite
import Mathlib.Tactic.Positivity

/-!
# Kraft's inequality and its converse

For a finite prefix code over an alphabet of size `b ≥ 2`, the sum of
`b⁻ˡ` over codewords of length `l` is at most one. Conversely, any
finite family of natural-number lengths satisfying this bound can be
realized by a prefix code with exactly those lengths. The construction
packs disjoint intervals whose sizes are powers of the radix and reads
their positions in base `b`. Both results are specialized to binary codes.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 5.
-/

public section

open scoped BigOperators

namespace InformationTheory.PrefixCode

variable {E : Type*}

/-- If a prefix code over any alphabet contains the empty word, then
the source alphabet is subsingleton. -/
private theorem subsingleton_of_empty_codeword {α : Type*} (C : PrefixCode α E) {e₀ : E}
    (he₀ : C.encode e₀ = []) : Subsingleton E := by
  -- Any second symbol would have its codeword extending the empty word,
  -- contradicting prefix-freeness.
  refine ⟨fun e₁ e₂ ↦ ?_⟩
  have hone : ∀ e : E, e = e₀ := by
    intro e
    by_contra hne
    have hempty : C.encode e₀ <+: C.encode e := by
      simp [he₀]
    exact (C.prefix_free (fun h ↦ hne h.symm)) hempty
  simp [hone e₁, hone e₂]

/-- The source-indexed Kraft sum of a finite prefix code over `Fin b` is at most one
when the radix `b` is at least two. -/
theorem kraft_sum_le_one [Fintype E]
    (b : ℕ) (hb : 2 ≤ b) (C : PrefixCode (Fin b) E) :
    ∑ e : E, ((1 / b : ℝ) ^ (C.encode e).length) ≤ 1 := by
  classical
  by_cases hε : ∃ e, C.encode e = []
  · obtain ⟨e₀, he₀⟩ := hε
    have hsub := subsingleton_of_empty_codeword C he₀
    rw [Finset.sum_eq_single e₀, he₀]
    · simp
    · intro e _ hne
      exact (hne (@Subsingleton.elim E hsub e e₀)).elim
    · simp
  · have hnonempty : ∀ e, C.encode e ≠ [] := fun e he ↦ hε ⟨e, he⟩
    have hud :
        IsUniquelyDecodable
          ((Finset.image C.encode (Finset.univ : Finset E) : Finset (List (Fin b))) :
            Set (List (Fin b))) := by
      simpa using C.uniquelyDecodable hnonempty
    have hdigit : Nonempty (Fin b) := ⟨⟨0, lt_of_lt_of_le zero_lt_two hb⟩⟩
    have hk := @IsUniquelyDecodable.finsetSum_one_div_card_pow_length_le_one (Fin b) _ _ hdigit hud
    -- Reindex the Kraft sum from distinct codewords back to the source alphabet.
    rw [Finset.sum_image C.injective.injOn] at hk
    simpa [Fintype.card_fin] using hk

/-- The source-indexed Kraft sum of a finite binary prefix code is at most one. -/
theorem binary_kraft_sum_le_one [Fintype E] (C : PrefixCode Bool E) :
    ∑ e : E, ((1 / 2 : ℝ) ^ (C.encode e).length) ≤ 1 := by
  simpa using kraft_sum_le_one 2 le_rfl (C.mapAlphabet finTwoEquiv.symm)

/-- `digitString b l n` is the fixed-length big-endian base-`b`
expansion of `n`, padded with leading zeros up to length `l`. -/
private def digitString (b l n : ℕ) : List ℕ :=
  (Nat.digitsAppend b l n).reverse

/-- A fixed-length base-`b` digit string has the prescribed length
whenever the represented number fits into `l` digits. -/
private theorem digitString_length (b : ℕ) (hb : 2 ≤ b) {l n : ℕ} (hn : n < b ^ l) :
    (digitString b l n).length = l := by
  -- Reverse does not change the padded digit-string length.
  have hb' : 1 < b := lt_of_lt_of_le one_lt_two hb
  simpa [digitString] using Nat.length_digitsAppend hb' l hn

/-- Every digit occurring in `digitString b l n` lies in
`{0, ..., b - 1}`. -/
private theorem digitString_digit_lt (b : ℕ) (hb : 2 ≤ b) {l n d : ℕ}
    (hd : d ∈ digitString b l n) : d < b := by
  -- Reverse preserves membership, so the bound comes from `Nat.digitsAppend`.
  have hb' : 1 < b := lt_of_lt_of_le one_lt_two hb
  have hd' : d ∈ Nat.digitsAppend b l n := by
    simpa [digitString] using List.mem_reverse.mp hd
  exact Nat.lt_of_mem_digitsAppend hb' l d hd'

/-- Splitting a padded little-endian base-`b` digit expansion at a
suffix length corresponds to quotient and remainder by `b ^ m`. -/
private theorem digitsAppend_split (b : ℕ) (hb : 2 ≤ b) (n m x : ℕ)
    (hx : x < b ^ (n + m)) :
    Nat.digitsAppend b (n + m) x =
      Nat.digitsAppend b m (x % b ^ m) ++ Nat.digitsAppend b n (x / b ^ m) := by
  -- Compare both sides after decoding them with `Nat.ofDigits` on the fixed-length digit space.
  have hb' : 1 < b := lt_of_lt_of_le one_lt_two hb
  have hb_pos : 0 < b := lt_of_lt_of_le zero_lt_two hb
  have hmod : x % b ^ m < b ^ m := Nat.mod_lt _ (pow_pos hb_pos _)
  have hdiv : x / b ^ m < b ^ n := by
    rw [Nat.div_lt_iff_lt_mul (pow_pos hb_pos m)]
    simpa [Nat.pow_add, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using hx
  apply (Nat.injOn_ofDigits hb' (n + m))
  · refine ⟨Nat.length_digitsAppend hb' (n + m) hx, ?_⟩
    intro d hd
    exact Nat.lt_of_mem_digitsAppend hb' (n + m) d hd
  · refine ⟨?_, ?_⟩
    · rw [List.length_append]
      rw [Nat.length_digitsAppend hb' m hmod, Nat.length_digitsAppend hb' n hdiv]
      omega
    · intro d hd
      rw [List.mem_append] at hd
      rcases hd with hd | hd
      · exact Nat.lt_of_mem_digitsAppend hb' m d hd
      · exact Nat.lt_of_mem_digitsAppend hb' n d hd
  · -- Decode both sides and use `x = x % b^m + b^m * (x / b^m)`.
    calc
      Nat.ofDigits b (Nat.digitsAppend b (n + m) x) = x := by
        exact (Nat.setInvOn_digitsAppend_ofDigits hb' (n + m)).2 hx
      _ = x % b ^ m + b ^ m * (x / b ^ m) := by
        symm
        exact Nat.mod_add_div x (b ^ m)
      _ = Nat.ofDigits b
            (Nat.digitsAppend b m (x % b ^ m) ++ Nat.digitsAppend b n (x / b ^ m)) := by
        rw [Nat.ofDigits_append, Nat.length_digitsAppend hb' m hmod,
          (Nat.setInvOn_digitsAppend_ofDigits hb' m).2 hmod,
          (Nat.setInvOn_digitsAppend_ofDigits hb' n).2 hdiv]

/-- Splitting a big-endian fixed-length base-`b` digit string into a
prefix and suffix corresponds to quotient and remainder by the appropriate power of `b`. -/
private theorem digitString_split (b : ℕ) (hb : 2 ≤ b) (n m x : ℕ)
    (hx : x < b ^ (n + m)) :
    digitString b (n + m) x =
      digitString b n (x / b ^ m) ++ digitString b m (x % b ^ m) := by
  -- Reverse the little-endian split so the quotient becomes the big-endian prefix.
  simpa [digitString, List.reverse_append] using congrArg List.reverse
    (digitsAppend_split b hb n m x hx)

/-- Fixed-length base-`b` digit strings are injective on numbers that
fit into the chosen length. -/
private theorem digitString_injective (b : ℕ) (hb : 2 ≤ b) {l x y : ℕ}
    (hx : x < b ^ l) (hy : y < b ^ l) (hxy : digitString b l x = digitString b l y) : x = y := by
  -- Decode the reversed padded digit strings with `Nat.ofDigits`.
  have hdigits : Nat.digitsAppend b l x = Nat.digitsAppend b l y := by
    simpa [digitString] using congrArg List.reverse hxy
  exact (Nat.bijOn_digitsAppend (one_lt_two.trans_le hb) l).2.1 hx hy hdigits

/-- Coerce a natural digit to `Fin b`, sending out-of-range values to
`0`. On the codewords built below, only the in-range branch is used. -/
private def digitToFin (b : ℕ) (hb : 0 < b) (d : ℕ) : Fin b :=
  if hd : d < b then ⟨d, hd⟩ else ⟨0, hb⟩

/-- Mapping admissible digits through `digitToFin` and then reading
their values recovers the original list. -/
private theorem map_val_map_digitToFin_eq (b : ℕ) (hb : 0 < b) {L : List ℕ}
    (hL : ∀ d ∈ L, d < b) :
    List.map Fin.val (List.map (digitToFin b hb) L) = L := by
  -- The fallback branch of `digitToFin` never occurs on a valid base-`b` digit list.
  induction L with
  | nil => rfl
  | cons d tl ih =>
      have hd : d < b := hL d (by simp)
      have htl : ∀ x ∈ tl, x < b := by
        intro x hx
        exact hL x (by simp [hx])
      simp [digitToFin, hd, ih htl]

/-- A finite family of base-`b` lengths satisfying Kraft's inequality
can be realized by a `Fin b` prefix code with exactly those codeword lengths. -/
theorem exists_of_kraft_sum_le_one [Fintype E]
    (b : ℕ) (hb : 2 ≤ b) (ℓ : E → ℕ) (hKraft : ∑ e : E, ((1 / b : ℝ) ^ ℓ e) ≤ 1) :
    ∃ C : PrefixCode (Fin b) E, ∀ e, (C.encode e).length = ℓ e := by
  classical
  -- Allocate aligned blocks at a common depth, then encode their indices as words.
  have hb' : 1 < b := lt_of_lt_of_le one_lt_two hb
  have hb_pos : 0 < b := lt_of_lt_of_le zero_lt_two hb
  let N : ℕ := Finset.univ.sup ℓ
  let index : E → Fin (Fintype.card E) := Fintype.equivFin E
  let precedes : E → E → Prop := fun e₁ e₂ ↦
    ℓ e₁ < ℓ e₂ ∨ (ℓ e₁ = ℓ e₂ ∧ index e₁ < index e₂)
  let predecessors : E → Finset E := fun e ↦ Finset.univ.filter fun e' ↦ precedes e' e
  let blockWidth : E → ℕ := fun e ↦ b ^ (N - ℓ e)
  let blockIndex : E → ℕ := fun e ↦ Finset.sum (predecessors e) fun x ↦ b ^ (ℓ e - ℓ x)
  let blockStart : E → ℕ := fun e ↦ blockIndex e * blockWidth e
  let totalWidth : ℕ := ∑ e : E, blockWidth e
  have hlength_le : ∀ e : E, ℓ e ≤ N := by
    intro e
    exact Finset.le_sup (Finset.mem_univ e)
  have hprecedes_irrefl : ∀ e : E, ¬ precedes e e := by
    intro e he
    rcases he with hlt | ⟨heq, hlt⟩
    · exact lt_irrefl _ hlt
    · exact lt_irrefl _ hlt
  have hprecedes_trans : ∀ {e₁ e₂ e₃ : E}, precedes e₁ e₂ → precedes e₂ e₃ → precedes e₁ e₃ := by
    intro e₁ e₂ e₃ h₁₂ h₂₃
    rcases h₁₂ with h₁₂ | ⟨h₁₂, hidx₁₂⟩
    · rcases h₂₃ with h₂₃ | ⟨h₂₃, _⟩
      · exact Or.inl (lt_trans h₁₂ h₂₃)
      · exact Or.inl (h₁₂.trans_le h₂₃.le)
    · rcases h₂₃ with h₂₃ | ⟨h₂₃, hidx₂₃⟩
      · exact Or.inl (h₁₂.le.trans_lt h₂₃)
      · exact Or.inr ⟨h₁₂.trans h₂₃, lt_trans hidx₁₂ hidx₂₃⟩
  have hprecedes_total : ∀ {e₁ e₂ : E}, e₁ ≠ e₂ → precedes e₁ e₂ ∨ precedes e₂ e₁ := by
    intro e₁ e₂ hne
    by_cases hlt : ℓ e₁ < ℓ e₂
    · exact Or.inl (Or.inl hlt)
    · by_cases hgt : ℓ e₂ < ℓ e₁
      · exact Or.inr (Or.inl hgt)
      · have hlen : ℓ e₁ = ℓ e₂ := by
          exact le_antisymm (le_of_not_gt hgt) (le_of_not_gt hlt)
        have hidx_ne : index e₁ ≠ index e₂ := by
          intro hidx
          exact hne ((Fintype.equivFin E).injective hidx)
        exact (lt_or_gt_of_ne hidx_ne).elim
          (fun hidx ↦ Or.inl (Or.inr ⟨hlen, hidx⟩))
          (fun hidx ↦ Or.inr (Or.inr ⟨hlen.symm, hidx⟩))
  have hblockStart_sum :
      ∀ e : E, blockStart e = Finset.sum (predecessors e) fun e' ↦ blockWidth e' := by
    intro e
    -- Each predecessor contributes one aligned base-`b` block at common depth `N`.
    dsimp [blockStart, blockIndex]
    simp only [blockWidth]
    rw [mul_comm, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e' he'
    have hpred : precedes e' e := (Finset.mem_filter.mp he').2
    have hle : ℓ e' ≤ ℓ e := by
      rcases hpred with hlt | ⟨heq, _⟩
      · exact hlt.le
      · exact heq.le
    have hlen_le_N : ℓ e ≤ N := hlength_le e
    calc
      b ^ (N - ℓ e) * b ^ (ℓ e - ℓ e') = b ^ ((N - ℓ e) + (ℓ e - ℓ e')) := by
        rw [← Nat.pow_add]
      _ = b ^ (N - ℓ e') := by
        congr
        omega
      _ = blockWidth e' := by
        simp [blockWidth]
  have htotalWidth_nat : totalWidth ≤ b ^ N := by
    -- Multiply the Kraft inequality by `b ^ N` and rewrite the terms as block widths.
    have hb_ne : (b : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.ne_of_gt hb_pos)
    have hterm : ∀ e : E, ((1 / b : ℝ) ^ ℓ e) * (b : ℝ) ^ N = (blockWidth e : ℝ) := by
      intro e
      have hle : ℓ e ≤ N := hlength_le e
      calc
        ((1 / b : ℝ) ^ ℓ e) * (b : ℝ) ^ N = (1 / (b : ℝ) ^ ℓ e) * (b : ℝ) ^ N := by
          rw [one_div_pow]
        _ = (((b : ℝ) ^ ℓ e)⁻¹) * (b : ℝ) ^ N := by
          simp [one_div]
        _ = (b : ℝ) ^ (N - ℓ e) := by
          rw [mul_comm, ← pow_sub₀ (b : ℝ) hb_ne hle]
        _ = (blockWidth e : ℝ) := by
          simp [blockWidth]
    have hscaled := mul_le_mul_of_nonneg_right hKraft (by positivity : 0 ≤ (b : ℝ) ^ N)
    have hreal : (totalWidth : ℝ) ≤ (b : ℝ) ^ N := by
      calc
        (totalWidth : ℝ) = ∑ e : E, (blockWidth e : ℝ) := by
          simp [totalWidth]
        _ = ∑ e : E, (((1 / b : ℝ) ^ ℓ e) * (b : ℝ) ^ N) := by
          apply Finset.sum_congr rfl
          intro e he
          rw [hterm e]
        _ = (∑ e : E, ((1 / b : ℝ) ^ ℓ e)) * (b : ℝ) ^ N := by
          rw [Finset.sum_mul]
        _ ≤ 1 * (b : ℝ) ^ N := hscaled
        _ = (b : ℝ) ^ N := by ring
    exact_mod_cast hreal
  have hstart_step : ∀ {e₁ e₂ : E}, precedes e₁ e₂ →
      blockStart e₁ + blockWidth e₁ ≤ blockStart e₂ := by
    intro e₁ e₂ h₁₂
    -- Every earlier block of `e₁`, together with `e₁` itself, also sits before `e₂`.
    have hsubset : insert e₁ (predecessors e₁) ⊆ predecessors e₂ := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h₁₂⟩
      · exact Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hprecedes_trans (Finset.mem_filter.mp hx).2 h₁₂⟩
    have hsum_le :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (f := fun x ↦ blockWidth x) hsubset fun x _ _ ↦ Nat.zero_le (blockWidth x)
    have hnot_mem : e₁ ∉ predecessors e₁ := by
      intro he
      exact hprecedes_irrefl e₁ (Finset.mem_filter.mp he).2
    calc
      blockStart e₁ + blockWidth e₁ =
          blockWidth e₁ + Finset.sum (predecessors e₁) fun x ↦ blockWidth x := by
        rw [hblockStart_sum, add_comm]
      _ = Finset.sum (insert e₁ (predecessors e₁)) fun x ↦ blockWidth x := by
        rw [Finset.sum_insert hnot_mem]
      _ ≤ Finset.sum (predecessors e₂) fun x ↦ blockWidth x := hsum_le
      _ = blockStart e₂ := (hblockStart_sum e₂).symm
  have hstartSucc_le_total : ∀ e : E, blockStart e + blockWidth e ≤ totalWidth := by
    intro e
    -- The current block and all earlier blocks belong to the full common-depth partition.
    have hsubset : insert e (predecessors e) ⊆ Finset.univ := by
      intro x hx
      simp
    have hsum_le :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (f := fun x ↦ blockWidth x) hsubset fun x _ _ ↦ Nat.zero_le (blockWidth x)
    have hnot_mem : e ∉ predecessors e := by
      intro he
      exact hprecedes_irrefl e (Finset.mem_filter.mp he).2
    calc
      blockStart e + blockWidth e =
          blockWidth e + Finset.sum (predecessors e) fun x ↦ blockWidth x := by
        rw [hblockStart_sum, add_comm]
      _ = Finset.sum (insert e (predecessors e)) fun x ↦ blockWidth x := by
        rw [Finset.sum_insert hnot_mem]
      _ ≤ Finset.sum Finset.univ fun x ↦ blockWidth x := hsum_le
      _ = totalWidth := by simp [totalWidth]
  have hblockIndex_lt : ∀ e : E, blockIndex e < b ^ ℓ e := by
    intro e
    -- The block for `e` must fit into the `b ^ N` leaves at depth `N`.
    have hfit : blockStart e + blockWidth e ≤ b ^ N :=
      le_trans (hstartSucc_le_total e) htotalWidth_nat
    have hrewrite : blockStart e + blockWidth e = (blockIndex e + 1) * blockWidth e := by
      simpa [blockStart] using (Nat.add_mul (blockIndex e) 1 (blockWidth e)).symm
    have hpow : b ^ N = (b ^ ℓ e) * blockWidth e := by
      have hlen_le_N : ℓ e ≤ N := hlength_le e
      simp only [blockWidth]
      rw [← Nat.pow_add]
      rw [Nat.add_comm, Nat.sub_add_cancel hlen_le_N]
    have hle : blockIndex e + 1 ≤ b ^ ℓ e := by
      apply Nat.le_of_mul_le_mul_right
      · simpa [hrewrite, hpow] using hfit
      · simp [blockWidth, hb_pos]
    exact Nat.lt_of_succ_le hle
  let encodeNat : E → List ℕ := fun e ↦ digitString b (ℓ e) (blockIndex e)
  let encode : E → List (Fin b) := fun e ↦ List.map (digitToFin b hb_pos) (encodeNat e)
  have hencodeNat_length : ∀ e : E, (encodeNat e).length = ℓ e := by
    intro e
    exact digitString_length b hb (hblockIndex_lt e)
  have hencodeNat_digit_lt : ∀ e : E, ∀ d ∈ encodeNat e, d < b := by
    intro e d hd
    exact digitString_digit_lt b hb hd
  have hencode_val : ∀ e : E, List.map Fin.val (encode e) = encodeNat e := by
    intro e
    exact map_val_map_digitToFin_eq b hb_pos (hencodeNat_digit_lt e)
  have hprefix_forces_interval : ∀ {e₁ e₂ : E}, encodeNat e₁ <+: encodeNat e₂ →
      blockStart e₂ < blockStart e₁ + blockWidth e₁ := by
    intro e₁ e₂ hprefix
    rcases hprefix with ⟨tail, htail⟩
    have hlen_le : ℓ e₁ ≤ ℓ e₂ := by
      have hlen := congrArg List.length htail
      rw [List.length_append, hencodeNat_length e₁, hencodeNat_length e₂] at hlen
      omega
    let d : ℕ := ℓ e₂ - ℓ e₁
    have hd : ℓ e₂ = ℓ e₁ + d := by
      simp [d, Nat.add_sub_of_le hlen_le]
    have hdiv_bound : blockIndex e₂ / b ^ d < b ^ ℓ e₁ := by
      rw [Nat.div_lt_iff_lt_mul (pow_pos hb_pos d)]
      calc
        blockIndex e₂ < b ^ ℓ e₂ := hblockIndex_lt e₂
        _ = b ^ (ℓ e₁ + d) := by simp [hd]
        _ = b ^ ℓ e₁ * b ^ d := by rw [Nat.pow_add]
    have htake :
        digitString b (ℓ e₁) (blockIndex e₁) = digitString b (ℓ e₁) (blockIndex e₂ / b ^ d) := by
      -- Compare the first `ℓ e₁` digits of the two decompositions of `encodeNat e₂`.
      have hsplit :
          encodeNat e₂ =
            digitString b (ℓ e₁) (blockIndex e₂ / b ^ d) ++
              digitString b d (blockIndex e₂ % b ^ d) := by
        simpa [encodeNat, hd] using
          (digitString_split b hb (ℓ e₁) d (blockIndex e₂)
            (by simpa [hd] using hblockIndex_lt e₂))
      have htake_left :
          List.take (ℓ e₁) (encodeNat e₂) = encodeNat e₁ := by
        rw [← htail, ← hencodeNat_length e₁]
        exact List.take_left
      have htake_right :
          List.take (ℓ e₁) (encodeNat e₂) =
            digitString b (ℓ e₁) (blockIndex e₂ / b ^ d) := by
        have hlen_div :
            (digitString b (ℓ e₁) (blockIndex e₂ / b ^ d)).length = ℓ e₁ :=
          digitString_length b hb hdiv_bound
        nth_rewrite 1 [← hlen_div]
        rw [hsplit]
        exact List.take_left
      simpa [encodeNat] using htake_left.symm.trans htake_right
    have hquot : blockIndex e₁ = blockIndex e₂ / b ^ d :=
      digitString_injective b hb (hblockIndex_lt e₁)
        hdiv_bound
        htake
    have hdiv_lt : blockIndex e₂ < (blockIndex e₁ + 1) * b ^ d := by
      rw [hquot]
      exact (Nat.div_lt_iff_lt_mul (pow_pos hb_pos d)).1 (Nat.lt_succ_self _)
    calc
      blockStart e₂ = blockIndex e₂ * b ^ (N - ℓ e₂) := by
        simp [blockStart, blockWidth]
      _ < ((blockIndex e₁ + 1) * b ^ d) * b ^ (N - ℓ e₂) := by
        exact (Nat.mul_lt_mul_right (pow_pos hb_pos _)).2 hdiv_lt
      _ = (blockIndex e₁ + 1) * b ^ (N - ℓ e₁) := by
        have hlen₂_le_N : ℓ e₂ ≤ N := hlength_le e₂
        have hexp : d + (N - ℓ e₂) = N - ℓ e₁ := by
          omega
        rw [Nat.mul_assoc, ← Nat.pow_add, hexp]
      _ = blockStart e₁ + blockWidth e₁ := by
        simpa [blockStart, blockWidth] using
          (Nat.add_mul (blockIndex e₁) 1 (b ^ (N - ℓ e₁)))
  refine ⟨{ encode := encode, prefix_free := ?_ }, ?_⟩
  · intro e₁ e₂ hne hprefix
    -- Reflect the `Fin b`-valued prefix back to natural digits
    -- and apply the interval argument there.
    have hprefix_nat : encodeNat e₁ <+: encodeNat e₂ := by
      rcases hprefix with ⟨tail, htail⟩
      refine ⟨List.map Fin.val tail, ?_⟩
      have htail' := congrArg (List.map Fin.val) htail
      rw [List.map_append, hencode_val e₁, hencode_val e₂] at htail'
      exact htail'
    have horder := hprecedes_total hne
    rcases horder with h₁₂ | h₂₁
    · exact (not_lt_of_ge (hstart_step h₁₂)) (hprefix_forces_interval hprefix_nat)
    · rcases h₂₁ with hlt | ⟨hlen, hidx⟩
      · rcases hprefix_nat with ⟨tail, htail⟩
        have hlen_le : ℓ e₁ ≤ ℓ e₂ := by
          have hlen' := congrArg List.length htail
          rw [List.length_append, hencodeNat_length e₁, hencodeNat_length e₂] at hlen'
          omega
        exact (not_lt_of_ge hlen_le) hlt
      · have hsameLength : ℓ e₁ = ℓ e₂ := hlen.symm
        have hprefix_eq : encodeNat e₁ = encodeNat e₂ := by
          rcases hprefix_nat with ⟨tail, htail⟩
          have htail_nil : tail = [] := by
            have htail_length : tail.length = 0 := by
              have hlengths := congrArg List.length htail
              rw [List.length_append, hencodeNat_length e₁,
                hencodeNat_length e₂, hsameLength] at hlengths
              omega
            exact List.eq_nil_iff_length_eq_zero.2 htail_length
          simpa [htail_nil] using htail
        have hindex_eq : blockIndex e₁ = blockIndex e₂ := by
          apply digitString_injective b hb
          · simpa [hsameLength] using hblockIndex_lt e₁
          · simpa [hsameLength] using hblockIndex_lt e₂
          · simpa [encodeNat, hsameLength] using hprefix_eq
        have hstart_eq : blockStart e₁ = blockStart e₂ := by
          simp [blockStart, blockWidth, hsameLength, hindex_eq]
        have hstrict : blockStart e₂ < blockStart e₁ := by
          have hpos : 0 < blockWidth e₂ := by
            simp [blockWidth, hb_pos]
          exact lt_of_lt_of_le (Nat.lt_add_of_pos_right hpos)
            (hstart_step (Or.inr ⟨hlen, hidx⟩))
        exact (lt_irrefl _) (hstart_eq ▸ hstrict)
  · intro e
    simp [encode, hencodeNat_length e]

/-- `bitString n x` is the fixed-length big-endian binary expansion of
`x`, truncated to `n` bits. -/
private def bitString (n x : ℕ) : List Bool :=
  List.ofFn fun i : Fin n ↦ x.testBit (n - 1 - i)

/-- `bitString n x` always has length `n`. -/
private theorem bitString_length (n x : ℕ) : (bitString n x).length = n := by
  simp [bitString]

/-- splitting a fixed-length big-endian word into a high-bit prefix and a
low-bit suffix corresponds to shifting right by the suffix length. -/
private theorem bitString_add (n m x : ℕ) :
    bitString (n + m) x = bitString n (x >>> m) ++ bitString m x := by
  -- Rewrite the `n + m` bits as the first `n` high bits followed by the last `m` low bits.
  unfold bitString
  rw [List.ofFn_add]
  congr 1
  · apply List.ext_getElem
    · simp
    · intro i hi₁ hi₂
      have hi : i < n := by simpa using hi₂
      have hidx : n + m - 1 - i = m + (n - 1 - i) := by omega
      simp [List.getElem_ofFn, Nat.testBit_shiftRight, hidx]
  · apply List.ext_getElem
    · simp
    · intro i hi₁ hi₂
      have hi : i < m := by simpa using hi₂
      have hidx : n + m - 1 - (n + i) = m - 1 - i := by omega
      simp [List.getElem_ofFn, hidx]

/-- `decodeBitString n l` reads the first `n` bits of `l` as a
big-endian binary number. -/
private def decodeBitString (n : ℕ) (l : List Bool) : ℕ :=
  Nat.ofBits fun i : Fin n ↦ (l[n - 1 - i]? ).getD false

/-- decoding the fixed-length binary expansion recovers the represented
number modulo `2 ^ n`. -/
private theorem decodeBitString_bitString (n x : ℕ) :
    decodeBitString n (bitString n x) = x % 2 ^ n := by
  -- Reversing the big-endian indexing recovers the usual little-endian `Nat.ofBits` input.
  unfold decodeBitString bitString
  have hbits :
      (fun i : Fin n ↦ ((List.ofFn fun j : Fin n ↦ x.testBit (n - 1 - j))[n - 1 - i]? ).getD false) =
        fun i : Fin n ↦ x.testBit i := by
    funext i
    have hi : n - 1 - i < n := by omega
    rw [List.getElem?_eq_getElem (by simpa using hi), List.getElem_ofFn]
    have hidx : n - 1 - (n - 1 - ↑i) = ↑i := by omega
    simp [hidx]
  rw [hbits]
  simpa using (Nat.ofBits_testBit x n)

/-- the fixed-length big-endian representation is injective on numbers
strictly below `2 ^ n`. -/
private theorem bitString_injective {n x y : ℕ} (hx : x < 2 ^ n) (hy : y < 2 ^ n)
    (hxy : bitString n x = bitString n y) : x = y := by
  -- Decode both equal bitstrings back to naturals and use the size bounds to remove the modulus.
  have hdecode := congrArg (decodeBitString n) hxy
  rw [decodeBitString_bitString, decodeBitString_bitString, Nat.mod_eq_of_lt hx,
    Nat.mod_eq_of_lt hy] at hdecode
  exact hdecode

/-- Every finite binary length family satisfying Kraft's inequality is realized by a binary
prefix code with exactly those lengths. -/
theorem exists_of_binary_kraft_sum_le_one [Fintype E] (ℓ : E → ℕ)
    (hKraft : ∑ e : E, ((1 / 2 : ℝ) ^ ℓ e) ≤ 1) :
    ∃ C : PrefixCode Bool E, ∀ e, (C.encode e).length = ℓ e := by
  obtain ⟨C, hC⟩ := exists_of_kraft_sum_le_one 2 le_rfl ℓ (by simpa using hKraft)
  exact ⟨C.mapAlphabet finTwoEquiv, fun e ↦ (length_encode_mapAlphabet C finTwoEquiv e).trans (hC e)⟩

end InformationTheory.PrefixCode
