module

public import ReasLib.InformationTheory.Entropy
public import Mathlib.Data.List.Infix
import Mathlib.Tactic.Ring

@[expose] public section

open scoped BigOperators

namespace InformationTheory

/-- A prefix code assigns a codeword to each symbol so that no codeword
is a prefix of the word assigned to any other symbol. -/
structure PrefixCode (α : Type*) (E : Type*) where
  encode : E → List α
  prefix_free : Pairwise (fun e₁ e₂ ↦ ¬ (encode e₁ <+: encode e₂))

namespace PrefixCode

variable {α E : Type*} [Fintype E]

/-- The expected code length is the `p`-weighted sum of the codeword
lengths. -/
noncomputable def expectedLength (C : PrefixCode α E) (p : PMF E) : ℝ :=
  ∑ e : E, (p e).toReal * (C.encode e).length

/-- Unfolding `expectedLength` gives the defining finite sum. -/
@[simp] theorem expectedLength_def (C : PrefixCode α E) (p : PMF E) :
    C.expectedLength p = ∑ e : E, (p e).toReal * (C.encode e).length := rfl

/-- For a `b`-adic code, the logarithmic codeweight sum is the
expected code length. -/
private theorem expectedLength_eq_neg_sum_mul_logb_codeWeight (b : ℕ) (hb : 2 ≤ b)
    (p : PMF E) (C : PrefixCode (Fin b) E) :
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
