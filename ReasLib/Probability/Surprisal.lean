/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.Probability.ProbabilityMassFunction.Basic
import Mathlib.Basic.ENNReal.BigOperators

/-!
# Surprisal of symbols and finite words

The surprisal of a symbol is the negative logarithm of its mass under a given PMF,
with value `+∞` at zero mass. A word's probability under the product law is the
product of the masses of its letters, so its negative log probability is the sum
of their surprisals. The same identity is real-valued when every letter lies in
the support of the PMF.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 5.
-/

@[expose] public section

open scoped BigOperators

namespace PMF

universe u v

variable {Ω : Type u} {E : Type v}

noncomputable section

/-- The Shannon information of a symbol with respect to the source law `p`, valued in `EReal` so
zero-probability symbols have infinite information content. -/
def surprisal (p : PMF E) : E → EReal :=
  fun e ↦ -ENNReal.log (p e)

/-- The Shannon information is the negative logarithm of the probability of the observed
symbol in `EReal`. -/
@[simp]
theorem surprisal_apply (p : PMF E) (e : E) :
    surprisal p e = -ENNReal.log (p e) := rfl

/-- On symbols in the support of `p`, the extended-real information content agrees with the usual
real-valued logarithm. -/
theorem surprisal_toReal_eq (p : PMF E) {e : E} (he : e ∈ p.support) :
    (surprisal p e).toReal = -Real.log ((p e).toReal) := by
  -- Proof comment: support membership removes the zero branch of `ENNReal.log`.
  rw [surprisal]
  rw [ENNReal.log_pos_real ((p.mem_support_iff e).1 he) (p.apply_ne_top e)]
  simp

/-- The `ENNReal` product of the masses that `p` assigns to the initial word
`X₁(ω), …, Xₙ(ω)`. For an i.i.d. source with common law `p`, this is the probability
of that word. -/
def prefixProbability (p : PMF E) (X : ℕ → Ω → E) (n : ℕ) : Ω → ENNReal :=
  fun ω ↦ ∏ i : Fin n, p (X (i + 1) ω)

/-- The path probability is the product of the probabilities of the first `n` observed symbols. -/
@[simp]
theorem prefixProbability_apply (p : PMF E) (X : ℕ → Ω → E) (n : ℕ) (ω : Ω) :
    prefixProbability p X n ω = ∏ i : Fin n, p (X (i + 1) ω) := rfl

-- Proof sketch: expand `prefixProbability` and `surprisal`, then use
-- `ENNReal.log_mul_add` to convert the logarithm of the product into a sum of logarithms in
-- `EReal`.
/-- The negative logarithm of the path probability is the sum of the information contents of the
first `n` observed symbols. This remains valid pointwise because zero-probability symbols contribute
`⊤` information content. -/
theorem neg_log_prefixProbability
    (p : PMF E) (X : ℕ → Ω → E) (n : ℕ) (ω : Ω) :
    -ENNReal.log (prefixProbability p X n ω) =
      ∑ i : Fin n, surprisal p (X (i + 1) ω) := by
  rw [prefixProbability, Fin.prod_univ_eq_prod_range (fun i ↦ p (X (i + 1) ω)),
    Fin.sum_univ_eq_sum_range (fun i ↦ surprisal p (X (i + 1) ω))]
  induction n with
  | zero =>
      -- Proof comment: the empty word has probability `1`, so both sides are `0`.
      simp
  | succ n ih =>
      -- Proof comment: split off the final symbol and convert the product logarithm into a sum.
      rw [Finset.prod_range_succ, ENNReal.log_mul_add, Finset.sum_range_succ]
      have hfactor : ENNReal.log (p (X (n + 1) ω)) ≠ ⊤ := by
        simpa only [ne_eq, ENNReal.log_eq_top_iff] using p.apply_ne_top (X (n + 1) ω)
      have hproduct : ENNReal.log (∏ i ∈ Finset.range n, p (X (i + 1) ω)) ≠ ⊤ := by
        simpa only [ne_eq, ENNReal.log_eq_top_iff] using
          (ENNReal.prod_ne_top fun i (_ : i ∈ Finset.range n) ↦ p.apply_ne_top (X (i + 1) ω))
      rw [EReal.neg_add (Or.inr hfactor) (Or.inl hproduct), sub_eq_add_neg, ih]
      rfl

-- Every factor has nonzero real mass on the support, so the logarithm of the real product
-- is the sum of its logarithms.
/-- On words whose letters all lie in the support of `p`, the extended-real path-information
identity reduces to the usual real-valued logarithmic identity. -/
theorem neg_log_prefixProbability_toReal
    (p : PMF E) (X : ℕ → Ω → E) (n : ℕ) (ω : Ω)
    (hsupport : ∀ i : Fin n, X (i + 1) ω ∈ p.support) :
    -Real.log ((prefixProbability p X n ω).toReal) =
      ∑ i : Fin n, (surprisal p (X (i + 1) ω)).toReal := by
  have hmass (i : Fin n) : (p (X (i + 1) ω)).toReal ≠ 0 :=
    ENNReal.toReal_ne_zero.2 ⟨(p.mem_support_iff _).1 (hsupport i), p.apply_ne_top _⟩
  rw [prefixProbability, ENNReal.toReal_prod, Real.log_prod (fun i _ ↦ hmass i),
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ (surprisal_toReal_eq p (hsupport i)).symm

end

end PMF
