/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Error rates and inverse-square-root bounds

An error rate bounds a nonnegative null sequence eventually by a positive
multiple of a comparison sequence, yielding a big-O estimate. The module also
defines power-law bounds at positive indices. An inverse-square-root bound
gives a power-law exponent of one half and sufficient index thresholds for
a prescribed positive tolerance.
-/

@[expose] public section

open Asymptotics Filter

/-- A nonnegative null sequence is a real sequence that is nonnegative at every index
and converges to zero. -/
def IsNonnegNullSequence (r : ℕ → ℝ) : Prop :=
  (∀ N, 0 ≤ r N) ∧ Tendsto r atTop (nhds 0)

namespace IsNonnegNullSequence

variable {r : ℕ → ℝ}

/-- A nonnegative null sequence is nonnegative at every index. -/
theorem nonneg (h : IsNonnegNullSequence r) (N : ℕ) : 0 ≤ r N :=
  h.1 N

/-- A nonnegative null sequence tends to zero as the index tends to infinity. -/
theorem tendsto_zero (h : IsNonnegNullSequence r) : Tendsto r atTop (nhds 0) :=
  h.2

end IsNonnegNullSequence

/-- The error sequence `r` has convergence rate of order `φ` if it is nonnegative,
converges to zero, and is eventually bounded above by a positive constant times `φ`. -/
def HasErrorRate (r φ : ℕ → ℝ) : Prop :=
  IsNonnegNullSequence r ∧ ∃ C > 0, ∀ᶠ N in atTop, r N ≤ C * φ N

namespace HasErrorRate

variable {r φ : ℕ → ℝ}

/-- An error sequence with rate `φ` is a nonnegative null sequence. -/
theorem error (h : HasErrorRate r φ) : IsNonnegNullSequence r :=
  h.1

/-- An error rate gives one positive constant `C` such that `r N ≤ C * φ N` eventually. -/
theorem bound (h : HasErrorRate r φ) :
    ∃ C > 0, ∀ᶠ N in atTop, r N ≤ C * φ N :=
  h.2

/-- A convergence rate of order `φ` yields the asymptotic estimate `r =O[atTop] φ`. -/
-- The signed eventual bound forces `φ` to be eventually nonnegative,
-- because `r` is nonnegative and the comparison constant is positive. Convert the resulting
-- norm bound directly with `IsBigO.of_bound`.
theorem isBigO
    (h : HasErrorRate r φ) :
    r =O[atTop] φ := by
  obtain ⟨C, hC, hbound⟩ := h.bound
  refine IsBigO.of_bound C ?_
  filter_upwards [hbound] with N hN
  have hrN : 0 ≤ r N := h.error.nonneg N
  have hφN : 0 ≤ φ N := nonneg_of_mul_nonneg_right (hrN.trans hN) hC
  simpa [Real.norm_eq_abs, abs_of_nonneg hrN, abs_of_nonneg hφN] using hN

end HasErrorRate

/-- A real sequence `r` has a power-law upper bound if some positive coefficient `c`
and positive real exponent `p` satisfy `r k ≤ c / k^p` at every positive natural index. -/
def HasPowerLawBound (r : ℕ → ℝ) : Prop :=
  ∃ c > 0, ∃ p > 0, ∀ ⦃k : ℕ⦄, 0 < k → r k ≤ c / Real.rpow (k : ℝ) p

/-- A power-law upper bound is equivalent to the existence of a positive real coefficient
and a positive real exponent giving the signed estimate at every positive index. -/
theorem hasPowerLawBound_iff (r : ℕ → ℝ) :
    HasPowerLawBound r ↔
      ∃ c > 0, ∃ p > 0, ∀ ⦃k : ℕ⦄, 0 < k → r k ≤ c / Real.rpow (k : ℝ) p :=
  Iff.rfl

private theorem div_sqrt_le_max_div_sqrt (c : ℝ) (k : ℕ) :
    c / Real.sqrt (k : ℝ) ≤ max c 1 / Real.sqrt (k : ℝ) :=
  div_le_div_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)

/-- If `r k ≤ c / √k` at every positive index, then `r` satisfies a power-law bound
with exponent `1 / 2`. -/
theorem exists_power_law_bound_of_sqrt_bound
    {r : ℕ → ℝ} {c : ℝ}
    (h : ∀ ⦃k : ℕ⦄, 0 < k → r k ≤ c / Real.sqrt (k : ℝ)) :
    HasPowerLawBound r := by
  unfold HasPowerLawBound
  refine ⟨max c 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), (1 / 2 : ℝ), by positivity, ?_⟩
  intro k hk
  refine (h hk).trans ?_
  simpa [Real.sqrt_eq_rpow] using div_sqrt_le_max_div_sqrt c k

namespace IsNonnegNullSequence

variable {r : ℕ → ℝ} {c : ℝ}

/-- For a nonnegative null sequence, a `c / sqrt N` bound at all positive indices gives
the error rate `HasErrorRate r (fun N ↦ 1 / Real.sqrt (N : ℝ))`. -/
theorem hasErrorRate_of_sqrt_bound
    (hr : IsNonnegNullSequence r)
    (h : ∀ ⦃N : ℕ⦄, 0 < N → r N ≤ c / Real.sqrt (N : ℝ)) :
    HasErrorRate r (fun N : ℕ ↦ 1 / Real.sqrt (N : ℝ)) := by
  refine ⟨hr, max c 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
  refine Filter.eventually_atTop.2 ⟨1, fun N hN ↦ ?_⟩
  have hN_pos : 0 < N := Nat.succ_le_iff.mp hN
  refine (h hN_pos).trans ?_
  simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using
    div_sqrt_le_max_div_sqrt c N

end IsNonnegNullSequence

/-- If `r k ≤ c / √k` at every positive index, then for a positive tolerance `ε`,
any positive index `k` at least `(c / ε)^2` satisfies `r k ≤ ε`. -/
theorem sqrt_rate_complexity_bound
    {r : ℕ → ℝ} {c ε : ℝ}
    (h : ∀ ⦃k : ℕ⦄, 0 < k → r k ≤ c / Real.sqrt (k : ℝ))
    (hε : 0 < ε)
    {k : ℕ} (hk : 0 < k)
    (hkComplexity : (c / ε) ^ (2 : ℕ) ≤ (k : ℝ)) :
    r k ≤ ε := by
  have hk_real : 0 < (k : ℝ) := by
    exact_mod_cast hk
  have hsqrt_pos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hk_real
  refine (h hk).trans ?_
  by_cases hc : c ≤ 0
  · have hnonpos : c / Real.sqrt (k : ℝ) ≤ 0 := by
      exact div_nonpos_of_nonpos_of_nonneg hc (Real.sqrt_nonneg _)
    exact hnonpos.trans hε.le
  · have hle_sqrt : c / ε ≤ Real.sqrt (k : ℝ) := by
      have hc_pos : 0 < c := lt_of_not_ge hc
      have hdiv_nonneg : 0 ≤ c / ε := by
        positivity
      have hsq : (c / ε) ^ (2 : ℕ) ≤ (Real.sqrt (k : ℝ)) ^ (2 : ℕ) := by
        simpa [Real.sq_sqrt hk_real.le] using hkComplexity
      exact
        (sq_le_sq₀ hdiv_nonneg (by positivity : 0 ≤ Real.sqrt (k : ℝ))).1 hsq
    exact (div_le_iff₀ hsqrt_pos).2 <| by
      simpa [mul_comm] using (div_le_iff₀ hε).1 hle_sqrt

/-- An inverse-square-root estimate
`gStar N ≤ Real.sqrt (L * (f x0 - fStar) / ω) / Real.sqrt (N + 1)` at every natural
index gives a stopping criterion. For `0 < ε`, if the objective-gap threshold
`L * (f x0 - fStar) / (ω * ε^2)` is at most `N + 1`, then `gStar N ≤ ε`. -/
theorem le_tol_of_sqrt_rate_bound
    {α : Type*} {f : α → ℝ} {x0 : α} {gStar : ℕ → ℝ} {L ω fStar : ℝ}
    (hRate :
      ∀ N : ℕ,
        gStar N ≤
          Real.sqrt ((L * (f x0 - fStar)) / ω) / Real.sqrt ((N : ℝ) + 1))
    {N : ℕ} {ε : ℝ}
    (hε : 0 < ε)
    (hN : (L * (f x0 - fStar)) / (ω * ε ^ (2 : ℕ)) ≤ (N : ℝ) + 1) :
    gStar N ≤ ε := by
  let a : ℝ := (L * (f x0 - fStar)) / ω
  let c : ℝ := Real.sqrt a
  have hbound : ∀ ⦃k : ℕ⦄, 0 < k → gStar (k - 1) ≤ c / Real.sqrt (k : ℝ) := by
    intro k hk
    have hk' : (((k - 1 : ℕ) : ℝ) + 1) = k := by
      exact_mod_cast Nat.sub_add_cancel (show 1 ≤ k from hk)
    simpa [c, a, hk'] using hRate (k - 1)
  have hcomplexity : (c / ε) ^ (2 : ℕ) ≤ ((N + 1 : ℕ) : ℝ) := by
    by_cases hrad : 0 ≤ a
    · have hsq : c ^ (2 : ℕ) = a := Real.sq_sqrt hrad
      simpa only [div_pow, hsq, a, div_div, Nat.cast_add, Nat.cast_one] using hN
    · have hc : c = 0 := Real.sqrt_eq_zero_of_nonpos (le_of_lt (lt_of_not_ge hrad))
      simpa [hc] using (Nat.cast_nonneg (N + 1) : 0 ≤ ((N + 1 : ℕ) : ℝ))
  simpa using
    sqrt_rate_complexity_bound (r := fun k ↦ gStar (k - 1)) hbound hε (Nat.succ_pos N) hcomplexity
