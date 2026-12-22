/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

module

public import ReasLib.Analysis.Series.BlockRepeat
public import Mathlib.Data.Nat.Count
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Nth
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

/-!
# Reciprocal series under split decay

When the step bound on `Δ` uses one factor on exceptional indices and
a second factor elsewhere, the bound after `k` steps is the product
of the two factors raised to their respective step counts.

Suppose `M` is positive and nondecreasing and `Δ k` dominates
`τ / M k` for a positive constant `τ`. If the ordinary steps
contract and the reciprocal subseries on exceptional indices is summable,
then the full reciprocal series is summable. Prefixes with many exceptional
indices are controlled by that subseries. The remaining prefixes have
a geometric bound.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*, Chapter 13.
-/

public section

namespace ReasLib.SplitDecay

/-- The number of indices in `1, …, k` belonging to `I`, computed by counting
zero-based indices `j < k` with `j + 1 ∈ I`. -/
@[expose] def exceptionalCount (I : Set ℕ) [DecidablePred (· ∈ I)] (k : ℕ) : ℕ :=
  Nat.count (fun j : ℕ ↦ j + 1 ∈ I) k

/-- A nonnegative uniform factor bounding successive terms gives a geometric bound. -/
theorem geometric_decay_of_uniform_step_bound
    (oscillation : ℕ → ℝ) {theta : ℝ}
    (htheta : 0 ≤ theta)
    (hstep : ∀ k, oscillation (k + 1) ≤ theta * oscillation k) :
    ∀ k, oscillation k ≤ theta ^ k * oscillation 0 := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
      calc
        oscillation (k + 1) ≤ theta * oscillation k := hstep k
        _ ≤ theta * (theta ^ k * oscillation 0) :=
          mul_le_mul_of_nonneg_left ih htheta
        _ = theta ^ (k + 1) * oscillation 0 := by ring

/-- A geometric majorant for `Δ` and the lower bound
`τ / M k ≤ Δ k` give summability of the positive reciprocals `1 / M k`. -/
private lemma summable_reciprocals_of_geometric_decay
    (Δ M : ℕ → ℝ)
    (τ β : ℝ)
    (hM_pos : ∀ k : ℕ, 0 < M k)
    (hτ : 0 < τ)
    (hβ : β ∈ Set.Ioo (0 : ℝ) 1)
    (hτ_le : ∀ k : ℕ, τ / M k ≤ Δ k)
    (hΔ_bound : ∀ k : ℕ, Δ k ≤ β ^ k * Δ 0) :
    Summable (fun k : ℕ ↦ 1 / M k) := by
  have hΔ0_nonneg : 0 ≤ Δ 0 := by
    exact (lt_of_lt_of_le (div_pos hτ (hM_pos 0)) (hτ_le 0)).le
  have hmajorant : ∀ k : ℕ, 1 / M k ≤ (Δ 0 / τ) * β ^ k := by
    intro k
    -- First divide the lower estimate by the positive constant `τ`.
    have hdiv :
        1 / M k ≤ Δ k / τ := by
      simpa [div_eq_mul_inv, hτ.ne', mul_assoc, mul_left_comm, mul_comm] using
        (div_le_div_of_nonneg_right (hτ_le k) hτ.le)
    -- Then insert the geometric control of `Δ`.
    have hgeom :
        Δ k / τ ≤ (Δ 0 / τ) * β ^ k := by
      have hscaled := mul_le_mul_of_nonneg_left (hΔ_bound k) (inv_nonneg.mpr hτ.le)
      simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hscaled
    exact hdiv.trans hgeom
  -- Comparison with the geometric series closes the summability argument.
  refine Summable.of_nonneg_of_le
    (fun k ↦ one_div_nonneg.mpr (hM_pos k).le)
    hmajorant
    ?_
  have hgeomSummable : Summable (fun k : ℕ ↦ β ^ k) :=
    summable_geometric_of_lt_one hβ.1.le hβ.2
  have hscale_nonneg : 0 ≤ Δ 0 / τ := by
    exact div_nonneg hΔ0_nonneg hτ.le
  simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using
    hgeomSummable.mul_left (Δ 0 / τ)

/-- If each step of `Δ` is bounded by the nonnegative
factor `β₁` on indices `k + 1 ∈ I` and by `β₄` elsewhere, then the bound at `k`
has one factor of `β₁` per exceptional step and one factor of `β₄` per other step. -/
lemma le_pow_mul_pow_of_step_bounds
    (Δ : ℕ → ℝ)
    (β₁ β₄ : ℝ)
    (I : Set ℕ)
    [DecidablePred (· ∈ I)]
    (hβ₁_nonneg : 0 ≤ β₁)
    (hβ₄_nonneg : 0 ≤ β₄)
    (hΔ_on : ∀ k : ℕ, k + 1 ∈ I → Δ (k + 1) ≤ β₁ * Δ k)
    (hΔ_off : ∀ k : ℕ, k + 1 ∉ I → Δ (k + 1) ≤ β₄ * Δ k) :
    ∀ k : ℕ,
      Δ k ≤ β₁ ^ exceptionalCount I k * β₄ ^ (k - exceptionalCount I k) * Δ 0 := by
  intro k
  induction k with
  | zero =>
      -- At the initial index no exceptional step has yet occurred.
      simp [exceptionalCount]
  | succ k ih =>
      have hcount_le : exceptionalCount I k ≤ k := by
        simpa [exceptionalCount] using
          (show Nat.count (fun j : ℕ ↦ j + 1 ∈ I) k ≤ k from
            Nat.count_le (p := fun j : ℕ ↦ j + 1 ∈ I))
      by_cases hk : k + 1 ∈ I
      · have hcount :
            exceptionalCount I (k + 1) = exceptionalCount I k + 1 := by
          unfold exceptionalCount
          exact Nat.count_succ_eq_succ_count hk
        -- An exceptional step adds one factor of `β₁`.
        calc
          Δ (k + 1) ≤ β₁ * Δ k := hΔ_on k hk
          _ ≤ β₁ *
              (β₁ ^ exceptionalCount I k * β₄ ^ (k - exceptionalCount I k) * Δ 0) := by
            gcongr
          _ = β₁ ^ exceptionalCount I (k + 1) *
              β₄ ^ ((k + 1) - exceptionalCount I (k + 1)) * Δ 0 := by
            rw [hcount]
            rw [Nat.succ_sub_succ_eq_sub, pow_succ]
            ac_rfl
      · have hcount :
            exceptionalCount I (k + 1) = exceptionalCount I k := by
          unfold exceptionalCount
          exact Nat.count_succ_eq_count hk
        -- A non-exceptional step contributes one factor of `β₄`.
        calc
          Δ (k + 1) ≤ β₄ * Δ k := hΔ_off k hk
          _ ≤ β₄ *
              (β₁ ^ exceptionalCount I k * β₄ ^ (k - exceptionalCount I k) * Δ 0) := by
            gcongr
          _ = β₁ ^ exceptionalCount I (k + 1) *
              β₄ ^ ((k + 1) - exceptionalCount I (k + 1)) * Δ 0 := by
            rw [hcount]
            rw [Nat.succ_sub hcount_le, pow_succ]
            ac_rfl

/-- For `0 ≤ q < 1` and positive block length `p`, the sequence
`k ↦ q ^ (k / p)` is summable since each geometric term is repeated `p` times. -/
private lemma summable_pow_div_of_lt_one
    (p : ℕ)
    (hp : 0 < p)
    {q : ℝ}
    (hq_nonneg : 0 ≤ q)
    (hq_lt_one : q < 1) :
    Summable (fun k : ℕ ↦ q ^ (k / p)) := by
  -- The generic block-repeat lemma turns the repeated-block sequence into a finite repetition of
  -- the ordinary geometric series.
  apply ReasLib.summable_block_repeat (f := fun n : ℕ ↦ q ^ n)
  · intro n
    exact pow_nonneg hq_nonneg n
  · exact hp
  · exact summable_geometric_of_lt_one hq_nonneg hq_lt_one

/-- For an infinite shifted exceptional set,
the summable reciprocal subseries remains summable under its increasing `Nat.nth` enumeration. -/
private lemma summable_nth_exceptional_reciprocals_of_infinite
    (M : ℕ → ℝ)
    (I : Set ℕ)
    [DecidablePred (· ∈ I)]
    (hIinf : {j : ℕ | j + 1 ∈ I}.Infinite)
    (hsummable_I : Summable (fun k : {k : ℕ // k + 1 ∈ I} ↦ 1 / M (k + 1))) :
    Summable (fun n : ℕ ↦ 1 / M (Nat.nth (fun j : ℕ ↦ j + 1 ∈ I) n + 1)) := by
  let P : ℕ → Prop := fun j ↦ j + 1 ∈ I
  let e : ℕ ≃ {j : ℕ // P j} :=
    (@Nat.Subtype.orderIsoOfNat (Set.ofPred P) hIinf.to_subtype).toEquiv
  have hsub : Summable (fun k : {k : ℕ // P k} ↦ 1 / M (k + 1)) := by
    -- This just repackages the given shifted exceptional subseries along the definitional alias `P`.
    simpa [P] using hsummable_I
  have hsum : Summable (fun n : ℕ ↦ (fun k : {k : ℕ // P k} ↦ 1 / M (k + 1)) (e n)) :=
    e.summable_iff.mpr hsub
  have hnth :
      ∀ n : ℕ, Nat.nth P n = ↑((@Nat.Subtype.orderIsoOfNat (Set.ofPred P) hIinf.to_subtype) n) := by
    intro n
    exact Nat.nth_apply_eq_orderIsoOfNat (p := P) hIinf n
  -- Rewriting `Nat.nth` by the infinite order isomorphism produces the increasing enumeration.
  refine hsum.congr ?_
  intro n
  rw [hnth n]
  rfl

/-- If the prefix through `k + 1` contains more than
`k / p` exceptional indices, its reciprocal is bounded by the reciprocal at the
`(k / p)`-th exceptional index in the zero-based enumeration. -/
private lemma dense_prefix_reciprocal_le_nth_repeat
    (M : ℕ → ℝ)
    (I : Set ℕ)
    [DecidablePred (· ∈ I)]
    (hM_pos : ∀ k : ℕ, 0 < M k)
    (hM_mono : ∀ k : ℕ, M k ≤ M (k + 1))
    (p : ℕ)
    {k : ℕ}
    (hk : k / p < exceptionalCount I (k + 1)) :
    1 / M (k + 1) ≤ 1 / M (Nat.nth (fun j : ℕ ↦ j + 1 ∈ I) (k / p) + 1) := by
  let P : ℕ → Prop := fun j ↦ j + 1 ∈ I
  have hlt : Nat.nth P (k / p) < k + 1 := by
    -- The dense-prefix hypothesis says that the `(k / p)`-th exceptional index appears before `k + 1`.
    simpa [exceptionalCount, P] using (Nat.nth_lt_of_lt_count (p := P) hk)
  have hM_monotone : Monotone M := monotone_nat_of_le_succ hM_mono
  -- Monotonicity of `M` reverses to monotonicity of the positive reciprocals.
  exact one_div_le_one_div_of_le
    (hM_pos (Nat.nth P (k / p) + 1))
    (hM_monotone (Nat.succ_le_of_lt hlt))

/-- For positive `p` and finitely many shifted
exceptional indices, only finitely many prefixes have exceptional count greater than `k / p`. -/
private lemma finite_dense_prefix_set_of_exceptional_finite
    (I : Set ℕ)
    [DecidablePred (· ∈ I)]
    (p : ℕ)
    (hp : 0 < p)
    (hfin : {j : ℕ | j + 1 ∈ I}.Finite) :
    {k : ℕ | k / p < exceptionalCount I (k + 1)}.Finite := by
  let C := hfin.toFinset.card
  refine (Set.finite_lt_nat (p * C)).subset ?_
  intro k hk
  have hkC : k / p < C := by
    exact lt_of_lt_of_le hk <| by
      simpa [exceptionalCount, C] using
        (Nat.count_le_card (p := fun j : ℕ ↦ j + 1 ∈ I) hfin (k + 1))
  -- Bounding `k / p` by the global exceptional count bound forces `k < p * C`.
  simpa [mul_comm] using (Nat.div_lt_iff_lt_mul hp).mp hkC

/-- The reciprocal series restricted to prefixes with
exceptional count greater than `k / p` is summable by finite support or by comparison
with block repetitions of the enumerated exceptional subseries. -/
private lemma summable_dense_prefix_indicator
    (M : ℕ → ℝ)
    (I : Set ℕ)
    [DecidablePred (· ∈ I)]
    (hM_pos : ∀ k : ℕ, 0 < M k)
    (hM_mono : ∀ k : ℕ, M k ≤ M (k + 1))
    (p : ℕ)
    (hp : 0 < p)
    (hsummable_I : Summable (fun k : {k : ℕ // k + 1 ∈ I} ↦ 1 / M (k + 1))) :
    Summable ({k : ℕ | k / p < exceptionalCount I (k + 1)}.indicator fun k ↦ 1 / M (k + 1)) := by
  let P : ℕ → Prop := fun j ↦ j + 1 ∈ I
  let J : Set ℕ := {k : ℕ | k / p < exceptionalCount I (k + 1)}
  let a : ℕ → ℝ := fun k ↦ 1 / M (k + 1)
  rcases (Set.ofPred P).finite_or_infinite with hPfin | hPinf
  · have hJfin : J.Finite := by
      simpa [J, P] using finite_dense_prefix_set_of_exceptional_finite I p hp hPfin
    change Summable (J.indicator a)
    refine summable_of_ne_finset_zero (s := hJfin.toFinset) ?_
    intro k hk
    exact Set.indicator_of_notMem (fun hkJ ↦ hk (hJfin.mem_toFinset.mpr hkJ)) a
  · have hnth :
        Summable (fun n : ℕ ↦ 1 / M (Nat.nth P n + 1)) :=
      summable_nth_exceptional_reciprocals_of_infinite M I hPinf hsummable_I
    have hrepeat :
        Summable (fun k : ℕ ↦ 1 / M (Nat.nth P (k / p) + 1)) := by
      -- The dense part repeats each `Nat.nth` exceptional reciprocal over a block of length `p`.
      refine ReasLib.summable_block_repeat
        (f := fun n : ℕ ↦ 1 / M (Nat.nth P n + 1))
        (h_nonneg := fun n ↦ one_div_nonneg.mpr (hM_pos (Nat.nth P n + 1)).le)
        p hp hnth
    refine Summable.of_nonneg_of_le ?_ ?_ hrepeat
    · intro k
      by_cases hk : k ∈ J
      · simpa [J, a, hk] using one_div_nonneg.mpr (hM_pos (k + 1)).le
      · simp [J, hk]
    · intro k
      by_cases hk : k ∈ J
      · -- On the dense set, compare directly to the repeated `Nat.nth` exceptional reciprocal.
        simpa [J, a, hk] using
          dense_prefix_reciprocal_le_nth_repeat M I hM_pos hM_mono p hk
      · -- Outside the dense set, the indicator vanishes.
        simpa [J, a, hk] using
          (show 0 ≤ 1 / M (Nat.nth P (k / p) + 1) from
            one_div_nonneg.mpr (hM_pos (Nat.nth P (k / p) + 1)).le)

/-- For positive `p` and `c ≤ m`, the exponent
`p * m - c` splits into `c` blocks of length `p - 1` and `m - c` blocks of length `p`. -/
private lemma dense_prefix_block_exponent_identity
    (p m c : ℕ)
    (hp : 0 < p)
    (hc_le : c ≤ m) :
    p * m - c = (p - 1) * c + p * (m - c) := by
  rcases Nat.exists_eq_add_of_le hc_le with ⟨d, rfl⟩
  have hc_mul : c ≤ p * c := by
    simpa [one_mul] using Nat.mul_le_mul_right c hp
  -- Rewrite `m` as `c + d`, then peel the subtraction off the `p * c` block.
  rw [Nat.mul_add, Nat.add_comm (p * c), Nat.add_sub_assoc hc_mul]
  have hpc : p * c - c = (p - 1) * c := by
    calc
      p * c - c = p * c - 1 * c := by rw [one_mul]
      _ = (p - 1) * c := by rw [← Nat.mul_sub_right_distrib]
  rw [hpc]
  -- The remaining suffix block is exactly `d = (c + d) - c`.
  simp [Nat.add_comm]

/-- When `c ≤ m`, the mixed power with `c` exceptional
steps factors into `c` exceptional blocks and `m - c` ordinary blocks. -/
private lemma dense_prefix_block_factorization
    (β₁ β₄ q : ℝ)
    (p m c : ℕ)
    (hq : q = β₁ * β₄ ^ (p - 1))
    (hp : 0 < p)
    (hc_le : c ≤ m) :
    β₁ ^ c * β₄ ^ (p * m - c) = q ^ c * (β₄ ^ p) ^ (m - c) := by
  rw [dense_prefix_block_exponent_identity p m c hp hc_le, pow_add, ← mul_assoc]
  rw [show β₄ ^ ((p - 1) * c) = (β₄ ^ (p - 1)) ^ c by rw [pow_mul]]
  rw [show β₄ ^ (p * (m - c)) = (β₄ ^ p) ^ (m - c) by rw [pow_mul]]
  rw [← mul_pow]
  simp [hq]

/-- When the exceptional count through `k + 1` is at most
`k / p`, the reciprocal is bounded by the blockwise geometric majorant with factor
`q = β₁ * β₄ ^ (p - 1)`. -/
private lemma reciprocal_bound_off_dense_prefix
    (Δ M : ℕ → ℝ)
    (τ β₁ β₄ : ℝ)
    (I : Set ℕ)
    [DecidablePred (· ∈ I)]
    (hM_pos : ∀ k : ℕ, 0 < M k)
    (hτ : 0 < τ)
    (hβ₄ : β₄ ∈ Set.Ioo (0 : ℝ) 1)
    (hβ₁_nonneg : 0 ≤ β₁)
    (hβ₄_le_β₁ : β₄ ≤ β₁)
    (hτ_le : ∀ k : ℕ, τ / M k ≤ Δ k)
    (hsplit : ∀ k : ℕ,
      Δ k ≤ β₁ ^ exceptionalCount I k * β₄ ^ (k - exceptionalCount I k) * Δ 0)
    (p : ℕ)
    (hp : 0 < p)
    {q : ℝ}
    (hq : q = β₁ * β₄ ^ (p - 1))
    {k : ℕ}
    (hk : k ∉ {k : ℕ | k / p < exceptionalCount I (k + 1)}) :
    1 / M (k + 1) ≤ (Δ 0 / τ) * q ^ (k / p) := by
  let m : ℕ := k / p
  let c : ℕ := exceptionalCount I (k + 1)
  have hc_le : c ≤ m := by
    exact not_lt.mp hk
  have hΔ0_nonneg : 0 ≤ Δ 0 := by
    exact (lt_of_lt_of_le (div_pos hτ (hM_pos 0)) (hτ_le 0)).le
  have hdiv :
      1 / M (k + 1) ≤ Δ (k + 1) / τ := by
    -- Divide the standing lower estimate by the positive constant `τ`.
    simpa [div_eq_mul_inv, hτ.ne', mul_assoc, mul_left_comm, mul_comm] using
      (div_le_div_of_nonneg_right (hτ_le (k + 1)) hτ.le)
  have hβ₄p_le_q : β₄ ^ p ≤ q := by
    -- One block of ordinary steps is dominated by one block factor `q = β₁ * β₄^(p-1)`.
    rw [hq]
    calc
      β₄ ^ p = β₄ ^ (p - 1 + 1) := by congr; exact (Nat.sub_add_cancel hp).symm
      _ = β₄ ^ (p - 1) * β₄ := by rw [pow_add, pow_one]
      _ ≤ β₄ ^ (p - 1) * β₁ := by
        exact mul_le_mul_of_nonneg_left hβ₄_le_β₁ (pow_nonneg hβ₄.1.le _)
      _ = β₁ * β₄ ^ (p - 1) := by ring
  have hq_nonneg : 0 ≤ q := by
    rw [hq]
    exact mul_nonneg hβ₁_nonneg (pow_nonneg hβ₄.1.le _)
  have hprod :
      β₁ ^ c * β₄ ^ ((k + 1) - c) ≤ q ^ m := by
    have hpow_drop :
        β₄ ^ ((k + 1) - c) ≤ β₄ ^ (p * m - c) := by
      -- Removing the final remainder block only enlarges the power because `0 < β₄ < 1`.
      apply pow_le_pow_of_le_one hβ₄.1.le hβ₄.2.le
      exact Nat.sub_le_sub_right (Nat.le_succ_of_le (by simpa [m, mul_comm] using Nat.div_mul_le_self k p)) c
    have hpow_blocks :
        β₁ ^ c * β₄ ^ (p * m - c) =
          q ^ c * (β₄ ^ p) ^ (m - c) := by
      -- The block exponent splits into `c` exceptional factors and `m - c` full `p`-blocks.
      exact dense_prefix_block_factorization β₁ β₄ q p m c hq hp hc_le
    calc
      β₁ ^ c * β₄ ^ ((k + 1) - c) ≤ β₁ ^ c * β₄ ^ (p * m - c) := by
        gcongr
      _ = q ^ c * (β₄ ^ p) ^ (m - c) := hpow_blocks
      _ ≤ q ^ c * q ^ (m - c) := by
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (pow_nonneg hβ₄.1.le p) hβ₄p_le_q (m - c))
          (pow_nonneg hq_nonneg _)
      _ = q ^ m := by
        rw [← pow_add, Nat.add_comm, Nat.sub_add_cancel hc_le]
  have hmajor :
      Δ (k + 1) ≤ q ^ m * Δ 0 := by
    -- The split-decay estimate now matches the blockwise geometric source majorant.
    calc
      Δ (k + 1) ≤ β₁ ^ c * β₄ ^ ((k + 1) - c) * Δ 0 := by
        simpa [c] using hsplit (k + 1)
      _ ≤ q ^ m * Δ 0 := by
        gcongr
  have hscaled :
      Δ (k + 1) / τ ≤ (Δ 0 / τ) * q ^ m := by
    -- Finally divide the geometric majorant by `τ`.
    have hscaled' := mul_le_mul_of_nonneg_left hmajor (inv_nonneg.mpr hτ.le)
    simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hscaled'
  exact hdiv.trans hscaled

/-- If `M` is positive and nondecreasing, `τ > 0`, and `Δ k ≥ τ / M k`, then
summability of the shifted exceptional reciprocal subseries implies summability of all
reciprocals, provided the step bounds for `Δ` have factor `β₁` on `k + 1 ∈ I` and factor
`β₄ ∈ (0, 1)` elsewhere. The lower bound makes `Δ` positive. When `β₁ ≤ β₄`, the factor
`β₄` bounds every step. When `β₄ < β₁`, the exceptional factor is positive and the proof
compares the reciprocal series on dense and sparse exceptional prefixes separately. -/
theorem summable_reciprocals_of_monotone
    (Δ M : ℕ → ℝ)
    (τ β₁ β₄ : ℝ)
    (I : Set ℕ)
    (hM_pos : ∀ k : ℕ, 0 < M k)
    (hτ : 0 < τ)
    (hβ₄ : β₄ ∈ Set.Ioo (0 : ℝ) 1)
    (hΔ_on : ∀ k : ℕ, k + 1 ∈ I → Δ (k + 1) ≤ β₁ * Δ k)
    (hΔ_off : ∀ k : ℕ, k + 1 ∉ I → Δ (k + 1) ≤ β₄ * Δ k)
    (hτ_le : ∀ k : ℕ, τ / M k ≤ Δ k)
    (hM_mono : Monotone M)
    (hsummable_I : Summable (fun k : {k : ℕ // k + 1 ∈ I} ↦ 1 / M (k + 1))) :
    Summable (fun k : ℕ ↦ 1 / M k) := by
  by_cases hβ₁β₄ : β₁ ≤ β₄
  · have hΔ_nonneg : ∀ k : ℕ, 0 ≤ Δ k := by
      intro k
      exact (lt_of_lt_of_le (div_pos hτ (hM_pos k)) (hτ_le k)).le
    have hstep : ∀ k : ℕ, Δ (k + 1) ≤ β₄ * Δ k := by
      intro k
      by_cases hk : k + 1 ∈ I
      · -- In the easy branch, even the exceptional steps contract by at most `β₄`.
        exact (hΔ_on k hk).trans <| mul_le_mul_of_nonneg_right hβ₁β₄ (hΔ_nonneg k)
      · exact hΔ_off k hk
    have hgeom : ∀ k : ℕ, Δ k ≤ β₄ ^ k * Δ 0 :=
      geometric_decay_of_uniform_step_bound Δ hβ₄.1.le hstep
    -- The easy branch closes by a direct geometric comparison.
    exact summable_reciprocals_of_geometric_decay Δ M τ β₄ hM_pos hτ hβ₄ hτ_le hgeom
  · have hβ₄_lt_β₁ : β₄ < β₁ := lt_of_not_ge hβ₁β₄
    have hβ₁_nonneg : 0 ≤ β₁ := hβ₄.1.le.trans hβ₄_lt_β₁.le
    classical
    have hsplit :
        ∀ k : ℕ,
          Δ k ≤ β₁ ^ exceptionalCount I k * β₄ ^ (k - exceptionalCount I k) * Δ 0 :=
      le_pow_mul_pow_of_step_bounds
        Δ β₁ β₄ I hβ₁_nonneg hβ₄.1.le hΔ_on hΔ_off
    have hβ₁_pos : 0 < β₁ := lt_of_lt_of_le hβ₄.1 hβ₄_lt_β₁.le
    obtain ⟨n, hn⟩ : ∃ n : ℕ, β₄ ^ n < 1 / β₁ :=
      exists_pow_lt_of_lt_one (one_div_pos.mpr hβ₁_pos) hβ₄.2
    let p : ℕ := n + 1
    let q : ℝ := β₁ * β₄ ^ (p - 1)
    have hp : 0 < p := by
      simp [p]
    have hq_nonneg : 0 ≤ q := by
      dsimp [q]
      exact mul_nonneg hβ₁_nonneg (pow_nonneg hβ₄.1.le _)
    have hΔ0_nonneg : 0 ≤ Δ 0 := by
      exact (lt_of_lt_of_le (div_pos hτ (hM_pos 0)) (hτ_le 0)).le
    have hq_lt_one : q < 1 := by
      have hmul : β₁ * β₄ ^ n < β₁ * (1 / β₁) :=
        mul_lt_mul_of_pos_left hn hβ₁_pos
      have hcancel : β₁ * (1 / β₁) = 1 := by
        field_simp [hβ₁_pos.ne']
      have hq_lt : β₁ * β₄ ^ (p - 1) < β₁ * (1 / β₁) := by
        simpa [p] using hmul
      exact hq_lt.trans_eq hcancel
    let J : Set ℕ := {k : ℕ | k / p < exceptionalCount I (k + 1)}
    let a : ℕ → ℝ := fun k ↦ 1 / M (k + 1)
    have hdense :
        Summable (J.indicator a) := by
      -- Use enumeration in the infinite case and finite support in the finite case.
      simpa [J, a, p] using
        summable_dense_prefix_indicator M I hM_pos
          (fun k ↦ hM_mono (Nat.le_succ k)) p hp hsummable_I
    have hsparse_majorant :
        ∀ k : ℕ, Jᶜ.indicator a k ≤ (Δ 0 / τ) * q ^ (k / p) := by
      intro k
      by_cases hk : k ∈ J
      · -- On the dense set the complement indicator vanishes.
        simpa [J, a, hk] using
          (show 0 ≤ (Δ 0 / τ) * q ^ (k / p) from
            mul_nonneg (div_nonneg hΔ0_nonneg hτ.le) (pow_nonneg hq_nonneg _))
      · -- Off the dense set, use the geometric majorant from the split-decay estimate.
        simpa [J, a, hk] using
          reciprocal_bound_off_dense_prefix
            Δ M τ β₁ β₄ I hM_pos hτ hβ₄ hβ₁_nonneg hβ₄_lt_β₁.le hτ_le
            hsplit p hp rfl hk
    have hsparse :
        Summable (Jᶜ.indicator a) := by
      refine Summable.of_nonneg_of_le ?_ hsparse_majorant ?_
      · intro k
        by_cases hk : k ∈ J
        · simp [J, a, hk]
        · simpa [J, a, hk] using one_div_nonneg.mpr (hM_pos (k + 1)).le
      · simpa [a, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using
          (summable_pow_div_of_lt_one p hp hq_nonneg hq_lt_one).mul_left (Δ 0 / τ)
    have hshifted : Summable a := by
      -- Recombining the dense and sparse pieces recovers the shifted reciprocal series.
      convert hdense.add hsparse using 1
      funext k
      by_cases hk : k ∈ J <;> simp [J, a, hk]
    exact (summable_nat_add_iff 1).1 <| by
      simpa [a] using hshifted

/-- The reciprocals of a positive sequence `M` with `M k ≤ M (k + 1)` are summable
if the shifted exceptional reciprocal subseries is summable, `Δ k ≥ τ / M k` for
`τ > 0`, and the step bounds for `Δ` have factor `β₁` on `k + 1 ∈ I` and factor
`β₄ ∈ (0, 1)` elsewhere. -/
theorem summable_reciprocals
    (Δ M : ℕ → ℝ)
    (τ β₁ β₄ : ℝ)
    (I : Set ℕ)
    (hM_pos : ∀ k : ℕ, 0 < M k)
    (hτ : 0 < τ)
    (hβ₄ : β₄ ∈ Set.Ioo (0 : ℝ) 1)
    (hΔ_on : ∀ k : ℕ, k + 1 ∈ I → Δ (k + 1) ≤ β₁ * Δ k)
    (hΔ_off : ∀ k : ℕ, k + 1 ∉ I → Δ (k + 1) ≤ β₄ * Δ k)
    (hτ_le : ∀ k : ℕ, τ / M k ≤ Δ k)
    (hM_mono : ∀ k : ℕ, M k ≤ M (k + 1))
    (hsummable_I : Summable (fun k : {k : ℕ // k + 1 ∈ I} ↦ 1 / M (k + 1))) :
    Summable (fun k : ℕ ↦ 1 / M k) := by
  exact summable_reciprocals_of_monotone Δ M τ β₁ β₄ I hM_pos hτ hβ₄ hΔ_on hΔ_off hτ_le
    (monotone_nat_of_le_succ hM_mono) hsummable_I

end ReasLib.SplitDecay
