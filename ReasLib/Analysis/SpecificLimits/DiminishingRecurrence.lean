/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Range
public import Mathlib.Data.Finset.Sum
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Order.MinMax
public import Mathlib.Analysis.PSeries
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum

/-!
# Scalar recurrences with diminishing step sizes

Consider a nonnegative sequence `a` whose one-step change is bounded above
by a dissipative term `-γₖ * b k` and a quadratic error
`(A / 2) * γₖ^2`, where `a k ≤ b k` and `γₖ = 2 / (k + 2 * p)`.
Weighted telescoping gives an explicit inverse-linear bound for `a k`.

The weighted dissipation over an interval is also controlled. In particular,
for `k ≥ 3` some index between `k / 2 + 2` and `k` has a dissipation
value bounded by eight times the control constant divided by `k - 2`.

## References

* Amir Beck, *First-Order Methods in Optimization*, Chapter 13.
-/

public section

namespace DiminishingStepRecurrence

noncomputable section

open scoped BigOperators

section

variable (a b : ℕ → ℝ) (A : ℝ) (p : ℕ)

variable (hp : 1 ≤ p)
variable (ha_nonneg : ∀ k : ℕ, 0 ≤ a k)
variable
  (hstep : ∀ k : ℕ,
    a (k + 1) ≤
      a k
        - (2 / (k + 2 * p : ℝ)) * b k +
        (A / 2) *
          (2 / (k + 2 * p : ℝ)) ^ (2 : ℕ))
variable (ha_le_b : ∀ k : ℕ, a k ≤ b k)

/-- The recurrence control constant is nonnegative when the initial value is nonnegative. -/
private lemma control_nonneg (ha0 : 0 ≤ a 0) :
    0 ≤ max A (((p - 1 : ℕ) : ℝ) * a 0) :=
  le_max_of_le_right (mul_nonneg (Nat.cast_nonneg (p - 1)) ha0)

/-- A diminishing-step scalar recurrence has a polynomially weighted one-step increment bounded by
twice its control constant. -/
lemma weighted_scalar_recurrence_step
    (hp : 1 ≤ p)
    (ha_nonneg : ∀ k : ℕ, 0 ≤ a k)
    (hstep : ∀ k : ℕ,
      a (k + 1) ≤
        a k
          - (2 / (k + 2 * p : ℝ)) * b k +
          (A / 2) *
            (2 / (k + 2 * p : ℝ)) ^ (2 : ℕ))
    (ha_le_b : ∀ k : ℕ, a k ≤ b k)
    (n : ℕ) :
    (((n + 2 * p - 1 : ℕ) : ℝ) * (((n + 2 * p : ℕ) : ℝ)) * a (n + 1)) ≤
      (((n + 2 * p - 2 : ℕ) : ℝ) * (((n + 2 * p - 1 : ℕ) : ℝ)) * a n +
        2 * max A ((((p - 1 : ℕ) : ℝ) * a 0))) := by
  let d : ℝ := ((n + 2 * p : ℕ) : ℝ)
  let u : ℝ := ((n + 2 * p - 1 : ℕ) : ℝ)
  let v : ℝ := ((n + 2 * p - 2 : ℕ) : ℝ)
  have hd_pos : 0 < d := by
    dsimp [d]
    positivity
  have hu_nonneg : 0 ≤ u := by
    dsimp [u]
    positivity
  have hw_nonneg : 0 ≤ u * d := mul_nonneg hu_nonneg hd_pos.le
  have hu_eq : u = d - 1 := by
    have hnat : 1 ≤ n + 2 * p := by
      omega
    dsimp [u, d]
    rw [show ((n + 2 * p - 1 : ℕ) : ℝ) = ((n + 2 * p : ℕ) : ℝ) - 1 by
      norm_num [Nat.cast_sub hnat]]
  have hv_eq : v = d - 2 := by
    have hnat : 2 ≤ n + 2 * p := by
      omega
    dsimp [v, d]
    rw [show ((n + 2 * p - 2 : ℕ) : ℝ) = ((n + 2 * p : ℕ) : ℝ) - 2 by
      norm_num [Nat.cast_sub hnat]]
  have hu_le_d : u ≤ d := by
    nlinarith [hu_eq, hd_pos]
  have hratio_nonneg : 0 ≤ u / d := by
    positivity
  have hratio_le_one : u / d ≤ 1 := by
    exact (div_le_iff₀ hd_pos).2 (by simpa using hu_le_d)
  have hstep' := hstep n
  have hstep_mul :
      u * d * a (n + 1) ≤
        u * d * (a n - (2 / d) * b n + (A / 2) * (2 / d) ^ (2 : ℕ)) := by
    simpa [d] using mul_le_mul_of_nonneg_left hstep' hw_nonneg
  have hexpand :
      u * d * (a n - (2 / d) * b n + (A / 2) * (2 / d) ^ (2 : ℕ)) =
        u * d * a n - 2 * u * b n + 2 * A * (u / d) := by
    -- Clear the common denominator `d` once to expose the weighted coefficients.
    rw [pow_two]
    field_simp [hd_pos.ne']
  have hcontract :
      u * d * a n - 2 * u * a n = v * u * a n := by
    -- The special stepsize makes the coefficient collapse from `d - 2` to `v`.
    calc
      u * d * a n - 2 * u * a n = u * (d - 2) * a n := by ring
      _ = u * v * a n := by rw [hv_eq]
      _ = v * u * a n := by ring
  have hneg_term :
      u * d * a n - 2 * u * b n ≤ u * d * a n - 2 * u * a n := by
    -- Replace `b n` by the smaller quantity `a n` inside the dissipative term.
    nlinarith [ha_le_b n, hu_nonneg]
  have herror_bound :
      2 * A * (u / d) ≤ 2 * max A ((((p - 1 : ℕ) : ℝ) * a 0)) := by
    have hmax_nonneg :
        0 ≤ max A ((((p - 1 : ℕ) : ℝ) * a 0)) :=
      le_max_of_le_right (mul_nonneg (Nat.cast_nonneg (p - 1)) (ha_nonneg 0))
    by_cases hA_nonneg : 0 ≤ A
    · have hA_le :
          A ≤ max A ((((p - 1 : ℕ) : ℝ) * a 0)) := le_max_left _ _
      have hratio_bound : A * (u / d) ≤ A := by
        nlinarith
      nlinarith
    · have hA_nonpos : A ≤ 0 := le_of_not_ge hA_nonneg
      nlinarith
  calc
    (((n + 2 * p - 1 : ℕ) : ℝ) * (((n + 2 * p : ℕ) : ℝ)) * a (n + 1))
        = u * d * a (n + 1) := by simp [u, d, mul_assoc]
    _ ≤ u * d * (a n - (2 / d) * b n + (A / 2) * (2 / d) ^ (2 : ℕ)) := hstep_mul
    _ = u * d * a n - 2 * u * b n + 2 * A * (u / d) := hexpand
    _ ≤ u * d * a n - 2 * u * a n + 2 * max A ((((p - 1 : ℕ) : ℝ) * a 0)) := by
      linarith
    _ = v * u * a n + 2 * max A ((((p - 1 : ℕ) : ℝ) * a 0)) := by
      rw [hcontract]
    _ = ((((n + 2 * p - 2 : ℕ) : ℝ) * (((n + 2 * p - 1 : ℕ) : ℝ)) * a n) +
          2 * max A ((((p - 1 : ℕ) : ℝ) * a 0))) := by
      simp [u, v, mul_comm]

/-- The polynomially weighted values of a diminishing-step scalar recurrence are bounded by the
initial weighted value plus a linear control term. -/
lemma weighted_scalar_recurrence_bound
    (hp : 1 ≤ p)
    (ha_nonneg : ∀ k : ℕ, 0 ≤ a k)
    (hstep : ∀ k : ℕ,
      a (k + 1) ≤
        a k
          - (2 / (k + 2 * p : ℝ)) * b k +
          (A / 2) *
            (2 / (k + 2 * p : ℝ)) ^ (2 : ℕ))
    (ha_le_b : ∀ k : ℕ, a k ≤ b k)
    (n : ℕ) :
    ((((n + 2 * p - 2 : ℕ) : ℝ) * (((n + 2 * p - 1 : ℕ) : ℝ))) * a n) ≤
      ((((2 * p - 2 : ℕ) : ℝ) * (((2 * p - 1 : ℕ) : ℝ))) * a 0) +
        2 * max A ((((p - 1 : ℕ) : ℝ) * a 0)) * n := by
  induction n with
  | zero =>
      -- The weighted bound starts from the exact initial weighted value.
      simp
  | succ n ihn =>
      -- Advance the weighted estimate by one step and absorb the new `2M` increment.
      have hstep_weighted :=
        weighted_scalar_recurrence_step
          (a := a) (b := b) (A := A) (p := p) hp ha_nonneg hstep ha_le_b n
      calc
        ((((n + 1 + 2 * p - 2 : ℕ) : ℝ) * (((n + 1 + 2 * p - 1 : ℕ) : ℝ))) * a (n + 1))
            ≤ ((((n + 2 * p - 2 : ℕ) : ℝ) * (((n + 2 * p - 1 : ℕ) : ℝ)) * a n) +
                2 * max A ((((p - 1 : ℕ) : ℝ) * a 0))) := by
              have hleft : n + 1 + 2 * p - 2 = n + 2 * p - 1 := by
                omega
              have hright : n + 1 + 2 * p - 1 = n + 2 * p := by
                omega
              simpa [hleft, hright] using hstep_weighted
        _ ≤ ((((2 * p - 2 : ℕ) : ℝ) * (((2 * p - 1 : ℕ) : ℝ))) * a 0) +
              2 * max A ((((p - 1 : ℕ) : ℝ) * a 0)) * n +
              2 * max A ((((p - 1 : ℕ) : ℝ) * a 0)) := by
            linarith
        _ = ((((2 * p - 2 : ℕ) : ℝ) * (((2 * p - 1 : ℕ) : ℝ))) * a 0) +
              2 * max A ((((p - 1 : ℕ) : ℝ) * a 0)) * ((n : ℝ) + 1) := by
            ring
        _ = ((((2 * p - 2 : ℕ) : ℝ) * (((2 * p - 1 : ℕ) : ℝ))) * a 0) +
              2 * max A ((((p - 1 : ℕ) : ℝ) * a 0)) * (((n + 1 : ℕ) : ℝ)) := by
            norm_num [Nat.cast_add]

include hp ha_nonneg hstep ha_le_b

/-- A nonnegative scalar sequence dominated by its dissipative term in a diminishing-step
recurrence satisfies a sublinear decay bound. -/
theorem le_sublinear_bound
    {k : ℕ} (hk : 1 ≤ k) :
    a k ≤
      (2 * max A ((((p - 1 : ℕ) : ℝ) * a 0))) /
        (((k + 2 * p - 2 : ℕ) : ℝ)) := by
  let M : ℝ := max A ((((p - 1 : ℕ) : ℝ) * a 0))
  let d : ℝ := ((k + 2 * p - 2 : ℕ) : ℝ)
  let e : ℝ := ((k + 2 * p - 1 : ℕ) : ℝ)
  have hM_nonneg : 0 ≤ M := control_nonneg a A p (ha_nonneg 0)
  have hd_pos : 0 < d := by
    dsimp [d]
    have hk_pos : 0 < k := by
      omega
    have hp_pos : 0 < p := by
      omega
    have hnat : 0 < k + (2 * p - 2) := by
      have htwo : 0 ≤ 2 * p - 2 := by
        omega
      omega
    have hrewrite : k + 2 * p - 2 = k + (2 * p - 2) := by
      omega
    rw [hrewrite]
    exact Nat.cast_pos.mpr hnat
  have he_pos : 0 < e := by
    dsimp [e]
    have hnat : 0 < k + 2 * p - 1 := by
      omega
    exact Nat.cast_pos.mpr hnat
  have hweighted :=
    weighted_scalar_recurrence_bound
      (a := a) (b := b) (A := A) (p := p) hp ha_nonneg hstep ha_le_b k
  have hinitial :
      ((((2 * p - 2 : ℕ) : ℝ) * (((2 * p - 1 : ℕ) : ℝ))) * a 0) ≤
        2 * M * (((2 * p - 1 : ℕ) : ℝ)) := by
    -- Control the initial weighted term by the same constant `M`.
    have hM_ge :
        (((p - 1 : ℕ) : ℝ) * a 0) ≤ M := by
      dsimp [M]
      exact le_max_right _ _
    have hfactor : (((2 * p - 2 : ℕ) : ℝ)) = 2 * (((p - 1 : ℕ) : ℝ)) := by
      exact_mod_cast (show 2 * p - 2 = 2 * (p - 1) by omega)
    have htail_nonneg : 0 ≤ (((2 * p - 1 : ℕ) : ℝ)) := by
      positivity
    rw [hfactor]
    nlinarith [hM_ge, ha_nonneg 0, htail_nonneg]
  have hmain :
      d * e * a k ≤ 2 * M * e := by
    -- Combine the telescoped invariant with the initial-term estimate.
    have hsplit_e : (((2 * p - 1 : ℕ) : ℝ)) + (k : ℝ) = e := by
      dsimp [e]
      have hnat : 2 * p - 1 + k = k + 2 * p - 1 := by
        omega
      exact_mod_cast hnat
    dsimp [d, e, M] at hweighted hinitial ⊢
    nlinarith [hweighted, hinitial, hsplit_e]
  have hcancel_e : d * a k ≤ 2 * M := by
    have hmain' : e * (d * a k) ≤ e * (2 * M) := by
      simpa [mul_assoc, mul_left_comm, mul_comm] using hmain
    exact le_of_mul_le_mul_left hmain' he_pos
  have hcancel_d : a k * d ≤ 2 * M := by
    simpa [mul_comm] using hcancel_e
  -- Cancel the final positive denominator to recover the claimed bound.
  have hresult : a k ≤ (2 * M) / d := by
    exact (le_div_iff₀ hd_pos).2 hcancel_d
  dsimp [M, d] at hresult ⊢
  simpa using hresult

include hp

omit ha_nonneg ha_le_b in
/-- Summing a diminishing-step scalar recurrence over an interval bounds the terminal value plus
the weighted dissipative sum by the initial value and the quadratic remainder. -/
lemma shifted_scalar_recurrence_interval_sum
    (j k : ℕ) (hjk : j ≤ k) :
    a (k + 1) +
        Finset.sum (Finset.range (k + 1 - j))
          (fun m ↦ (2 / (j + m + 2 * p : ℝ)) * b (j + m)) ≤
      a j +
        (A / 2) *
          Finset.sum (Finset.range (k + 1 - j))
            (fun m ↦ (2 / (j + m + 2 * p : ℝ)) ^ (2 : ℕ)) := by
  let N : ℕ := k + 1 - j
  have hN : j + N = k + 1 := by
    -- The shifted range length is exactly the interval cardinality `k + 1 - j`.
    dsimp [N]
    omega
  -- Sum the source recurrence over the shifted interval length and telescope the `a`-terms.
  have hinterval :
      a (j + N) +
          Finset.sum (Finset.range N)
            (fun m ↦ (2 / (j + m + 2 * p : ℝ)) * b (j + m)) ≤
        a j +
          (A / 2) *
            Finset.sum (Finset.range N)
              (fun m ↦ (2 / (j + m + 2 * p : ℝ)) ^ (2 : ℕ)) := by
    induction N with
    | zero =>
        -- The empty interval contributes no weighted terms.
        simp
    | succ N ih =>
        have hstepN := hstep (j + N)
        have hstepN'' :
            a (j + (N + 1)) ≤
              a (j + N) - (2 / (j + N + 2 * p : ℝ)) * b (j + N) +
                (A / 2) * (2 / (j + N + 2 * p : ℝ)) ^ (2 : ℕ) := by
          simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hstepN
        have hstepN' :
            a (j + (N + 1)) + (2 / (j + N + 2 * p : ℝ)) * b (j + N) ≤
              a (j + N) + (A / 2) * (2 / (j + N + 2 * p : ℝ)) ^ (2 : ℕ) := by
          linarith
        -- Append the last recurrence step to the already-summed prefix.
        calc
          a (j + (N + 1)) +
              Finset.sum (Finset.range (N + 1))
                (fun m ↦ (2 / (j + m + 2 * p : ℝ)) * b (j + m))
              =
                (a (j + (N + 1)) + (2 / (j + N + 2 * p : ℝ)) * b (j + N)) +
                  Finset.sum (Finset.range N)
                    (fun m ↦ (2 / (j + m + 2 * p : ℝ)) * b (j + m)) := by
                  rw [Finset.sum_range_succ]
                  ring
          _ ≤
                (a (j + N) + (A / 2) * (2 / (j + N + 2 * p : ℝ)) ^ (2 : ℕ)) +
                  Finset.sum (Finset.range N)
                    (fun m ↦ (2 / (j + m + 2 * p : ℝ)) * b (j + m)) := by
                  linarith
          _ ≤
                (a j +
                    (A / 2) *
                      Finset.sum (Finset.range N)
                        (fun m ↦ (2 / (j + m + 2 * p : ℝ)) ^ (2 : ℕ))) +
                  (A / 2) * (2 / (j + N + 2 * p : ℝ)) ^ (2 : ℕ) := by
                  linarith
          _ =
                a j +
                  (A / 2) *
                    Finset.sum (Finset.range (N + 1))
                      (fun m ↦ (2 / (j + m + 2 * p : ℝ)) ^ (2 : ℕ)) := by
                  rw [Finset.sum_range_succ]
                  ring
  simpa [N, hN] using hinterval

omit ha_nonneg hstep ha_le_b in
private lemma shifted_reciprocal_square_sum_le
    (j k : ℕ) (hjk : j ≤ k) :
    Finset.sum (Finset.range (k + 1 - j))
      (fun m ↦ 1 / (j + m + 2 * p : ℝ) ^ (2 : ℕ)) ≤
      1 / (j + 2 * p - 1 : ℝ) - 1 / (k + 2 * p : ℝ) := by
  have hlow : 1 ≤ j + 2 * p - 1 := by omega
  have horder : j + 2 * p - 1 ≤ k + 2 * p := by omega
  have hreindex :
      Finset.sum (Finset.range (k + 1 - j))
        (fun m ↦ 1 / (j + m + 2 * p : ℝ) ^ 2) =
      Finset.sum (Finset.Ioc (j + 2 * p - 1) (k + 2 * p))
        (fun i ↦ ((i : ℝ) ^ 2)⁻¹) := by
    refine Finset.sum_bij (fun m _ ↦ j + m + 2 * p) ?_ ?_ ?_ ?_
    · intro m hm
      have hm' := Finset.mem_range.mp hm
      simp only [Finset.mem_Ioc]
      omega
    · intro m hm n hn heq
      change j + m + 2 * p = j + n + 2 * p at heq
      omega
    · intro i hi
      have hi' := Finset.mem_Ioc.mp hi
      refine ⟨i - (j + 2 * p), ?_, ?_⟩
      · apply Finset.mem_range.mpr
        omega
      · change j + (i - (j + 2 * p)) + 2 * p = i
        omega
    · intro m hm
      simp [one_div, Nat.cast_add, Nat.cast_mul]
  rw [hreindex]
  have hbound := sum_Ioc_inv_sq_le_sub (α := ℝ) (by omega : j + 2 * p - 1 ≠ 0) horder
  have hcast : ((j + 2 * p - 1 : ℕ) : ℝ) = j + 2 * p - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ j + 2 * p)]
    norm_num
  simpa only [hcast, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, one_div] using hbound

/-- The weighted dissipative sum over a positive-start interval is bounded by four times the
recurrence control constant divided by the shifted initial index. -/
lemma tail_weighted_sum_le_four_control_div
    (j k : ℕ) (hj : 1 ≤ j) (hjk : j ≤ k) :
    Finset.sum (Finset.range (k + 1 - j))
      (fun m ↦ (2 / (j + m + 2 * p : ℝ)) * b (j + m)) ≤
      (4 * max A ((((p - 1 : ℕ) : ℝ) * a 0))) / (j + 2 * p - 2 : ℝ) := by
  let M : ℝ := max A ((((p - 1 : ℕ) : ℝ) * a 0))
  let G : ℝ :=
    Finset.sum (Finset.range (k + 1 - j))
      (fun m ↦ (2 / (j + m + 2 * p : ℝ)) ^ (2 : ℕ))
  let T : ℝ :=
    Finset.sum (Finset.range (k + 1 - j))
      (fun m ↦ 1 / (j + m + 2 * p : ℝ) ^ (2 : ℕ))
  let U : ℝ := 1 / (j + 2 * p - 1 : ℝ) - 1 / (k + 2 * p : ℝ)
  let d : ℝ := (j + 2 * p - 2 : ℝ)
  have hM_nonneg : 0 ≤ M := control_nonneg a A p (ha_nonneg 0)
  have hd_pos : 0 < d := by
    -- The denominator is positive because `j ≥ 1` and `p ≥ 1`.
    dsimp [d]
    have hj_real : (1 : ℝ) ≤ j := by
      exact_mod_cast hj
    have hp_real : (1 : ℝ) ≤ p := by
      exact_mod_cast hp
    nlinarith
  have hsum :
      Finset.sum (Finset.range (k + 1 - j))
        (fun m ↦ (2 / (j + m + 2 * p : ℝ)) * b (j + m)) ≤
          a j + (A / 2) * G := by
    have hinterval0 :=
      shifted_scalar_recurrence_interval_sum
        (a := a) (b := b) (A := A) (p := p) (hp := hp) (hstep := hstep) j k hjk
    have hinterval :
        a (k + 1) +
            Finset.sum (Finset.range (k + 1 - j))
              (fun m ↦ (2 / (j + m + 2 * p : ℝ)) * b (j + m)) ≤
          a j + (A / 2) * G := by
      simpa [G] using hinterval0
    -- Drop the nonnegative terminal term `a (k + 1)` from the exact interval sum.
    have hdrop :
        Finset.sum (Finset.range (k + 1 - j))
          (fun m ↦ (2 / (j + m + 2 * p : ℝ)) * b (j + m)) ≤
            a j + (A / 2) * G := by
      linarith [hinterval, ha_nonneg (k + 1)]
    exact hdrop
  have haj :
      a j ≤ (2 * M) / d := by
    have hcast_d : (((j + 2 * p - 2 : ℕ) : ℝ)) = d := by
      dsimp [d]
      have hnat : 2 ≤ j + 2 * p := by
        omega
      rw [Nat.cast_sub hnat]
      norm_num [Nat.cast_add, Nat.cast_mul]
    have haj' :=
      le_sublinear_bound
        (a := a) (b := b) (A := A) (p := p) hp ha_nonneg hstep ha_le_b (k := j) hj
    simpa [M, hcast_d] using haj'
  have hT_nonneg : 0 ≤ T := by
    dsimp [T]
    refine Finset.sum_nonneg ?_
    intro m hm
    have hden_pos : 0 < (j + m + 2 * p : ℝ) := by
      exact_mod_cast (show 0 < j + m + 2 * p by omega)
    positivity
  have hG_eq :
      (A / 2) * G = 2 * A * T := by
    dsimp [G, T]
    -- Rewrite each quadratic step term into `4 / (j + m + 2p)^2`.
    calc
      (A / 2) *
          Finset.sum (Finset.range (k + 1 - j))
            (fun m ↦ (2 / (j + m + 2 * p : ℝ)) ^ (2 : ℕ))
        =
          (A / 2) *
            Finset.sum (Finset.range (k + 1 - j))
              (fun m ↦ 4 * (1 / (j + m + 2 * p : ℝ) ^ (2 : ℕ))) := by
            congr 1
            refine Finset.sum_congr rfl ?_
            intro m hm
            simp [pow_two, div_eq_mul_inv]
            ring
      _ =
          Finset.sum (Finset.range (k + 1 - j))
            (fun m ↦ (A / 2) * (4 * (1 / (j + m + 2 * p : ℝ) ^ (2 : ℕ)))) := by
            rw [Finset.mul_sum]
      _ =
          Finset.sum (Finset.range (k + 1 - j))
            (fun m ↦ 2 * A * (1 / (j + m + 2 * p : ℝ) ^ (2 : ℕ))) := by
            refine Finset.sum_congr rfl ?_
            intro m hm
            ring
      _ = 2 * A *
          Finset.sum (Finset.range (k + 1 - j))
            (fun m ↦ 1 / (j + m + 2 * p : ℝ) ^ (2 : ℕ)) := by
            symm
            rw [Finset.mul_sum]
  have hT_le_U : T ≤ U := by
    dsimp [T, U]
    exact shifted_reciprocal_square_sum_le (p := p) (hp := hp) j k hjk
  by_cases hA_nonneg : 0 ≤ A
  · have hA_le_M : A ≤ M := by
      dsimp [M]
      exact le_max_left _ _
    have hU_nonneg : 0 ≤ U := by
      have hj_pos : 0 < (j + 2 * p - 1 : ℝ) := by
        have hj_real : (1 : ℝ) ≤ j := by
          exact_mod_cast hj
        have hp_real : (1 : ℝ) ≤ p := by
          exact_mod_cast hp
        nlinarith
      have hj_le_k : (j + 2 * p - 1 : ℝ) ≤ (k + 2 * p : ℝ) := by
        have hjk_real : (j : ℝ) ≤ k := by
          exact_mod_cast hjk
        have hp_real : (0 : ℝ) ≤ p := by
          exact_mod_cast (Nat.zero_le p)
        nlinarith
      have hrecip : 1 / (k + 2 * p : ℝ) ≤ 1 / (j + 2 * p - 1 : ℝ) := by
        exact one_div_le_one_div_of_le hj_pos hj_le_k
      dsimp [U]
      exact sub_nonneg.mpr hrecip
    have hU_le_one_div_d : U ≤ 1 / d := by
      have hdrop_last : U ≤ 1 / (j + 2 * p - 1 : ℝ) := by
        have hlast_nonneg : 0 ≤ 1 / (k + 2 * p : ℝ) := by
          positivity
        dsimp [U]
        linarith
      have hd_le : d ≤ (j + 2 * p - 1 : ℝ) := by
        dsimp [d]
        nlinarith
      have hrecip_le : 1 / (j + 2 * p - 1 : ℝ) ≤ 1 / d := by
        exact one_div_le_one_div_of_le hd_pos hd_le
      exact le_trans hdrop_last hrecip_le
    have hremainder :
        (A / 2) * G ≤ 2 * M / d := by
      rw [hG_eq]
      have hAT : A * T ≤ M * T := by
        exact mul_le_mul_of_nonneg_right hA_le_M hT_nonneg
      have hMU : M * T ≤ M * U := by
        exact mul_le_mul_of_nonneg_left hT_le_U hM_nonneg
      have hUd : M * U ≤ M * (1 / d) := by
        exact mul_le_mul_of_nonneg_left hU_le_one_div_d hM_nonneg
      have hdiv : M * (1 / d) = M / d := by
        simp [div_eq_mul_inv]
      have hUd' : 2 * (M * U) ≤ 2 * M / d := by
        have htmp :=
          mul_le_mul_of_nonneg_left hUd (show (0 : ℝ) ≤ 2 by norm_num)
        simpa [hdiv, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using htmp
      calc
        2 * A * T ≤ 2 * (M * T) := by nlinarith
        _ ≤ 2 * (M * U) := by nlinarith [hMU]
        _ ≤ 2 * M / d := hUd'
    -- Insert part `(1)` at `a j` and control the quadratic remainder by the telescoping bound.
    have htarget :
        Finset.sum (Finset.range (k + 1 - j))
          (fun m ↦ (2 / (j + m + 2 * p : ℝ)) * b (j + m)) ≤
            4 * M / d := by
      have hupper : a j + (A / 2) * G ≤ 4 * M / d := by
        calc
          a j + (A / 2) * G ≤ 2 * M / d + 2 * M / d := add_le_add haj hremainder
          _ = 4 * M / d := by ring
      exact le_trans hsum hupper
    dsimp [M, d] at htarget ⊢
    simpa [mul_assoc, mul_left_comm, mul_comm] using htarget
  · have hA_nonpos : A ≤ 0 := le_of_not_ge hA_nonneg
    have hG_nonneg : 0 ≤ G := by
      dsimp [G]
      refine Finset.sum_nonneg ?_
      intro m hm
      positivity
    have hremainder_nonpos : (A / 2) * G ≤ 0 := by
      nlinarith
    have htarget :
        Finset.sum (Finset.range (k + 1 - j))
          (fun m ↦ (2 / (j + m + 2 * p : ℝ)) * b (j + m)) ≤
            4 * M / d := by
      have hupper : a j + (A / 2) * G ≤ 4 * M / d := by
        have hMd_nonneg : 0 ≤ M / d := by
          exact div_nonneg hM_nonneg hd_pos.le
        have hupper₁ : a j + (A / 2) * G ≤ 2 * M / d := by
          calc
            a j + (A / 2) * G ≤ 2 * M / d + 0 := add_le_add haj hremainder_nonpos
            _ = 2 * M / d := by ring
        have hupper₂ : 2 * M / d ≤ 4 * M / d := by
          calc
            2 * M / d = 2 * (M / d) := by ring
            _ ≤ 4 * (M / d) := by
                  exact mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ 4 by norm_num) hMd_nonneg
            _ = 4 * M / d := by ring
        exact le_trans hupper₁ hupper₂
      exact le_trans hsum hupper
    dsimp [M, d] at htarget ⊢
    simpa [mul_assoc, mul_left_comm, mul_comm] using htarget

omit ha_nonneg hstep ha_le_b in
/-- The sum of diminishing weights over an interval is at least the interval length times its
smallest weight. -/
lemma shifted_stepsize_sum_lower
    (j k : ℕ) (hjk : j ≤ k) :
    2 * ((k + 1 - j : ℕ) : ℝ) / (k + 2 * p : ℝ) ≤
      Finset.sum (Finset.range (k + 1 - j)) (fun m ↦ 2 / (j + m + 2 * p : ℝ)) := by
  -- Compare each denominator `j + m + 2p` with the largest one `k + 2p` on the tail interval.
  have hterm :
      ∀ m ∈ Finset.range (k + 1 - j),
        2 / (k + 2 * p : ℝ) ≤ 2 / (j + m + 2 * p : ℝ) := by
    intro m hm
    have hm_lt : m < k + 1 - j := Finset.mem_range.mp hm
    have hindex_le : j + m ≤ k := by
      omega
    have hsmall_pos : 0 < (j + m + 2 * p : ℝ) := by
      positivity
    have hsmall_le_big : (j + m + 2 * p : ℝ) ≤ (k + 2 * p : ℝ) := by
      have hindex_le_real : (j + m : ℝ) ≤ k := by
        exact_mod_cast hindex_le
      nlinarith
    have hrecip :
        (1 / (k + 2 * p : ℝ)) ≤ 1 / (j + m + 2 * p : ℝ) := by
      exact one_div_le_one_div_of_le hsmall_pos hsmall_le_big
    have hscaled :
        2 * (1 / (k + 2 * p : ℝ)) ≤ 2 * (1 / (j + m + 2 * p : ℝ)) := by
      exact mul_le_mul_of_nonneg_left hrecip (by norm_num)
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hscaled
  have hconst_sum :
      Finset.sum (Finset.range (k + 1 - j)) (fun _ ↦ 2 / (k + 2 * p : ℝ)) =
        ((k + 1 - j : ℕ) : ℝ) * (2 / (k + 2 * p : ℝ)) := by
    simp
  -- Sum the pointwise comparison and rewrite the constant sum into the textbook lower bound.
  calc
    2 * ((k + 1 - j : ℕ) : ℝ) / (k + 2 * p : ℝ) =
        ((k + 1 - j : ℕ) : ℝ) * (2 / (k + 2 * p : ℝ)) := by
          ring
    _ = Finset.sum (Finset.range (k + 1 - j)) (fun _ ↦ 2 / (k + 2 * p : ℝ)) := by
          symm
          simp [mul_comm]
    _ ≤ Finset.sum (Finset.range (k + 1 - j)) (fun m ↦ 2 / (j + m + 2 * p : ℝ)) := by
          exact Finset.sum_le_sum fun m hm ↦ hterm m hm

/-- Every positive-start interval contains a dissipative value bounded by the recurrence control
constant times the ratio of the terminal shifted index to the weighted interval length. -/
lemma exists_interval_index_le_tail_bound
    (j k : ℕ) (hj : 1 ≤ j) (hjk : j ≤ k) :
    ∃ m ∈ Finset.range (k + 1 - j),
      b (j + m) ≤
        (2 * max A ((((p - 1 : ℕ) : ℝ) * a 0)) * (k + 2 * p : ℝ)) /
          ((((j + 2 * p - 2 : ℕ) : ℝ) * (((k + 1 - j : ℕ) : ℝ)))) := by
  let M : ℝ := max A ((((p - 1 : ℕ) : ℝ) * a 0))
  let N : ℕ := k + 1 - j
  let d : ℝ := (j + 2 * p - 2 : ℝ)
  let B : ℝ := (2 * M * (k + 2 * p : ℝ)) / (d * (N : ℝ))
  have hM_nonneg : 0 ≤ M := control_nonneg a A p (ha_nonneg 0)
  have hN_pos_nat : 0 < N := by
    dsimp [N]
    omega
  have hN_pos : 0 < (N : ℝ) := by
    exact_mod_cast hN_pos_nat
  have hd_pos : 0 < d := by
    dsimp [d]
    have hj_real : (1 : ℝ) ≤ j := by
      exact_mod_cast hj
    have hp_real : (1 : ℝ) ≤ p := by
      exact_mod_cast hp
    nlinarith
  have hk_shift_pos : 0 < (k + 2 * p : ℝ) := by
    positivity
  have hB_nonneg : 0 ≤ B := by
    dsimp [B]
    exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hM_nonneg) hk_shift_pos.le)
      (mul_nonneg hd_pos.le hN_pos.le)
  by_contra hnone
  have htail_lt : ∀ m ∈ Finset.range N, B < b (j + m) := by
    intro m hm
    by_contra hbm
    apply hnone
    refine ⟨m, by simpa [N] using hm, ?_⟩
    have hbm' : b (j + m) ≤ B := le_of_not_gt hbm
    have hcast_d : (((j + 2 * p - 2 : ℕ) : ℝ)) = d := by
      dsimp [d]
      have hnat : 2 ≤ j + 2 * p := by
        omega
      rw [Nat.cast_sub hnat]
      norm_num [Nat.cast_add, Nat.cast_mul]
    dsimp [B, N, M] at hbm'
    simpa [d, hcast_d] using hbm'
  have hweight_pos :
      ∀ m ∈ Finset.range N, 0 < 2 / (j + m + 2 * p : ℝ) := by
    intro m hm
    have hden_pos : 0 < (j + m + 2 * p : ℝ) := by
      exact_mod_cast (show 0 < j + m + 2 * p by omega)
    exact div_pos (by norm_num) hden_pos
  have hscaled_strict :
      Finset.sum (Finset.range N) (fun m ↦ (2 / (j + m + 2 * p : ℝ)) * B) <
        Finset.sum (Finset.range N) (fun m ↦ (2 / (j + m + 2 * p : ℝ)) * b (j + m)) := by
    -- If every tail value is strictly larger than `B`, then so is every weighted term.
    refine Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.2 (Nat.ne_of_gt hN_pos_nat)) ?_
    intro m hm
    exact mul_lt_mul_of_pos_left (htail_lt m hm) (hweight_pos m hm)
  have hscaled_eq :
      Finset.sum (Finset.range N) (fun m ↦ (2 / (j + m + 2 * p : ℝ)) * B) =
        B * Finset.sum (Finset.range N) (fun m ↦ 2 / (j + m + 2 * p : ℝ)) := by
    calc
      Finset.sum (Finset.range N) (fun m ↦ (2 / (j + m + 2 * p : ℝ)) * B) =
          Finset.sum (Finset.range N) (fun m ↦ B * (2 / (j + m + 2 * p : ℝ))) := by
            refine Finset.sum_congr rfl ?_
            intro m hm
            ring
      _ = B * Finset.sum (Finset.range N) (fun m ↦ 2 / (j + m + 2 * p : ℝ)) := by
            rw [Finset.mul_sum]
  have hlower_weighted :
      B * (2 * (N : ℝ) / (k + 2 * p : ℝ)) ≤
        Finset.sum (Finset.range N) (fun m ↦ (2 / (j + m + 2 * p : ℝ)) * B) := by
    rw [hscaled_eq]
    exact mul_le_mul_of_nonneg_left
      (shifted_stepsize_sum_lower (p := p) (hp := hp) j k hjk)
      hB_nonneg
  have hbase_eq : B * (2 * (N : ℝ) / (k + 2 * p : ℝ)) = 4 * M / d := by
    dsimp [B]
    field_simp [hd_pos.ne', hN_pos.ne', hk_shift_pos.ne']
    ring
  have hstrict :
      4 * M / d <
        Finset.sum (Finset.range N) (fun m ↦ (2 / (j + m + 2 * p : ℝ)) * b (j + m)) := by
    calc
      4 * M / d = B * (2 * (N : ℝ) / (k + 2 * p : ℝ)) := by
        symm
        exact hbase_eq
      _ ≤ Finset.sum (Finset.range N) (fun m ↦ (2 / (j + m + 2 * p : ℝ)) * B) := hlower_weighted
      _ < Finset.sum (Finset.range N) (fun m ↦ (2 / (j + m + 2 * p : ℝ)) * b (j + m)) :=
        hscaled_strict
  have hupper :=
    tail_weighted_sum_le_four_control_div
      (a := a) (b := b) (A := A) (p := p) hp ha_nonneg hstep ha_le_b j k hj hjk
  dsimp [M, N, d] at hstrict hupper
  exact (not_lt_of_ge hupper) hstrict

omit ha_nonneg hstep ha_le_b in
/-- For the interval starting at half the terminal index plus two, the shifted endpoint ratio is
bounded by four divided by the terminal index minus two. -/
private lemma half_tail_ratio_le_four_div
    {k : ℕ} (hk : 3 ≤ k) :
    let j := k / 2 + 2
    ((k + 2 * p : ℕ) : ℝ) /
        ((((j + 2 * p - 2 : ℕ) : ℝ) * (((k + 1 - j : ℕ) : ℝ)))) ≤
      4 / (((k - 2 : ℕ) : ℝ)) := by
  -- Isolate the arithmetic compression after fixing the textbook choice `j = k / 2 + 2`.
  dsimp
  have hk_sub_pos : 0 < ((k - 2 : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < k - 2 by omega)
  have hj_factor_pos : 0 < ((k / 2 + 2 + 2 * p - 2 : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < k / 2 + 2 + 2 * p - 2 by omega)
  have hlen_pos : 0 < ((k + 1 - (k / 2 + 2) : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < k + 1 - (k / 2 + 2) by omega)
  have hprod_pos :
      0 <
        (((k / 2 + 2 + 2 * p - 2 : ℕ) : ℝ) *
          (((k + 1 - (k / 2 + 2) : ℕ) : ℝ))) := by
    exact mul_pos hj_factor_pos hlen_pos
  have hfirst_nat : k + 2 * p ≤ 2 * (k / 2 + 2 + 2 * p - 2) := by
    omega
  have hsecond_nat : k - 2 ≤ 2 * (k + 1 - (k / 2 + 2)) := by
    omega
  have hfirst :
      ((k + 2 * p : ℕ) : ℝ) ≤ 2 * ((k / 2 + 2 + 2 * p - 2 : ℕ) : ℝ) := by
    exact_mod_cast hfirst_nat
  have hsecond :
      ((k - 2 : ℕ) : ℝ) ≤ 2 * ((k + 1 - (k / 2 + 2) : ℕ) : ℝ) := by
    exact_mod_cast hsecond_nat
  have hcross :
      ((k + 2 * p : ℕ) : ℝ) * ((k - 2 : ℕ) : ℝ) ≤
        4 *
          (((k / 2 + 2 + 2 * p - 2 : ℕ) : ℝ) *
            ((k + 1 - (k / 2 + 2) : ℕ) : ℝ)) := by
    nlinarith
  field_simp [hprod_pos.ne', hk_sub_pos.ne']
  nlinarith [hcross]

include ha_nonneg hstep ha_le_b

/-- A diminishing-step scalar recurrence has a dissipative value in each half-tail interval
bounded by eight times its control constant divided by the terminal index minus two. -/
theorem exists_half_tail_index_le_sublinear_bound
    {k : ℕ} (hk : 3 ≤ k) :
    ∃ n ∈ Set.Icc (k / 2 + 2) k,
      b n ≤
        (8 * max A ((((p - 1 : ℕ) : ℝ) * a 0))) /
          (((k - 2 : ℕ) : ℝ)) := by
  let j : ℕ := k / 2 + 2
  have hj : 1 ≤ j := by
    dsimp [j]
    omega
  have hjk : j ≤ k := by
    dsimp [j]
    omega
  obtain ⟨m, hm, hbm⟩ :=
    exists_interval_index_le_tail_bound
      (a := a) (b := b) (A := A) (p := p) hp ha_nonneg hstep ha_le_b j k hj hjk
  let n : ℕ := j + m
  have hm_lt : m < k + 1 - j := Finset.mem_range.mp hm
  have hn_mem : n ∈ Set.Icc (k / 2 + 2) k := by
    constructor
    · dsimp [n, j]
      omega
    · dsimp [n, j]
      omega
  let M : ℝ := max A ((((p - 1 : ℕ) : ℝ) * a 0))
  have hM_nonneg : 0 ≤ M := control_nonneg a A p (ha_nonneg 0)
  have hratio :
      ((k + 2 * p : ℕ) : ℝ) /
          ((((j + 2 * p - 2 : ℕ) : ℝ) * (((k + 1 - j : ℕ) : ℝ)))) ≤
        4 / (((k - 2 : ℕ) : ℝ)) := by
    dsimp [j]
    simpa using (half_tail_ratio_le_four_div (p := p) (hp := hp) (k := k) hk)
  have hscaled_ratio :
      (2 * M) *
          (((k + 2 * p : ℕ) : ℝ) /
            (((j + 2 * p - 2 : ℕ) : ℝ) * ((k + 1 - j : ℕ) : ℝ))) ≤
        (2 * M) * (4 / ((k - 2 : ℕ) : ℝ)) := by
    exact mul_le_mul_of_nonneg_left hratio (by nlinarith)
  have hbound :
      b n ≤ (8 * M) / (((k - 2 : ℕ) : ℝ)) := by
    have hbm' :
        b n ≤
          (2 * M) *
            (((k + 2 * p : ℕ) : ℝ) /
              (((j + 2 * p - 2 : ℕ) : ℝ) * ((k + 1 - j : ℕ) : ℝ))) := by
      dsimp [n, M] at hbm ⊢
      have hd_pos :
          0 <
            (((j + 2 * p - 2 : ℕ) : ℝ) * ((k + 1 - j : ℕ) : ℝ)) := by
        have hjd_pos : 0 < ((j + 2 * p - 2 : ℕ) : ℝ) := by
          exact_mod_cast (show 0 < j + 2 * p - 2 by omega)
        have hlen_pos : 0 < ((k + 1 - j : ℕ) : ℝ) := by
          exact_mod_cast (show 0 < k + 1 - j by omega)
        exact mul_pos hjd_pos hlen_pos
      have hrewrite :
          (2 * max A ((((p - 1 : ℕ) : ℝ) * a 0)) * (k + 2 * p : ℝ)) /
              (((j + 2 * p - 2 : ℕ) : ℝ) * ((k + 1 - j : ℕ) : ℝ)) =
            (2 * M) *
              (((k + 2 * p : ℕ) : ℝ) /
                (((j + 2 * p - 2 : ℕ) : ℝ) * ((k + 1 - j : ℕ) : ℝ))) := by
        dsimp [M]
        norm_num [Nat.cast_add, Nat.cast_mul]
        ring
      have hbm0 :
          b n ≤
            (2 * max A ((((p - 1 : ℕ) : ℝ) * a 0)) * (k + 2 * p : ℝ)) /
              (((j + 2 * p - 2 : ℕ) : ℝ) * ((k + 1 - j : ℕ) : ℝ)) := by
        simpa [n, Nat.cast_add, Nat.cast_mul, add_assoc, add_left_comm, add_comm] using hbm
      rwa [hrewrite] at hbm0
    have hfinal_rewrite : (2 * M) * (4 / ((k - 2 : ℕ) : ℝ)) = (8 * M) / ((k - 2 : ℕ) : ℝ) := by
      ring
    calc
      b n ≤ (2 * M) * (((k + 2 * p : ℕ) : ℝ) /
          (((j + 2 * p - 2 : ℕ) : ℝ) * ((k + 1 - j : ℕ) : ℝ))) := hbm'
      _ ≤ (2 * M) * (4 / ((k - 2 : ℕ) : ℝ)) := hscaled_ratio
      _ = (8 * M) / ((k - 2 : ℕ) : ℝ) := hfinal_rewrite
  exact ⟨n, hn_mem, by simpa [M] using hbound⟩

end

end

end DiminishingStepRecurrence
