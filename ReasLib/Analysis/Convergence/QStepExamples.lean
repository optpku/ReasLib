/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convergence.QOrder
public import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# An alternating factorial example for Q-convergence

The sequence alternates between `1 / (n + 1)!` and `2 / (n + 1)!`
after its initial term. The norm of each step divided by the current
error tends to one, while the next-to-current error ratio is two at every
odd index. Thus the limit of the normalized step lengths alone does not
imply Q-superlinear convergence.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Section 1.5.
-/

public section

open Filter

namespace QConvergence

noncomputable section

/-- The alternating factorial sequence starts at `1` and has successive pairs
`1 / (n + 1)!` and `2 / (n + 1)!`. -/
@[expose] def alternatingFactorial : ℕ → ℝ
  | 0 => 1
  | n + 1 =>
      let i := n / 2 + 1
      if n % 2 = 0 then 1 / (Nat.factorial i : ℝ) else 2 / (Nat.factorial i : ℝ)

/-- At index `n + 1`, the alternating factorial sequence takes `1 / (n / 2 + 1)!`
for even `n` and `2 / (n / 2 + 1)!` for odd `n`. -/
theorem alternatingFactorial_succ (n : ℕ) :
    alternatingFactorial (n + 1) =
      let i := n / 2 + 1
      if n % 2 = 0 then 1 / (Nat.factorial i : ℝ) else 2 / (Nat.factorial i : ℝ) := by
  rfl

/-- The odd and even terms of each pair are `1 / (n + 1)!` and `2 / (n + 1)!`, respectively. -/
lemma alternatingFactorial_pair (n : ℕ) :
    alternatingFactorial (2 * n + 1) =
        1 / (Nat.factorial (n + 1) : ℝ) ∧
      alternatingFactorial (2 * n + 2) =
        2 / (Nat.factorial (n + 1) : ℝ) := by
  constructor
  · -- The odd term is the first element of the next factorial pair.
    calc
      alternatingFactorial (2 * n + 1)
        = let i := (2 * n) / 2 + 1
            if (2 * n) % 2 = 0 then 1 / (Nat.factorial i : ℝ) else 2 / (Nat.factorial i : ℝ) := by
            simpa using alternatingFactorial_succ (2 * n)
      _ = 1 / (Nat.factorial (n + 1) : ℝ) := by
            simp
  · -- The even term is the second element of the same factorial pair.
    calc
      alternatingFactorial (2 * n + 2)
        = let i := (2 * n + 1) / 2 + 1
            if (2 * n + 1) % 2 = 0 then
              1 / (Nat.factorial i : ℝ)
            else
              2 / (Nat.factorial i : ℝ) := by
            convert alternatingFactorial_succ (2 * n + 1) using 1
      _ = 2 / (Nat.factorial (n + 1) : ℝ) := by
            have hdiv : (2 * n + 1) / 2 = n := by
              omega
            have hmod : (2 * n + 1) % 2 = 1 := by
              omega
            simp [hdiv, hmod]

/-- At every index `k`, the absolute defect of the alternating factorial step ratio from `1`
is at most `1 / (k + 1)`. -/
lemma alternatingFactorial_stepRatio_bound (k : ℕ) :
    |‖alternatingFactorial (k + 1) - alternatingFactorial k‖ /
        ‖alternatingFactorial k‖ - 1| ≤
      1 / (k + 1 : ℝ) := by
  rcases k with _ | k
  · -- The initial index is a direct computation.
    norm_num [alternatingFactorial]
  · rcases Nat.even_or_odd k with hk | hk
    · rcases hk with ⟨n, rfl⟩
      rcases alternatingFactorial_pair n with ⟨hodd, heven⟩
      have hfac_pos : 0 < (Nat.factorial (n + 1) : ℝ) := by
        exact_mod_cast Nat.factorial_pos (n + 1)
      have hsub :
          (2 / (Nat.factorial (n + 1) : ℝ) : ℝ) - 1 / (Nat.factorial (n + 1) : ℝ) =
            1 / (Nat.factorial (n + 1) : ℝ) := by
        field_simp [hfac_pos.ne']
        ring
      have hone_div_ne : (1 / (Nat.factorial (n + 1) : ℝ) : ℝ) ≠ 0 := by
        positivity
      have hratio :
          ‖alternatingFactorial (2 * n + 2) -
              alternatingFactorial (2 * n + 1)‖ /
            ‖alternatingFactorial (2 * n + 1)‖ =
              1 := by
        -- On odd indices the step is exactly one current error.
        rw [heven, hodd]
        calc
          ‖(2 / (Nat.factorial (n + 1) : ℝ) : ℝ) - 1 / (Nat.factorial (n + 1) : ℝ)‖ /
              ‖(1 / (Nat.factorial (n + 1) : ℝ) : ℝ)‖
            = ‖(1 / (Nat.factorial (n + 1) : ℝ) : ℝ)‖ /
                ‖(1 / (Nat.factorial (n + 1) : ℝ) : ℝ)‖ := by
                  rw [hsub]
          _ = 1 := by
                rw [div_self (norm_ne_zero_iff.2 hone_div_ne)]
      have hratio' :
          ‖alternatingFactorial (n + (n + 2)) -
              alternatingFactorial (n + (n + 1))‖ /
            ‖alternatingFactorial (n + (n + 1))‖ =
              1 := by
        simpa [two_mul, add_assoc, add_left_comm, add_comm] using hratio
      calc
        |‖alternatingFactorial (n + (n + 2)) -
            alternatingFactorial (n + (n + 1))‖ /
            ‖alternatingFactorial (n + (n + 1))‖ - 1|
          = |(1 : ℝ) - 1| := by
              rw [hratio']
        _ = 0 := by norm_num
        _ ≤ 1 / (↑(n + n + 1) + 1) := by positivity
    · rcases hk with ⟨n, rfl⟩
      rcases alternatingFactorial_pair n with ⟨_, heven⟩
      rcases alternatingFactorial_pair (n + 1) with ⟨hoddNext, _⟩
      have hoddNext' :
          alternatingFactorial (2 * n + 3) =
            1 / (Nat.factorial (n + 2) : ℝ) := by
        simpa [two_mul, add_assoc, add_left_comm, add_comm] using hoddNext
      have hfac_pos : 0 < (Nat.factorial (n + 1) : ℝ) := by
        exact_mod_cast Nat.factorial_pos (n + 1)
      have hfac_succ :
          (Nat.factorial (n + 2) : ℝ) = (n + 2 : ℝ) * (Nat.factorial (n + 1) : ℝ) := by
        exact_mod_cast (Nat.factorial_succ (n + 1))
      have hmul_pos : 0 < (n + 2 : ℝ) * (Nat.factorial (n + 1) : ℝ) := by
        positivity
      have hratio :
          ‖alternatingFactorial (2 * n + 3) -
              alternatingFactorial (2 * n + 2)‖ /
            ‖alternatingFactorial (2 * n + 2)‖ =
              1 - 1 / (2 * (n + 2 : ℝ)) := by
        -- On even indices the defect is `1 / (2 * (n + 2))`.
        rw [hoddNext', heven, hfac_succ]
        rw [Real.norm_eq_abs, Real.norm_eq_abs]
        have hneg :
            (1 / ((n + 2 : ℝ) * (Nat.factorial (n + 1) : ℝ)) -
                2 / (Nat.factorial (n + 1) : ℝ) : ℝ) < 0 := by
          have hn2_pos : (0 : ℝ) < (n + 2 : ℝ) := by
            positivity
          field_simp [hfac_pos.ne', hmul_pos.ne']
          nlinarith
        rw [abs_of_neg hneg]
        have hden_nonneg : 0 ≤ (2 / (Nat.factorial (n + 1) : ℝ) : ℝ) := by
          positivity
        rw [abs_of_nonneg hden_nonneg]
        field_simp [hfac_pos.ne', hmul_pos.ne']
        ring
      have htail_pos : 0 < (2 * n + 3 : ℝ) := by
        positivity
      have hbound :
          1 / (2 * (n + 2 : ℝ)) ≤ 1 / (2 * n + 3 : ℝ) := by
        have hden_le : (2 * n + 3 : ℝ) ≤ 2 * (n + 2 : ℝ) := by
          nlinarith
        exact one_div_le_one_div_of_le htail_pos hden_le
      have hbound' :
          1 / (2 * (n + 2 : ℝ)) ≤ 1 / (↑(2 * n + 1 + 1) + 1) := by
        have hbound_simpl :
            (↑n + 2 : ℝ)⁻¹ * 2⁻¹ ≤ (2 * ↑n + 3 : ℝ)⁻¹ := by
          simpa [one_div, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hbound
        have hrhs : (2 * ↑n + 3 : ℝ)⁻¹ = (2 * ↑n + 1 + 1 + 1 : ℝ)⁻¹ := by
          ring_nf
        simpa [one_div, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using
          hbound_simpl.trans_eq hrhs
      have hratio'' :
          ‖alternatingFactorial (2 * n + 1 + 1 + 1) -
              alternatingFactorial (2 * n + 1 + 1)‖ /
            ‖alternatingFactorial (2 * n + 1 + 1)‖ =
              1 - 1 / (2 * (n + 2 : ℝ)) := by
        exact hratio
      calc
        |‖alternatingFactorial (2 * n + 1 + 1 + 1) -
            alternatingFactorial (2 * n + 1 + 1)‖ /
            ‖alternatingFactorial (2 * n + 1 + 1)‖ - 1|
          = |(1 - 1 / (2 * (n + 2 : ℝ)) : ℝ) - 1| := by
              rw [hratio'']
        _ = 1 / (2 * (n + 2 : ℝ)) := by
              have hnonneg : 0 ≤ 1 / (2 * (n + 2 : ℝ)) := by
                positivity
              have hrewrite :
                  (1 - 1 / (2 * (n + 2 : ℝ)) : ℝ) - 1 =
                    -(1 / (2 * (n + 2 : ℝ))) := by
                ring
              rw [hrewrite, abs_neg, abs_of_nonneg hnonneg]
        _ ≤ 1 / (↑(2 * n + 1 + 1) + 1) := hbound'

/-- At each odd index the alternating factorial sequence has first-order Q-error ratio `2`
relative to `0`. -/
lemma alternatingFactorial_qErrorRatio_odd (n : ℕ) :
    qErrorRatio alternatingFactorial 0 1 (2 * n + 1) = 2 := by
  rcases alternatingFactorial_pair n with ⟨hodd, heven⟩
  let f : ℝ := Nat.factorial (n + 1)
  have hfac_pos : 0 < (Nat.factorial (n + 1) : ℝ) := by
    exact_mod_cast Nat.factorial_pos (n + 1)
  have hnum_nonneg : 0 ≤ (2 / f : ℝ) := by
    positivity
  have hden_nonneg : 0 ≤ (1 / f : ℝ) := by
    positivity
  have hnum_eq : ‖(2 / f : ℝ) - 0‖ = 2 / f := by
    rw [sub_zero, Real.norm_eq_abs, abs_of_nonneg hnum_nonneg]
  have hden_eq : Real.rpow ‖(1 / f : ℝ) - 0‖ 1 = 1 / f := by
    rw [sub_zero, Real.norm_eq_abs, abs_of_nonneg hden_nonneg]
    exact Real.rpow_one _
  -- Rewrite the `Q`-ratio at `α = 1` using the explicit odd-even pair formulas.
  calc
    qErrorRatio alternatingFactorial 0 1 (2 * n + 1)
      = (2 / f) / (1 / f) := by
          rw [qErrorRatio_apply, heven, hodd, hnum_eq, hden_eq]
    _ = 2 := by
      calc
        (2 / f) / (1 / f) = 2 * (f⁻¹ * f) := by
          simp [div_eq_mul_inv, mul_assoc]
        _ = 2 := by
          rw [inv_mul_cancel₀ hfac_pos.ne', mul_one]

/-- The alternating factorial sequence has normalized step lengths tending to `1`
relative to `0`. -/
theorem alternatingFactorial_stepRatio_tendsto_one :
    Tendsto
      (fun k ↦
        ‖alternatingFactorial (k + 1) - alternatingFactorial k‖ /
          ‖alternatingFactorial k‖)
      atTop (nhds 1) := by
  have hbound :
      ∀ k : ℕ,
        ‖‖alternatingFactorial (k + 1) -
              alternatingFactorial k‖ /
            ‖alternatingFactorial k‖ - 1‖ ≤
          1 / (k + 1 : ℝ) := by
    intro k
    -- Use the explicit reciprocal tail bound from the pairwise formulas.
    simpa [Real.norm_eq_abs] using
      alternatingFactorial_stepRatio_bound k
  have hzero :
      Tendsto
        (fun k ↦
          ‖alternatingFactorial (k + 1) - alternatingFactorial k‖ /
            ‖alternatingFactorial k‖ - 1)
        atTop (nhds 0) := by
    exact squeeze_zero_norm hbound tendsto_one_div_add_atTop_nhds_zero_nat
  -- The bound forces the defect from `1` to vanish.
  simpa using
    hzero.add (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (nhds 1))

/-- The alternating factorial sequence does not converge Q-superlinearly to `0`. -/
theorem alternatingFactorial_not_qSuperlinear_zero :
    ¬ HasQSuperlinearConvergenceTo alternatingFactorial 0 := by
  intro hq
  have hsubseq : Tendsto (fun n : ℕ ↦ 2 * n + 1) atTop atTop := by
    -- The odd indices form a cofinal subsequence of `ℕ`.
    apply tendsto_atTop_mono _ tendsto_id
    intro n
    change n ≤ 2 * n + 1
    omega
  have hratio_subseq :
      Tendsto (fun n ↦ qErrorRatio alternatingFactorial 0 1 (2 * n + 1))
        atTop (nhds 0) := by
    exact hq.ratio_tendsto.comp hsubseq
  have hconst_to_zero :
      Tendsto (fun n : ℕ ↦ (2 : ℝ)) atTop (nhds 0) := by
    convert hratio_subseq using 1
    ext n
    symm
    exact alternatingFactorial_qErrorRatio_odd n
  have hconst_to_two :
      Tendsto (fun n : ℕ ↦ (2 : ℝ)) atTop (nhds 2) := tendsto_const_nhds
  -- The same constant sequence cannot converge to both `0` and `2`.
  have : (0 : ℝ) = 2 := tendsto_nhds_unique hconst_to_zero hconst_to_two
  norm_num at this

/-- There exists a real sequence whose normalized step lengths relative to `0` tend to `1`
but which does not converge Q-superlinearly to `0`. -/
theorem exists_stepRatio_one_not_qSuperlinear :
    ∃ x : ℕ → ℝ,
      Tendsto (fun k ↦ ‖x (k + 1) - x k‖ / ‖x k‖) atTop (nhds 1) ∧
        ¬ HasQSuperlinearConvergenceTo x 0 := by
  -- Package the explicit counterexample established above.
  exact ⟨alternatingFactorial,
    alternatingFactorial_stepRatio_tendsto_one,
    alternatingFactorial_not_qSuperlinear_zero⟩

end

end QConvergence
