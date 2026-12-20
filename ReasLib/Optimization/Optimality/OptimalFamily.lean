/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Integration reference: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Data.PNat.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Filter.Extr
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Optimal parameter families

`ParameterChoice.IsOptimalParameterFamily` compares each parameter's
objective value with all values on the admissible set for that index.
The admissible sets may vary with the index. Reindexing by successor
and imposing membership gives the equivalent formulation with
admissible minimizers at each positive natural index.

## References

* Curtis R. Vogel, *Computational Methods for Inverse Problems*
  (2002), Chapter 7.
-/

public section

namespace ParameterChoice

universe u

/-- A parameter family `a` is optimal for an `n`-indexed objective family on an
`n`-indexed admissible family when `a n` minimizes the `n`th objective on the
`n`th admissible set for every data size `n`. In the sense of `IsMinOn`, this
means `objective n (a n) ≤ objective n x` for every `x ∈ admissible n`.
Membership of `a n` in `admissible n` is optional. -/
@[expose] def IsOptimalParameterFamily {τ : Type u}
    (objective : ℕ → τ → ℝ) (admissible : ℕ → Set τ) (a : ℕ → τ) : Prop :=
  ∀ n, IsMinOn (objective n) (admissible n) (a n)

/-- The defining pointwise minimizer characterization of
`IsOptimalParameterFamily`. -/
theorem isOptimalParameterFamily_iff {τ : Type u}
    (objective : ℕ → τ → ℝ) (admissible : ℕ → Set τ) (a : ℕ → τ) :
    IsOptimalParameterFamily objective admissible a ↔
      ∀ n, IsMinOn (objective n) (admissible n) (a n) := Iff.rfl

/-- For a constant admissible set `S`, `IsOptimalParameterFamily` is equivalent
to minimizing each objective `objective n` on `S`. -/
theorem isOptimalParameterFamily_const_iff {τ : Type u}
    (objective : ℕ → τ → ℝ) (S : Set τ) (a : ℕ → τ) :
    IsOptimalParameterFamily objective (fun _ ↦ S) a ↔
      ∀ n, IsMinOn (objective n) S (a n) := Iff.rfl

/-- Reindexing natural-indexed objectives, admissible sets and parameters by
Nat.succ gives an admissible optimal family exactly when each parameter
at a positive natural index belongs to its admissible set and minimizes
its objective there. -/
theorem isOptimalParameterFamily_succ_iff {τ : Type u}
    (objective : ℕ → τ → ℝ) (admissible : ℕ → Set τ) (a : ℕ → τ) :
    ((∀ n : ℕ, a n.succ ∈ admissible n.succ) ∧
      IsOptimalParameterFamily (fun n ↦ objective n.succ) (fun n ↦ admissible n.succ)
        (fun n ↦ a n.succ)) ↔
    ∀ n : ℕ+, a n ∈ admissible n ∧ IsMinOn (objective n) (admissible n) (a n) := by
  rw [isOptimalParameterFamily_iff]
  constructor
  · rintro ⟨h_mem, h_min⟩ n
    exact ⟨by simpa only [Nat.succ_eq_add_one, PNat.natPred_add_one] using h_mem n.natPred,
      by simpa only [Nat.succ_eq_add_one, PNat.natPred_add_one] using h_min n.natPred⟩
  · intro h
    exact ⟨fun n ↦ by simpa only [Nat.succPNat_coe] using (h n.succPNat).1,
      fun n ↦ by simpa only [Nat.succPNat_coe] using (h n.succPNat).2⟩

/-- A pointwise optimal parameter family has objective value at most that of
every admissible competitor at the same index. -/
lemma IsOptimalParameterFamily.le_of_mem
    {τ : Type*}
    {objective : ℕ → τ → ℝ}
    {admissible : ℕ → Set τ}
    {α : ℕ → τ}
    (hα :
      ParameterChoice.IsOptimalParameterFamily
        objective admissible α)
    {n : ℕ} {x : τ}
    (hx : x ∈ admissible n) :
    objective n (α n) ≤ objective n x := by
  -- Unpack the owner definition to the pointwise `IsMinOn` comparison.
  have hmin_n : IsMinOn (objective n) (admissible n) (α n) :=
    (ParameterChoice.isOptimalParameterFamily_iff objective admissible α).1 hα n
  rw [isMinOn_iff] at hmin_n
  exact hmin_n x hx

/-- An eventual strict objective gap for all nonnegative rescalings outside
each neighborhood of one forces the minimizer-to-benchmark ratio to tend to one. -/
lemma tendsto_div_of_optimality_gap
    (objective : ℕ → ℝ → ℝ) {alphaE β : ℕ → ℝ}
    (h_alphaE :
      ParameterChoice.IsOptimalParameterFamily
        (objective)
        (fun _ ↦ Set.Ici (0 : ℝ))
        alphaE)
    (h_alphaE_admissible : ∀ n, 0 ≤ alphaE n)
    (h_beta_pos : ∀ᶠ n : ℕ in Filter.atTop, 0 < β n)
    (h_gap :
      ∀ ε : ℝ, 0 < ε → ε < 1 →
        ∀ᶠ n : ℕ in Filter.atTop,
          ∀ t : ℝ, 0 ≤ t → ε ≤ dist t 1 →
            objective n (β n) <
              objective n (t * β n)) :
    Filter.Tendsto (fun n ↦ alphaE n / β n) Filter.atTop (nhds 1) := by
  let tN : ℕ → ℝ := fun n ↦ alphaE n / β n
  have h_alphaE_le_beta :
      ∀ᶠ n : ℕ in Filter.atTop,
        objective n (alphaE n) ≤
          objective n (β n) := by
    filter_upwards [h_beta_pos] with n hn_beta
    -- Compare the optimal family against the positive benchmark, which lies in `α ≥ 0`.
    exact
      IsOptimalParameterFamily.le_of_mem
        (hα := h_alphaE) (n := n) (x := β n) (show β n ∈ Set.Ici (0 : ℝ) from hn_beta.le)
  refine Metric.tendsto_nhds.2 ?_
  intro ε h_ε
  let δ : ℝ := min ε (1 / 2 : ℝ)
  have h_δ_pos : 0 < δ := by
    dsimp [δ]
    exact lt_min h_ε (by norm_num)
  have h_δ_lt_one : δ < 1 := by
    dsimp [δ]
    exact lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  filter_upwards [h_beta_pos, h_alphaE_le_beta, h_gap δ h_δ_pos h_δ_lt_one] with
    n hn_beta hn_le hn_gap
  have h_tN_nonneg : 0 ≤ tN n := by
    -- Both the minimizing family and the benchmark stay in the admissible half-line.
    dsimp [tN]
    exact div_nonneg (h_alphaE_admissible n) hn_beta.le
  have h_alphaE_eq : alphaE n = tN n * β n := by
    -- Rewrite the minimizing parameter on the benchmark scale.
    dsimp [tN]
    field_simp [ne_of_gt hn_beta]
  have h_not_far : ¬ δ ≤ dist (tN n) 1 := by
    intro h_far
    have h_gap' :
        objective n (β n) <
          objective n (tN n * β n) :=
      hn_gap (tN n) h_tN_nonneg h_far
    have h_le' :
        objective n (tN n * β n) ≤
          objective n (β n) := by
      simpa [h_alphaE_eq] using hn_le
    linarith
  have h_dist_lt_δ : dist (tN n) 1 < δ :=
    lt_of_not_ge h_not_far
  have h_δ_le_ε : δ ≤ ε := by
    dsimp [δ]
    exact min_le_left _ _
  exact lt_of_lt_of_le h_dist_lt_δ h_δ_le_ε

/-- A positive benchmark with an eventual strict objective gap away from unit
scale is asymptotically equivalent to the minimizing family on the nonnegative half-line. -/
lemma isEquivalent_of_optimality_gap
    (objective : ℕ → ℝ → ℝ) {alphaE β : ℕ → ℝ}
    (h_alphaE :
      ParameterChoice.IsOptimalParameterFamily
        (objective)
        (fun _ ↦ Set.Ici (0 : ℝ))
        alphaE)
    (h_alphaE_admissible : ∀ n, 0 ≤ alphaE n)
    (h_beta_pos : ∀ᶠ n : ℕ in Filter.atTop, 0 < β n)
    (h_gap :
      ∀ ε : ℝ, 0 < ε → ε < 1 →
        ∀ᶠ n : ℕ in Filter.atTop,
          ∀ t : ℝ, 0 ≤ t → ε ≤ dist t 1 →
            objective n (β n) <
              objective n (t * β n)) :
    Asymptotics.IsEquivalent Filter.atTop alphaE β := by
  have h_beta_ne : ∀ᶠ n : ℕ in Filter.atTop, β n ≠ 0 :=
    h_beta_pos.mono fun _ hn ↦ ne_of_gt hn
  -- Reuse the benchmark-gap criterion to control the normalized ratio directly.
  exact
    (Asymptotics.isEquivalent_iff_tendsto_one h_beta_ne).2
      (tendsto_div_of_optimality_gap objective
        (alphaE := alphaE)
        (h_alphaE := h_alphaE)
        (h_alphaE_admissible := h_alphaE_admissible)
        (h_beta_pos := h_beta_pos)
        (h_gap := h_gap))

end ParameterChoice
