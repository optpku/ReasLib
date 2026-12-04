/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
-/

module

public import Mathlib.Data.PNat.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Filter.Extr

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

end ParameterChoice
