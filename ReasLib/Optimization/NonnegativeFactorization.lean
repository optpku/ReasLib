/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Basic.NNReal.Defs
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Order.Filter.Extr
public import Mathlib.Order.WithBot
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.Semicontinuity.Defs

/-!
# Constrained nonnegative matrix factorization

A feasible factor pair has nonnegative entries and satisfies a separate sublevel
constraint on each factor. The factor width is fixed, and the objective measures
the loss between the target matrix and the product of the two factors.

A pair belongs to the minimizer set exactly when it is feasible and its loss is
at most that of every other feasible pair.
-/

@[expose] public section

namespace Matrix

/-- A feasible pair consists of two entrywise nonnegative real matrices whose feature
values under `R₁` and `R₂` are at most `α` and `β`, respectively. -/
def nonnegativeFactorizationFeasibleSet {row inner col : Type*}
    (R₁ : Matrix row inner ℝ → WithTop ℝ) (R₂ : Matrix inner col ℝ → WithTop ℝ)
    (α β : ℝ) : Set (Matrix row inner ℝ × Matrix inner col ℝ) :=
  let left := (Set.Ici (0 : ℝ)).matrix ∩ (R₁ ⁻¹' Set.Iic (WithTop.some α))
  let right := (Set.Ici (0 : ℝ)).matrix ∩ (R₂ ⁻¹' Set.Iic (WithTop.some β))
  left ×ˢ right

/-- For `r < min m n`, the constrained nonnegative factorization problem collects the
feasible factor pairs `(X, Y)` that minimize `d A (X * Y)`. Both factors are entrywise
nonnegative and satisfy the respective nonnegative bounds `α` and `β` on the lower
semicontinuous features `R₁` and `R₂`. The loss `d` vanishes exactly on equal matrices.
The set of minimizers may be empty. -/
def nonnegativeFactorizationMinimizers
    (m n r : ℕ) (A : Matrix (Fin m) (Fin n) ℝ)
    (R₁ : Matrix (Fin m) (Fin r) ℝ → WithTop ℝ)
    (R₂ : Matrix (Fin r) (Fin n) ℝ → WithTop ℝ) (α β : ℝ)
    (d : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ → NNReal)
    (_hr : r < min m n) (_hR₁ : LowerSemicontinuous R₁) (_hR₂ : LowerSemicontinuous R₂)
    (_hα : 0 ≤ α) (_hβ : 0 ≤ β) (_hd : ∀ U V, d U V = 0 ↔ U = V) :
    Set (Matrix (Fin m) (Fin r) ℝ × Matrix (Fin r) (Fin n) ℝ) :=
  let feasible := nonnegativeFactorizationFeasibleSet R₁ R₂ α β
  {p ∈ feasible | IsMinOn (fun q ↦ d A (q.1 * q.2)) feasible p}

/-- A pair minimizes the constrained factorization loss if and only if it is feasible
and its loss is at most that of every feasible pair. -/
theorem mem_nonnegativeFactorizationMinimizers_iff
    {m n r : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {R₁ : Matrix (Fin m) (Fin r) ℝ → WithTop ℝ}
    {R₂ : Matrix (Fin r) (Fin n) ℝ → WithTop ℝ} {α β : ℝ}
    {d : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ → NNReal}
    (hr : r < min m n) (hR₁ : LowerSemicontinuous R₁) (hR₂ : LowerSemicontinuous R₂)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hd : ∀ U V, d U V = 0 ↔ U = V)
    {p : Matrix (Fin m) (Fin r) ℝ × Matrix (Fin r) (Fin n) ℝ} :
    p ∈ nonnegativeFactorizationMinimizers m n r A R₁ R₂ α β d hr hR₁ hR₂ hα hβ hd ↔
      p ∈ nonnegativeFactorizationFeasibleSet R₁ R₂ α β ∧
        ∀ q ∈ nonnegativeFactorizationFeasibleSet R₁ R₂ α β,
          d A (p.1 * p.2) ≤ d A (q.1 * q.2) := by
  unfold nonnegativeFactorizationMinimizers
  simp only [Set.mem_ofPred_eq, isMinOn_iff]

end Matrix
