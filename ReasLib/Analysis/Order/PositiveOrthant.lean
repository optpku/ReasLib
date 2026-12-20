/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Xuran Sun, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Operations
public import Mathlib.Order.Interval.Set.Defs
public import ReasLib.Analysis.Order.PositiveOrthant.Pi

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Topology.Algebra.Order.Archimedean
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.Order.DenselyOrdered
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! The positive orthant in finite-dimensional real coordinate space. -/

/-- The positive orthant `ℝ^n_{++}` in `Fin n → ℝ`: the set of vectors whose coordinates are all strictly positive. -/
@[expose] public def positiveOrthant (n : ℕ) : Set (Fin n → ℝ) :=
  PoissonLikelihood.positiveOrthant (Fin n)

/-- A vector belongs to the positive orthant exactly when each of its coordinates is positive. -/
public theorem mem_positiveOrthant_iff (n : ℕ) {x : Fin n → ℝ} :
    x ∈ positiveOrthant n ↔ ∀ i, 0 < x i :=
  PoissonLikelihood.mem_positiveOrthant_iff x

/-- The closure of the positive orthant is the nonnegative orthant. -/
public lemma closure_posOrthant_eq_nonneg {n : Nat} :
    closure {x : Fin n → Real | ∀ i, 0 < x i} = {x | ∀ i, 0 ≤ x i} := by
  have hpos : ({x : Fin n → ℝ | ∀ i, 0 < x i} : Set (Fin n → ℝ)) = positiveOrthant n :=
    Set.ext fun _ => (mem_positiveOrthant_iff n).symm
  rw [hpos, positiveOrthant, PoissonLikelihood.positiveOrthant, closure_pi_set]
  ext x
  simp only [closure_Ioi, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Ici, Set.mem_ofPred_eq]

/-- The positive orthant is open. -/
public lemma isOpen_posOrthant {n : Nat} : IsOpen {x : Fin n → Real | ∀ i, 0 < x i} := by
  have hpos : ({x : Fin n → ℝ | ∀ i, 0 < x i} : Set (Fin n → ℝ)) = positiveOrthant n :=
    Set.ext fun _ => (mem_positiveOrthant_iff n).symm
  rw [hpos, positiveOrthant, PoissonLikelihood.positiveOrthant]
  exact isOpen_set_pi Set.finite_univ (fun _ _ => isOpen_Ioi)

/-- The positive orthant is convex. -/
public lemma convex_posOrthant {n : Nat} : Convex ℝ {x : Fin n → Real | ∀ i, 0 < x i} := by
  have hpos : ({x : Fin n → ℝ | ∀ i, 0 < x i} : Set (Fin n → ℝ)) = positiveOrthant n :=
    Set.ext fun _ => (mem_positiveOrthant_iff n).symm
  rw [hpos, positiveOrthant, PoissonLikelihood.positiveOrthant]
  exact convex_pi (fun _ _ => convex_Ioi (𝕜 := ℝ) (0 : ℝ))

/-- The coordinate product is nonzero on the positive orthant. -/
public lemma prod_ne_zero_of_pos {n : Nat} {x : Fin n → Real} (hx : ∀ i, 0 < x i) :
    (Finset.univ.prod (fun i => x i)) ≠ 0 := by
  exact ne_of_gt (Finset.prod_pos (fun i _ => hx i))
