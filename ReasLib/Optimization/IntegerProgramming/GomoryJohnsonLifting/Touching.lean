/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.IntegerProgramming.GomoryJohnsonLifting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A touching criterion for minimal Gomory–Johnson liftings

Suppose a column has an integer translate whose continuous coefficient and whose
complementary column coefficient sum to one. A feasible assignment using one
integer and one continuous column then gives a lower bound on every valid lifting
at the original column. If such a touching translate exists for every column, the
infimum over integer translates defines a minimal lifting of the continuously
valid function.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Chapter 6.
-/

public section

variable {q : ℕ}

/-- A unit integer assignment at `r` and a unit continuous assignment at the complement
of `r + w` relative to `z - f` are feasible at shift `f`, with integer balance `z - w`. -/
lemma singleton_pair_translate_mem_mixed_integer_relaxation_set
    (f r : Fin q → ℝ) (w z : Fin q → ℤ) :
    (Finsupp.single r 1,
        Finsupp.single
          ((fun i ↦ (z i : ℝ)) - f - (fun i ↦ r i + (w i : ℝ))) (1 : NNReal)) ∈
      mixed_integer_relaxation_set f := by
  have hcolumn :
      (fun i ↦ ((z - w) i : ℝ)) - f - r =
        (fun i ↦ (z i : ℝ)) - f - (fun i ↦ r i + (w i : ℝ)) := by
    funext i
    simp only [Pi.sub_apply, Int.cast_sub]
    ring
  rw [← hcolumn]
  exact singleton_pair_mem_mixed_integer_relaxation_set (f := f) r (z - w)

/-- If the coefficients of an integer translate of `r` and its complementary column sum
to one, the coefficient of that translate bounds any valid lifting at `r` from below. -/
lemma IsValidGomoryJohnsonPair.le_of_integerTranslate_touching
    {f : Fin q → ℝ} {ρ ψ : (Fin q → ℝ) → ℝ}
    (hρ : IsValidGomoryJohnsonPair f ρ ψ)
    (r : Fin q → ℝ) (w z : Fin q → ℤ)
    (htouch :
      ψ (fun i ↦ r i + (w i : ℝ)) +
          ψ ((fun i ↦ (z i : ℝ)) - f - (fun i ↦ r i + (w i : ℝ))) = 1) :
    ψ (fun i ↦ r i + (w i : ℝ)) ≤ ρ r := by
  have hone :
      1 ≤ ρ r +
        ψ ((fun i ↦ (z i : ℝ)) - f - (fun i ↦ r i + (w i : ℝ))) := by
    simpa using hρ.one_le
      (singleton_pair_translate_mem_mixed_integer_relaxation_set f r w z)
  -- Validity and the touching equality squeeze the translated coefficient below `ρ r`.
  linarith

/-- For a nonnegative coefficient function, its trivial lifting at `r` is at most its
value at any integer translate of `r`. -/
theorem trivial_lifting_le_translate
    {ψ : (Fin q → ℝ) → ℝ} (hψ : ∀ r, 0 ≤ ψ r)
    (r : Fin q → ℝ) (w : Fin q → ℤ) :
    trivial_lifting ψ r ≤ ψ (fun i ↦ r i + (w i : ℝ)) := by
  rw [trivial_lifting_apply]
  refine csInf_le ?_ ⟨w, rfl⟩
  use 0
  rintro _ ⟨v, rfl⟩
  exact hψ _

/-- The trivial lifting of a continuously valid coefficient function is minimal if every
column has an integer translate whose coefficient and complementary lattice column
coefficient sum to one. -/
theorem trivial_lifting_isMinimal_of_covering_touch
    (f : Fin q → ℝ) (ψ : (Fin q → ℝ) → ℝ)
    (hψ : IsValidFunctionForContinuousInfiniteRelaxation f ψ)
    (hcover : ∀ r : Fin q → ℝ, ∃ w z : Fin q → ℤ,
      ψ (fun i ↦ r i + (w i : ℝ)) +
        ψ ((fun i ↦ (z i : ℝ)) - f - (fun i ↦ r i + (w i : ℝ))) = 1) :
    IsMinimalLiftingOf f (trivial_lifting ψ) ψ := by
  refine { toIsValidGomoryJohnsonPair := trivial_lifting_is_lifting f ψ hψ, eq_of_le := ?_ }
  intro ρ hρ hρUpper
  funext r
  obtain ⟨w, z, htouch⟩ := hcover r
  exact le_antisymm (hρUpper r)
    ((trivial_lifting_le_translate (continuousValidFunctionNonnegative hψ) r w).trans
      (hρ.le_of_integerTranslate_touching r w z htouch))
