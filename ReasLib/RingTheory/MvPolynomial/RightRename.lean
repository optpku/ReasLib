/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
-/

module

public import Mathlib.Algebra.MvPolynomial.Rename

/-!
# Finite renaming of the right-hand variables

A polynomial with variables indexed by `σ ⊕ β` uses only finitely many variables
from `β`. The right-hand variables can be indexed by a finite subset of `β` or
by an injection `Fin m → β`, while the left-hand variables keep their indices.
Evaluating the reindexed polynomial restricts the right-hand assignment along
that injection and uses the original left-hand assignment.
-/

@[expose] public section

namespace MvPolynomial

variable {β R : Type*} [CommSemiring R]

/-- Every polynomial in `σ ⊕ β` is a polynomial in all variables from `σ` and finitely
many variables from `β`, while the left summand remains fixed. -/
theorem exists_finset_right_rename {σ : Type*} (p : MvPolynomial (σ ⊕ β) R) :
    ∃ (t : Finset β) (q : MvPolynomial (σ ⊕ { x // x ∈ t }) R),
      p = rename (Sum.map id (↑)) q := by
  classical
  obtain ⟨s, q, rfl⟩ := exists_finset_rename p
  let f : { x // x ∈ s } → σ ⊕ { x // x ∈ s.toRight } := fun x =>
    match h : x.1 with
    | .inl a => .inl a
    | .inr b => .inr ⟨b, Finset.mem_toRight.mpr (h ▸ x.2)⟩
  refine ⟨s.toRight, rename f q, ?_⟩
  rw [rename_rename]
  congr 2
  funext x
  rcases x with ⟨a | b, h⟩
  · rfl
  · simp [f]

/-- Compact only the right summand of the variable type: the variables from `σ` are
preserved pointwise, and the witnesses are reindexed by a finite injection. -/
theorem exists_fin_right_rename {σ : Type*} (p : MvPolynomial (σ ⊕ β) R) :
    ∃ (m : ℕ) (f : Fin m → β) (_ : Function.Injective f) (q : MvPolynomial (σ ⊕ Fin m) R),
      p = rename (Sum.map id f) q := by
  obtain ⟨t, q, rfl⟩ := exists_finset_right_rename p
  let m := Fintype.card { x // x ∈ t }
  let e := Fintype.equivFin { x // x ∈ t }
  refine ⟨m, (↑) ∘ e.symm, Subtype.val_injective.comp e.symm.injective,
    rename (Sum.map id e) q, ?_⟩
  rw [rename_rename]
  congr 1
  ext x
  obtain a | b := x <;> simp

/-- Evaluation transports across right-only renaming for assignments in the coefficient ring. -/
theorem eval_of_exists_fin_right_rename {σ : Type*} (p : MvPolynomial (σ ⊕ β) R)
    {m : ℕ} {f : Fin m → β} {q : MvPolynomial (σ ⊕ Fin m) R}
    (hq : p = rename (Sum.map id f) q) (x : σ → R) (y : β → R) :
    eval (Sum.elim x y) p = eval (Sum.elim x (y ∘ f)) q := by
  subst hq
  have hassign : Sum.elim x y ∘ Sum.map id f = Sum.elim x (y ∘ f) := by
    funext i
    cases i <;> rfl
  rw [eval_rename, hassign]

end MvPolynomial
