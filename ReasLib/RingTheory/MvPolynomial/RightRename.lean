/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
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
