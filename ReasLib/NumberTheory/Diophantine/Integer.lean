module

public import Mathlib.Algebra.MvPolynomial.Eval

@[expose] public section

set_option autoImplicit false

namespace Set

/-- A subset of an integer lattice is Diophantine if a single integer polynomial presents it:
an input tuple belongs to the subset exactly when some auxiliary integer tuple makes the
polynomial vanish with that input fixed. -/
def IsDiophantine {n : ℕ} (S : Set (Fin n → ℤ)) : Prop :=
  ∃ m : ℕ, ∃ p : MvPolynomial (Fin n ⊕ Fin m) ℤ,
    ∀ s : Fin n → ℤ, s ∈ S ↔ ∃ y : Fin m → ℤ, p.eval (Sum.elim s y) = 0

/-- A subset of an integer lattice is Diophantine exactly when membership of each input tuple
is equivalent to solvability of one fixed integer polynomial equation in the auxiliary integer
variables. -/
theorem isDiophantine_iff {n : ℕ} (S : Set (Fin n → ℤ)) :
    S.IsDiophantine ↔
      ∃ m : ℕ, ∃ p : MvPolynomial (Fin n ⊕ Fin m) ℤ,
        ∀ s : Fin n → ℤ, s ∈ S ↔ ∃ y : Fin m → ℤ, p.eval (Sum.elim s y) = 0 :=
  Iff.rfl

end Set
