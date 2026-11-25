module

public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.Algebra.Group.Pi.Basic
public import Mathlib.Data.Fintype.Fin

@[expose] public section

variable {n : ℕ}

/-- An integral vector is primitive if it is nonzero and the gcd of the absolute values of its
coordinates is `1`. -/
def is_primitive_integer_vector (v : Fin n → ℤ) : Prop :=
  v ≠ 0 ∧ Finset.univ.gcd (fun i : Fin n ↦ Int.natAbs (v i)) = 1

/-- `is_primitive_integer_vector v` holds exactly when `v ≠ 0` and the gcd of the absolute
values of its coordinates is `1`. -/
theorem is_primitive_integer_vector_iff
    (v : Fin n → ℤ) :
    is_primitive_integer_vector v ↔
      v ≠ 0 ∧ Finset.univ.gcd (fun i : Fin n ↦ Int.natAbs (v i)) = 1 :=
  Iff.rfl
