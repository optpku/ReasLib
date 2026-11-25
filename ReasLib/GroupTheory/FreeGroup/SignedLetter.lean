module

public import Mathlib.Algebra.Notation.Defs

@[expose] public section

universe u

/-- A signed letter consists of a basis letter together with its Boolean exponent sign. -/
abbrev SignedLetter (X : Type u) := X × Bool

namespace SignedLetter

variable {X : Type u}

/-- Inverting a signed letter toggles its sign and leaves the basis letter fixed. -/
def inv (x : SignedLetter X) : SignedLetter X :=
  (x.1, !x.2)

/-- The inverse of a signed letter is obtained by toggling its exponent sign. -/
instance instInv : Inv (SignedLetter X) :=
  ⟨inv⟩

/-- The inverse preserves the basis letter and negates the Boolean sign. -/
@[simp] theorem inv_def (x : SignedLetter X) : x⁻¹ = (x.1, !x.2) :=
  rfl

/-- Inverting a signed letter twice returns the original signed letter. -/
@[simp] theorem inv_inv (x : SignedLetter X) : x⁻¹⁻¹ = x := by
  cases x
  simp

end SignedLetter
