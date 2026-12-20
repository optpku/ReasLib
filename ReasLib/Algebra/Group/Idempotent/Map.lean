/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Group.Idempotent
public import Mathlib.Algebra.Ring.Equiv

/-!
# Maps of Idempotent Elements

This file provides the functorial action of multiplicative and ring homomorphisms on
the subtype of idempotent elements. The multiplicative API is the primary owner;
the `RingHom` API is its standard specialization.
-/

@[expose] public section

universe u v w

namespace MulHom

variable {M : Type u} {N : Type v} {P : Type w}
variable [Mul M] [Mul N] [Mul P]

/-- A multiplicative homomorphism maps idempotent elements to idempotent elements. -/
def idempotentMap (f : M →ₙ* N) :
    {e : M // IsIdempotentElem e} → {e : N // IsIdempotentElem e} :=
  fun e ↦ ⟨f e, e.2.map f⟩

end MulHom

namespace MulEquiv

variable {M : Type u} {N : Type v}
variable [Mul M] [Mul N]

end MulEquiv

namespace RingHom

variable {R : Type u} {S : Type v} {T : Type w}
variable [NonAssocSemiring R] [NonAssocSemiring S] [NonAssocSemiring T]

/-- The canonical map on idempotents induced by a ring homomorphism. -/
def idempotentMap (f : R →+* S) :
    {e : R // IsIdempotentElem e} → {e : S // IsIdempotentElem e} :=
  f.toMonoidHom.toMulHom.idempotentMap

end RingHom

namespace RingEquiv

variable {R : Type u} {S : Type v}
variable [NonAssocSemiring R] [NonAssocSemiring S]

end RingEquiv
