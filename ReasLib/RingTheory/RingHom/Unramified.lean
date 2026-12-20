/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.RingTheory.RingHom.Unramified
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Unramified ring homomorphisms

This leaf gives the intrinsic ring-hom view of the canonical algebra-level
unramified predicate.  It lets consumers state properties of a particular map
without installing its induced algebra structure in the surrounding context.

@stack 00UU
-/

@[expose] public section

universe u v

namespace RingHom

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S]

/-- A commutative ring homomorphism is unramified when the algebra structure
it induces on its codomain is unramified. -/
@[algebraize RingHom.Unramified.toAlgebra,
  stacks 00UU "unramified ring homomorphism"]
def Unramified (f : R →+* S) : Prop :=
  @Algebra.Unramified R _ S _ f.toAlgebra

namespace Unramified

end Unramified

end RingHom
