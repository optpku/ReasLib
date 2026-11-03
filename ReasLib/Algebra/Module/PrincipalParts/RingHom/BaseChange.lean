/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Module.PrincipalParts.BaseChange
public import ReasLib.Algebra.Module.PrincipalParts.RingHom

/-!
# Base change for principal parts along an explicit square of ring homomorphisms

This is the categorical, choice-explicit interface to principal-parts base change.  A commuting
square is supplied as four ring homomorphisms and an equality, while the module map lands in an
explicit restriction of scalars.  The typeclass-heavy presentation API remains an implementation
detail of this adapter.

@stack 09CP
-/

@[expose] public section

open CategoryTheory

universe u

noncomputable section

namespace PrincipalParts.RingHom.BaseChange

variable {A B A' B' : Type u}
variable [CommRing A] [CommRing B] [CommRing A'] [CommRing B']

section Identity

end Identity

section Composition

variable {A'' B'' : Type u} [CommRing A''] [CommRing B'']

end Composition

end PrincipalParts.RingHom.BaseChange

end
