/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Module.PrincipalParts.RingHom
public import ReasLib.Algebra.Module.PrincipalParts.Truncation

/-!
# Truncation for principal parts attached to an explicit ring homomorphism

This file bundles the algebraic order-transition maps in `ModuleCat`.  It completes the explicit
ring-hom interface used by objectwise presheaf and sheaf constructions.

@stack 09CL
-/

@[expose] public section

open CategoryTheory

universe u

noncomputable section

namespace PrincipalParts.RingHom

variable {R S : Type u} [CommRing R] [CommRing S]

end PrincipalParts.RingHom

end
