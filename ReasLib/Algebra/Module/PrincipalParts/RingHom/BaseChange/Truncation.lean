/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Module.PrincipalParts.RingHom.BaseChange
public import ReasLib.Algebra.Module.PrincipalParts.RingHom.Truncation

/-!
# Base change and order truncation for explicit ring homomorphisms

This file records the compatibility between the two structural maps of principal parts: change
of a commuting ring square and truncation of the order bound.  Presheaf and sheaf constructions
can reuse this law objectwise without rebuilding scalar actions.

@stack 09CP
-/

@[expose] public section

open CategoryTheory

universe u

noncomputable section

namespace PrincipalParts.RingHom.BaseChange

variable {A B A' B' : Type u}
variable [CommRing A] [CommRing B] [CommRing A'] [CommRing B']

end PrincipalParts.RingHom.BaseChange

end
