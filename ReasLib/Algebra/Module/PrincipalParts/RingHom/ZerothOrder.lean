/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Module.PrincipalParts.RingHom
public import ReasLib.Algebra.Module.PrincipalParts.ZerothOrder

/-!
# Zeroth principal parts attached to an explicit ring homomorphism

This file bundles the canonical zeroth-order comparison in `ModuleCat`, keeping the chosen ring
map explicit and hiding the presentation-level scalar instances.

@stack 09CL
-/

@[expose] public section

open CategoryTheory

universe u

noncomputable section

namespace PrincipalParts.RingHom.ZerothOrder

variable {R S : Type u} [CommRing R] [CommRing S]

end PrincipalParts.RingHom.ZerothOrder

end
