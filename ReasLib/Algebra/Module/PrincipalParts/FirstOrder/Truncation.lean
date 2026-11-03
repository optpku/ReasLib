/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Module.PrincipalParts.FirstOrder
public import ReasLib.Algebra.Module.PrincipalParts.Truncation
public import ReasLib.Algebra.Module.PrincipalParts.ZerothOrder

/-!
# First-order projection as truncation

The usual projection from first principal parts is the transition to zeroth principal parts,
followed by the canonical zeroth-order identification.

@stack 09CL
-/

@[expose] public section

universe u

noncomputable section

namespace PrincipalParts.FirstOrder

variable {R S M : Type u}
variable [CommRing R] [CommRing S] [Algebra R S]
variable [AddCommGroup M] [Module S M] [Module R M] [IsScalarTower R S M]

end PrincipalParts.FirstOrder
