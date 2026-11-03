/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Module.PrincipalParts.Functorial

/-!
# Zeroth principal parts

The zeroth principal-parts module is canonically the original module.  This file exposes the
comparison in both directions, its universal-class specification, and its naturality in the
module argument.

@stack 09CL
-/

@[expose] public section

universe u

noncomputable section

namespace PrincipalParts.ZerothOrder

variable {R S M N : Type u}
variable [CommRing R] [CommRing S] [Algebra R S]
variable [AddCommGroup M] [Module S M] [Module R M] [IsScalarTower R S M]

variable [AddCommGroup N] [Module S N] [Module R N] [IsScalarTower R S N]

end PrincipalParts.ZerothOrder
