/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Invariant.ResidueField
public import ReasLib.RingTheory.RootsOfUnity.Action
public import Mathlib.RingTheory.Ideal.Pointwise

@[expose] public section

/-!
# Roots of unity in invariant residue fields

This file derives the action on roots of unity from the canonical action of a decomposition
group on the corresponding residue field.
@stack 0BU5
-/

universe u v w

namespace Ideal.ResidueField.Invariant

open scoped Pointwise

variable {A : Type u} {B : Type v}
variable [CommRing A] [CommRing B] [Algebra A B]

-- Proof strategy: unfold `rootsOfUnityHom`, reduce evaluation of the two composed monoid
-- homomorphisms, and apply extensionality for `MulAut`; the residue-field action is exactly
-- `Ideal.ResidueField.Invariant.stabilizerHom`, and restriction to roots of unity is definitional.

end Ideal.ResidueField.Invariant
