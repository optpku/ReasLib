/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.EssentialFiniteness.RingHom
public import ReasLib.RingTheory.Ideal.Quotient.List
public import ReasLib.RingTheory.RingHom.Fiber.Quotient
public import ReasLib.RingTheory.Sequence.Regularity

/-!
# Regular sequences on closed fibers

This leaf owns the reusable list-level conclusions that lift regular sequences from a closed
fiber to a flat local ring.  The Noetherian and essentially-finitely-presented hypotheses are kept
as separate entry points; their one-element input theorems have different mathematical owners.

@stack 00MG
@stack 0470
-/

@[expose] public section

universe u v

namespace RingTheory.Sequence.ClosedFiber

open IsLocalRing RingTheory

section CanonicalFiber

-- Local instance justification (instance diamond): `Ideal.Fiber` has both tensor actions in scope;
-- the closed-fiber source statement uses Mathlib's canonical right target action.
attribute [local instance] Algebra.TensorProduct.rightAlgebra

end CanonicalFiber

end RingTheory.Sequence.ClosedFiber
