/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.Completeness
public import ReasLib.RingTheory.AdicCompletion.CompleteModule
import Mathlib.Tactic.CrossRefAttribute

/-!
# Finite derived-complete modules over Noetherian rings

For a derived-complete module with finite reduction modulo `I`, ordinary adic
completeness supplies the canonical action of `AdicCompletion I A`, and that
action makes the module finite over the completed ring.

@stack 09BA
-/

@[expose] public section

noncomputable section

universe u

namespace ModuleCat

variable {A : Type u} [CommRing A] [IsNoetherianRing A]
variable {I : Ideal A} {M : ModuleCat A}

-- Local instance justification (instance diamond): the source conclusion uses
-- the named transported action, without exporting a competing module instance.
attribute [local instance] IsAdicComplete.completedModule

namespace IsDerivedCompleteWithRespectTo

-- Proof strategy: use derived completeness for surjectivity of the completion map, then apply
-- the Noetherian finite-reduction criterion to obtain injectivity and hence ordinary completeness.

-- Proof strategy: install `isAdicComplete_of_finite_quotient hM` and apply
-- `IsAdicComplete.moduleFinite_of_finite_quotient` to the named completed-ring action.

-- Proof strategy: first obtain ordinary completeness and finiteness of `M` over the completed
-- ring, then transport that finite generating family across the canonical completion equivalence.

end IsDerivedCompleteWithRespectTo

end ModuleCat
