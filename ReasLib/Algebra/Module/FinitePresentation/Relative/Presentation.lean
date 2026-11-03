/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.FinitePresentation
public import ReasLib.Algebra.Module.FinitePresentation.Relative
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Presentation-independent relative finite presentation

These characterizations let downstream code choose the polynomial or finitely
presented cover best suited to the argument without unpacking the owner.
-/

universe u v w x

namespace Module.FinitePresentationRelativeTo

variable {R : Type u} {A : Type v} {M : Type w}
variable [CommRing R] [CommRing A] [Algebra R A]
variable [AddCommGroup M] [Module A M]

/- Proof strategy: for the forward direction, compare the witness presentation with an arbitrary
surjective finite-variable presentation through a common polynomial refinement and transport
module finite presentation across the two surjections.  Conversely, choose the finite-variable
surjective presentation supplied by `Algebra.FiniteType` and package its specialization in the
definition of `FinitePresentationRelativeTo`. -/

/- Proof strategy: obtain `Algebra.FiniteType R A` from `hM.finiteType`, then apply the forward
direction of `iff_overEveryPolynomialPresentation` to `hM`, `α`, and `hα`. -/

/- Proof strategy: refine a finitely presented cover `A' → A` by a finite-variable polynomial
presentation of `A'`, compose the two algebra maps, and use
`iff_overEveryPolynomialPresentation`; for the reverse implication, specialize to a polynomial
algebra cover of `A`. -/

/- Proof strategy: obtain finite type of `A` from `hM.finiteType` and specialize the forward
direction of `iff_overAnyFinitelyPresentedCover` to the chosen cover `f`. -/

end Module.FinitePresentationRelativeTo
