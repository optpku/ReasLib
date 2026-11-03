/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.DividedPowers.Polynomial
import StacksCheckRecall

@[expose] public section

/-!
# Indexed divided-power polynomial algebras

The finite-subset transition maps and the indexed divided-power polynomial universal property
are reusable `DPPolynomial` API.  This file is the source-label facade for Remark 23.5.2.
-/

open DividedPowers

noncomputable section

universe uA uW uC

section Source

variable (A : Type uA) [CommRing A] (W : Type uW)
variable (E F : Finset W) (h : E ⊆ F)

/- Remark 23.5.2 (1) (07H6): an inclusion of finite sets of variables induces the uniquely
characterized transition map between the corresponding divided-power polynomial algebras. -/

variable {B : Type uC} [CommRing B] [Algebra A B]
variable (φ : ∀ E : Finset W, DPPolynomial.FiniteSubset.Ring A E →ₐ[A] B)
variable (hφ : DPPolynomial.FiniteSubset.IsCompatible A φ)

/- Remark 23.5.2 (2) (07H6): the indexed divided-power polynomial algebra has the universal
property of the colimit of the algebras on finite subsets of variables. -/

variable (I : Ideal A) (γ : DividedPowers I)

/- Remark 23.5.2 (3) (07H6): the indexed divided-power polynomial ideal has a unique compatible
divided-power structure extending the one on the base ideal. -/

variable {C : Type uC} [CommRing C] (K : Ideal C) (ε : DividedPowers K)
variable (f : DPMorphism γ ε) (x : W → K)

/- Remark 23.5.2 (4) (07H6): maps from an indexed divided-power polynomial algebra are uniquely
determined by a divided-power base map and target-ideal values for the variables. -/

end Source

#check @DPPolynomial.FiniteSubset.inclusion
#check @DPPolynomial.FiniteSubset.linearMap
#check @DPPolynomial.FiniteSubset.map
#check @DPPolynomial.FiniteSubset.toIndexed
#check @DPPolynomial.FiniteSubset.IsCompatible

#check @DPPolynomial.FiniteSubset.descValue

#check @DPPolynomial.FiniteSubset.IsDesc

#check @DPPolynomial.rename

#check @DPPolynomial.lift

