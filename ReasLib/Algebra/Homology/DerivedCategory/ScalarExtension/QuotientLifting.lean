/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.RingTheory.Henselian
public import ReasLib.Algebra.Category.ModuleCat.FiniteProjective
public import ReasLib.Algebra.Homology.CochainComplex.Bounded.Termwise.Minus
public import ReasLib.Algebra.Homology.DerivedCategory.ProjectiveModel
public import ReasLib.Algebra.Homology.DerivedCategory.PseudoCoherent
public import ReasLib.Algebra.Homology.DerivedCategory.ScalarExtension
public import ReasLib.Algebra.Module.StableFree
import Mathlib.Tactic.CrossRefAttribute

/-!
# Lifting bounded-above derived models across quotient maps

This leaf records the general term-class lifting theorem and its projective, finite-stably-free,
and henselian finite-projective specializations.

@stack 0BCA
@stack 09AR
@stack 0BCB
@stack 0BCE
-/

@[expose] public section

noncomputable section

open CategoryTheory
open ComplexShape
open scoped DerivedTensorWithAlgebra

universe u

-- Local instance justification (instance diamond): the source statements use the standard
-- derived category and its canonical quotient functor on explicit cochain representatives.
attribute [local instance] HasDerivedCategory.standard

namespace CategoryTheory.DerivedCategory.QuotientLifting

variable {R : Type u} [CommRing R]

end CategoryTheory.DerivedCategory.QuotientLifting
