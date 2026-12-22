/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.BoundedBelowReplacement.Predicate
public import ReasLib.Algebra.Homology.CochainComplex.BoundedBelowReplacement.Resolution.Map
public import ReasLib.CategoryTheory.Localization.LocalizerMorphism.Resolution.Right.Map.Preadditive
public import
  ReasLib.Algebra.Homology.CochainComplex.BoundedBelowReplacement.Resolution.Variable.Map.Preadditive
public import
  ReasLib.Algebra.Homology.CochainComplex.BoundedBelowReplacement.Resolution.Variable.Horseshoe
public import ReasLib.Algebra.Homology.CochainComplex.BoundedBelowReplacement.Resolution.ForgetBound
public import ReasLib.Algebra.Homology.CochainComplex.BoundedBelowReplacement.Resolution.Comparison
public import ReasLib.CategoryTheory.ObjectProperty.Cover
public import Mathlib.Algebra.Homology.FullSubcategory
import Mathlib.Tactic.CrossRefAttribute

/-!
# Termwise Properties as Complexes in Full Subcategories

A bounded-below complex whose terms satisfy an object property can equivalently be viewed as a
bounded-below complex in the corresponding full subcategory.  This file exposes the canonical
forward functor and its computation API.  It is property-neutral, so injective, projective, and
other termwise conditions can share the same construction.
-/

@[expose] public section

open CategoryTheory CategoryTheory.ObjectProperty

noncomputable section

universe v u

namespace CochainComplex.Plus.TermsIn

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- Lift a bounded-below termwise-`P` complex degreewise to the full subcategory determined by
`P`, before retaining its bounded-below support. -/
@[stacks 05TW "termwise-property full-subcategory complex"]
noncomputable abbrev liftedFunctor (P : ObjectProperty C) :
    TermsIn P ⥤ CochainComplex P.FullSubcategory ℤ :=
  HomologicalComplex.liftFunctorObjectProperty P (ι P) (fun K n ↦ K.property n)

namespace toFullSubcategory

end toFullSubcategory

end CochainComplex.Plus.TermsIn
