/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Godement.Step
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Zero
public import ReasLib.AlgebraicTopology.CosimplicialObject.Augmented.AlternatingCoface
public import ReasLib.CategoryTheory.Endofunctor.MonadResolution.Construction
public import ReasLib.AlgebraicTopology.CosimplicialObject.Augmented.Composition.Pointwise
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Underlying
public import Mathlib.Topology.Sheaves.Flasque
public import ReasLib.AlgebraicTopology.CosimplicialObject.Homotopy.AlternatingCoface
public import ReasLib.Algebra.Homology.Homotopy.Whisker
public import ReasLib.AlgebraicTopology.CosimplicialObject.DoldKan.Opposite
public import ReasLib.AlgebraicTopology.DoldKan.DegenerateSubobject
public import ReasLib.AlgebraicTopology.CosimplicialObject.DoldKan.QImage.Degenerate
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import ReasLib.AlgebraicTopology.CosimplicialObject.Augmented.Composition.Whiskering
public import ReasLib.AlgebraicTopology.CosimplicialObject.Augmented.ExtraCodegeneracy
public import ReasLib.AlgebraicTopology.CosimplicialObject.Augmented.LastExtraCodegeneracy
public import ReasLib.CategoryTheory.Endofunctor.MonadResolution.ExtraCodegeneracy
public import ReasLib.CategoryTheory.Homology.DoubleComplex.TotalHomotopy
public import ReasLib.CategoryTheory.Homology.DoubleComplex.Support
public import ReasLib.CategoryTheory.Homology.DoubleComplex.Total.FiniteSupport
public import ReasLib.Algebra.Homology.HomologicalComplex.ObjectProperty
public import ReasLib.CategoryTheory.ObjectProperty.FiniteCoproductClosure
public import Mathlib.Algebra.Homology.CochainComplexPlus
public import Mathlib.Data.Int.Interval
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Flasque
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
public import ReasLib.CategoryTheory.ObjectProperty.FullSubcategory.Naturality
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Bounded-below Godement replacements

The Godement double complex is defined for arbitrary cochain complexes.  This file records the
bounded-below support and flasque-term properties needed to use its total complex as a canonical
replacement.  The concrete total complex and comparison map remain the data owners; the
boundedness, flasqueness, quasi-isomorphism, and stalkwise homotopy statements are separate
property bridges.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.ObjectProperty
open ComplexShape
open HomologicalComplex
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.Godement

/-! ## The flasque term property -/

/-- The Godement namespace view of the canonical flasque module-sheaf property. -/
@[stacks 0FKT "Godement view of flasque module sheaves"]
abbrev flasque (X : RingedSpace.{u}) : ObjectProperty X.Modules :=
  Modules.flasque X

/-- Bounded-below complexes of module sheaves with flasque terms. -/
@[stacks 0FKT "bounded-below complexes with flasque terms"]
abbrev Flasque (X : RingedSpace.{u}) :=
  CochainComplex.Plus.TermsIn (flasque X)

namespace Total

variable (X : RingedSpace.{u})

/-- The underlying unbounded complex represented by a bounded-below input. -/
@[stacks 0FKT "underlying complex of a bounded-below input"]
abbrev input (F : CochainComplex.Plus X.Modules) : CochainComplex X.Modules ℤ :=
  (CochainComplex.Plus.ι X.Modules).obj F

/-! ## Boundedness and termwise flasqueness -/

/-! ## Comparison maps -/

/-! ## Stalkwise homotopy -/

end Total

/-! ## Source-facing existence form -/

end AlgebraicGeometry.RingedSpace.Godement
