/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLTGE
public import Mathlib.Data.Nat.Find
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Derived.Adjunction
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Derived.QuasiCoherent.Pullback
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Derived.QuasiCoherent.Pushforward
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Derived.Colocalization
public import ReasLib.CategoryTheory.Functor.Derived.ComputesAt.Total
public import ReasLib.CategoryTheory.MorphismProperty.Localization.LeftFractionColimit.Comparison
public import ReasLib.CategoryTheory.ObjectProperty.FullSubcategory.Restriction.Adjunction
public import ReasLib.CategoryTheory.ObjectProperty.Orthogonal.Localization

/-!
# Derived adjunctions for quasi-coherent cohomology

This module gathers the imports for relating derived pullback and pushforward
on algebraic stacks to the full subcategories of complexes with quasi-coherent
cohomology. It re-exports the restriction of adjunctions to full subcategories
preserved by both adjoints, as well as the flat–fppf colocalization comparison
and the Hom equivalences associated to orthogonal objects in a triangulated
localization.
-/

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.AlgebraicStack CategoryTheory
open CategoryTheory.Functor CategoryTheory.ObjectProperty AlgebraicGeometry.GroupoidsOver
open DerivedCategory DerivedCategory.TStructure
open CategoryTheory.Limits CategoryTheory.Localization CategoryTheory.MorphismProperty
open MorphismProperty.LeftFraction.Localization ObjectProperty.FullSubcategory
open scoped Bicategory

-- Local declaration justification (metaprogramming implementation): private representative and fraction implementations must be exported for the exposed public Hom equivalence.
set_option backward.privateInPublic true

noncomputable section

universe u

-- Local instance justification (defeq pin): the homotopy localization must use the Abelian and induced additive structures of the fppf module presentation in ModuleDerived.
attribute [local instance 2000] 
  Abelian.toPreadditive Preadditive.preadditiveHasZeroMorphisms 

-- Local instance justification (defeq pin): ModuleDerived uses this standard localization through fppfModulesHasDerivedCategory, at the same module-category universe.
attribute [local instance 1900] HasDerivedCategory.standard

namespace AlgebraicGeometry.AlgebraicStack

variable {S : Scheme.{u}}
variable {X Y : GroupoidsOver S}  

end AlgebraicGeometry.AlgebraicStack

namespace AlgebraicGeometry.AlgebraicStack.DerivedQCoh

variable {S : Scheme.{u}}
variable {X Y : GroupoidsOver S}  

end AlgebraicGeometry.AlgebraicStack.DerivedQCoh
