/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidsOver.Modules
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Derived.QuasiCoherent
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.CategoryTheory.Limits.ExactFunctor
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Exact

/-!
# Derived pullback for algebraic stacks

This module sets up the derived-category context for pullback of modules on algebraic
stacks over a base scheme. It fixes the local instances to use the abelian structure
of the fppf module category and the standard localization used by `ModuleDerived`.
-/

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.AlgebraicStack CategoryTheory
open CategoryTheory.Functor CategoryTheory.ObjectProperty AlgebraicGeometry.GroupoidsOver
open CategoryTheory.Limits DerivedCategory DerivedCategory.TStructure
open scoped Bicategory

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
