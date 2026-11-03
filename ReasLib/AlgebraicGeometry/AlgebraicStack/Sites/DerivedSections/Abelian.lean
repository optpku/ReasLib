/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Sites.AbelianSheaf.Universe
public import ReasLib.CategoryTheory.Sites.GlobalSections.Universe
public import ReasLib.CategoryTheory.Sites.GlobalSections.Naturality
public import ReasLib.CategoryTheory.DerivedCategory.Functor.TotalRightDerived.Cochain.ExactFirst
public import ReasLib.CategoryTheory.Sites.Derived.Sections
public import ReasLib.CategoryTheory.Sites.Derived.SectionsComparison
public import ReasLib.CategoryTheory.Sites.GlobalSections.Additive
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Sites.DerivedConstantInteger
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Sites.DerivedLowerShriek
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.GroupoidsOver CategoryTheory
open CategoryTheory.Functor CategoryTheory.Limits ComplexShape
open RingedSite.Hom
open RingedSite.Cocontinuous
open Functor.RightDerived

noncomputable section

universe u z

namespace AlgebraicGeometry.AlgebraicStack

variable {S : Scheme.{u}} (X : GroupoidsOver S) 
variable [UnivLE.{u + 1, z}]

end AlgebraicGeometry.AlgebraicStack
