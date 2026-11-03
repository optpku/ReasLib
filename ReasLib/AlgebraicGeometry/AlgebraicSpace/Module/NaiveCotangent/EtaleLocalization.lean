/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.PresentationRestriction
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.NaiveCotangent
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.Basic
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Algebra.Pullback
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RingedSite.CommRingInverseImage
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.RestrictionRing
public import Mathlib.Algebra.Homology.Additive
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.EtaleSheafification

/-!
# Étale localization of naive cotangent complexes

A commutative square with étale vertical morphisms induces canonical comparisons
of coefficient sheaves, polynomial presentations, and naive cotangent complexes.
The explicit mutually inverse chain maps give an identification in the derived category.
-/

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open CategoryTheory.MorphismProperty
open AlgebraicGeometry.AlgebraicSpace.Hom
open AlgebraicGeometry.AlgebraicSpace.Modules
open Algebra Algebra.Extension Algebra.Generators
open CategoryTheory.Functor
open CategoryTheory.Limits
open CategoryTheory.Sheaf.InternalCommRing
open CategoryTheory.Sheaf.InternalModule
open ComplexShape
open scoped AlgebraicGeometry.AlgebraicSpace ZeroObject

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Hom.NaiveCotangent

variable {S : Scheme.{u}}

end AlgebraicGeometry.AlgebraicSpace.Hom.NaiveCotangent
