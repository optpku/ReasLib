/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.CategoryTheory.Abelian.RightDerived
public import ReasLib.Algebra.Category.ModuleCat.ChangeOfRings.Exact
public import ReasLib.Algebra.Homology.DerivedCategory.AddCommGrpCat
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Basic
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Grothendieck
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Sections.Basic
public import ReasLib.CategoryTheory.DerivedCategory.Functor.TotalRightDerived

/-!
# Derived sections on open subsets

This leaf owns the unbounded derived section functor `RΓ(U, -)` for an open subset of a ringed
space, its abelian-valued counterpart, open hypercohomology, and the derived restriction of
scalars induced by a morphism of ringed spaces.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open Opposite
open TopologicalSpace
open AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace

variable {X Y : RingedSpace.{u}}

/-- The exact derived restriction-of-scalars functor induced by a morphism of ringed spaces over
an open subset. -/
abbrev moduleSectionsRestrictionDerived (f : X ⟶ Y) (V : Opens Y.carrier) :
    DerivedCategory (ModuleCat (sectionsRingOnOpen X (preimageOpen f V))) ⥤
      DerivedCategory (ModuleCat (sectionsRingOnOpen Y V)) :=
  (moduleSectionsRestrictionFunctor f V).mapDerivedCategory

end AlgebraicGeometry.RingedSpace

namespace RingedSpaceDerivedSectionsAtOpenToAb

end RingedSpaceDerivedSectionsAtOpenToAb

namespace RingedSpaceOpenHypercohomology

/-- Notation for open hypercohomology. -/
scoped notation:max "H^" p:max "(" U ", " K ")" =>
  AlgebraicGeometry.RingedSpace.moduleOpenHypercohomology _ U K p

end RingedSpaceOpenHypercohomology
