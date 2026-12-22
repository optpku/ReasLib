/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Limits.Shapes.ZeroMorphisms
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Perfect.StrictlyPerfect
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite
public import ReasLib.CategoryTheory.Sites.Ringed.Map
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Basic
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Basic
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.OpenSubspace.Restriction
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Open-cover homotopy and lifting for strictly perfect complexes

This is the ringed-space view of the cover-wise predicates owned by
`RingedSite.CochainComplex`.  The restriction functor is written explicitly on every public
surface, so downstream statements can use the API without local complex notation.
-/

open AlgebraicGeometry
open CategoryTheory
open CategoryTheory.Limits
open ComplexShape
open TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.CochainComplex

variable {X : RingedSpace.{u}}

/-- A morphism of `𝒪_X`-complexes is null-homotopic on an open `U` after restriction to `U`. -/
@[stacks 08C7 "restriction-level null homotopy"]
def IsNullHomotopicOn
    {E F : _root_.CochainComplex (Modules X) ℤ}
    (α : E ⟶ F) (U : Opens X.carrier) : Prop :=
  Nonempty (Homotopy ((moduleRestrictionComplexToOpen X U).map α) 0)

/-- A morphism is locally null-homotopic at a point when it is null-homotopic on some
neighborhood of that point. -/
@[stacks 08C7 "point-neighborhood null homotopy"]
def IsLocallyNullHomotopicAt
    {E F : _root_.CochainComplex (Modules X) ℤ}
    (α : E ⟶ F) (x : X) : Prop :=
  ∃ U : Opens X.carrier, x ∈ U ∧ IsNullHomotopicOn α U

/-- A morphism `α : E ⟶ F` lifts through `f : G ⟶ F` on an open `U` up to homotopy. -/
@[stacks 08C8 "restriction-level lifting"]
def IsLiftableOn
    {E F G : _root_.CochainComplex (Modules X) ℤ}
    (α : E ⟶ F) (f : G ⟶ F) (U : Opens X.carrier) : Prop :=
  ∃ β : (moduleRestrictionComplexToOpen X U).obj E ⟶
      (moduleRestrictionComplexToOpen X U).obj G,
    Nonempty (Homotopy ((moduleRestrictionComplexToOpen X U).map α)
      (β ≫ (moduleRestrictionComplexToOpen X U).map f))

/-- A morphism lifts locally at a point when the restricted lift exists on a neighborhood. -/
@[stacks 08C8 "point-neighborhood lifting"]
def IsLocallyLiftableAt
    {E F G : _root_.CochainComplex (Modules X) ℤ}
    (α : E ⟶ F) (f : G ⟶ F) (x : X) : Prop :=
  ∃ U : Opens X.carrier, x ∈ U ∧ IsLiftableOn α f U

namespace IsStrictlyPerfect

namespace NullHomotopy

end NullHomotopy

namespace Lift

end Lift

end IsStrictlyPerfect

end AlgebraicGeometry.RingedSpace.CochainComplex
