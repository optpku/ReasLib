/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.FiniteFreeRetract
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Localization.Iterated
public import ReasLib.Algebra.Category.ModuleCat.ShortComplex
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Monoidal.Ringed
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.SheafificationAdjunction
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.TensorUnit
public import ReasLib.CategoryTheory.Monoidal.Flat
public import ReasLib.CategoryTheory.Monoidal.Invertible.Closed
public import Mathlib.Algebra.Module.Projective
public import Mathlib.CategoryTheory.ObjectProperty.EpiMono
public import Mathlib.CategoryTheory.ObjectProperty.Extensions
public import Mathlib.CategoryTheory.Sites.Abelian
public import ReasLib.CategoryTheory.ObjectProperty.Representatives
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Stalk
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.FiniteLocallyFree.Rank
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Definition
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Site
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.InternalHom
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.OpenSubspace.Restriction
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Local lifting from finite-free retract modules

The generic local-splitting owner applies to an epimorphism whose target is locally a finite-free
retract.  The API below packages its pullback-square consequence: a morphism whose source has
that property locally lifts through an arbitrary epimorphism.
-/

open AlgebraicGeometry
open CategoryTheory
open TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.Modules

variable {X : RingedSpace.{u}}

/-- A morphism `f : E ⟶ F` lifts through `p : G ⟶ F` on the open `U` after restriction to
`U`. -/
@[stacks 08C6 "restriction-level module lifting"]
def IsLiftableOn {E F G : X.Modules}
    (f : E ⟶ F) (p : G ⟶ F) (U : Opens X) : Prop :=
  ∃ l : (X.moduleRestrictionToOpen U).obj E ⟶
      (X.moduleRestrictionToOpen U).obj G,
    l ≫ (X.moduleRestrictionToOpen U).map p =
      (X.moduleRestrictionToOpen U).map f

/-- A morphism lifts locally through `p` at `x` when a restricted lift exists on some
neighborhood of `x`. -/
@[stacks 08C6 "point-neighborhood module lifting"]
def IsLocallyLiftableAt {E F G : X.Modules}
    (f : E ⟶ F) (p : G ⟶ F) (x : X) : Prop :=
  ∃ U : Opens X, x ∈ U ∧ IsLiftableOn f p U

namespace FiniteFreeRetract

end FiniteFreeRetract

end AlgebraicGeometry.RingedSpace.Modules
