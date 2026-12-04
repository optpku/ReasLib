/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Perfect.Pullback
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.PseudoCoherent.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.CohomologyBaseChange.Comparison
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.InternalHom.Finiteness
public import ReasLib.CategoryTheory.Monoidal.Closed.PullbackComparison

/-!
# Internal Hom background for cohomology base change

This module re-exports pullback for perfect and pseudocoherent complexes,
finiteness for derived internal Hom, and the pullback comparison for internal
Hom in closed monoidal categories. It also exports the affine chart and
stalkwise constructions used in cohomology base change.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.DerivedCategory CategoryTheory.MonoidalCategory
open DerivedCategory.TStructure
open AlgebraicGeometry
open AlgebraicGeometry.RingedSpace.ModuleDerived
open AlgebraicGeometry.Scheme.ModuleDerived.InternalHom

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.DerivedQCoh

section Construction

variable {X' X : Scheme.{u}}

variable (g' : X' ⟶ X)

end Construction

section Preservation

variable {X' X S' S : Scheme.{u}}

variable (g' : X' ⟶ X) (f' : X' ⟶ S') (f : X ⟶ S) (g : S' ⟶ S)

variable (sq : IsPullback g' f' f g)

end Preservation

end AlgebraicGeometry.Scheme.DerivedQCoh

end
