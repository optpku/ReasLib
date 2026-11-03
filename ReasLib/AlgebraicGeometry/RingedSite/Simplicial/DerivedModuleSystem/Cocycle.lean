/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Topos.Module.Derived.CompositionIso
public import ReasLib.AlgebraicGeometry.RingedSite.Simplicial.DerivedModuleSystem
public import ReasLib.CategoryTheory.Sites.Simplicial.FaceDescent

/-! # Derived-module systems from a coface cocycle -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite Functor
open RingedSite
open scoped Simplicial

noncomputable section

universe u v w

namespace RingedSite.Simplicial.DerivedModuleSystem

variable [UnivLE.{max u v, w}]

end RingedSite.Simplicial.DerivedModuleSystem

namespace CategoryTheory.SimplicialSites.DerivedModuleSystem

open RingedSite.Simplicial.DerivedModuleSystem

variable (C : SimplexCategory ⥤ Cat.{v, u}) (J : ∀ n, Precoverage (C.obj n))
variable [∀ n, HasWeakSheafify (J n).toGrothendieck (Type w)]
variable [∀ (m n : SimplexCategory) (φ : m ⟶ n) (P : (C.obj m)ᵒᵖ ⥤ Type w),
    ((C.map φ).toFunctor).op.HasLeftKanExtension P]
variable [IsMorphismDiagram.{u, v, w} C J]

variable [∀ n, ((J n).toGrothendieck).HasSheafCompose (forget RingCat.{w})]
variable [UnivLE.{max u v, w}]

end CategoryTheory.SimplicialSites.DerivedModuleSystem
