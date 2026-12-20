/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import ReasLib.AlgebraicGeometry.Scheme.Module.PullbackSections
public import ReasLib.AlgebraicGeometry.Scheme.Sites.StructureSheaf

/-!
# Associated modules on scheme sites

This module constructs the presheaf of global sections of pullbacks of a scheme module
and bundles its standard big, small Zariski, and small étale specializations as sheaves.
-/

@[expose] public section

open CategoryTheory Opposite
open AlgebraicGeometry

noncomputable section

universe u v w

namespace AlgebraicGeometry.Scheme.Over

variable {C : Type w} [Category.{v} C] {B : Scheme.{u}}

/-- The global-functions presheaf induced by a functor to schemes over `B`. -/
abbrev structurePresheaf (p : C ⥤ CategoryTheory.Over B) : Cᵒᵖ ⥤ RingCat.{u} :=
  Scheme.Site.structurePresheaf (p ⋙ CategoryTheory.Over.forget B)

end AlgebraicGeometry.Scheme.Over

namespace AlgebraicGeometry.Scheme.Modules

variable {C : Type w} [Category.{v} C] {B : Scheme.{u}}

/-- Global sections of the pullback of `F` at an object of a category of schemes over `B`,
as a module over the ring of global functions on that object. -/
noncomputable abbrev pullbackSectionsObj
    (p : C ⥤ CategoryTheory.Over B) (F : B.Modules) (U : Cᵒᵖ) :
    ModuleCat.{u} ((Scheme.Over.structurePresheaf p).obj U) :=
  (RingedSpace.moduleGlobalSectionsFunctor
    (p.obj U.unop).left.toRingedSpace).obj ((pullback (p.obj U.unop).hom).obj F)

end AlgebraicGeometry.Scheme.Modules

namespace AlgebraicGeometry.StandardTopology.Big

end AlgebraicGeometry.StandardTopology.Big

namespace AlgebraicGeometry.Scheme.Zariski.Small

end AlgebraicGeometry.Scheme.Zariski.Small

namespace AlgebraicGeometry.Scheme.Etale.Small

end AlgebraicGeometry.Scheme.Etale.Small
