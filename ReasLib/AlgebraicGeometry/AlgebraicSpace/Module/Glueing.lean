/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Category.Cat
public import Mathlib.CategoryTheory.Whiskering
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.IdentityChart
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings
public import ReasLib.Algebra.Category.Ring.Sheaf
public import ReasLib.CategoryTheory.Sites.Ringed.Map
public import ReasLib.Algebra.Category.Ring.Sheaf.Internal
public import ReasLib.CategoryTheory.Sites.Topos.ModuleAdjunction
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.TensorScalarExtension
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.SpacesAtlasCharts
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.BaseChange
public import ReasLib.CategoryTheory.Sites.LocallyBijective.Inverse
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Basic
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Sites.StructureSheaf

/-!
# Glueing modules on small étale sites of algebraic spaces

A sheaf of `𝒪_X`-modules on `X_étale` determines an `𝒪_U`-module on `U_étale` for every
object `U` of `X_étale`, together with module-pullback transition isomorphisms along
morphisms of `X_étale`. This module packages those compatible systems.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Opposite
open AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.SmallEtaleGlueing
  (   ofOverMap_id ofOverMap_comp ofOverMap_triangle)
open CategoryTheory.Sheaf.InternalModule

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.SmallEtaleModuleGlueing

variable {S : Scheme.{u}}

/-- The structure morphism of an object of `X_étale` is étale. -/
instance etale_objHom {X : AlgebraicSpace S} (U : smallEtaleSite X) : Etale U.hom :=
  U.prop

namespace Object

variable {X : AlgebraicSpace S}

end Object

namespace Hom

variable {X : AlgebraicSpace S}

end Hom

namespace Object

variable {X : AlgebraicSpace S}

end Object

variable {X : AlgebraicSpace S}

end AlgebraicGeometry.AlgebraicSpace.SmallEtaleModuleGlueing
