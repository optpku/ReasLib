/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.SpacesAtlasCharts
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.BaseChange
public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.Algebra.Category.Ring.Limits
public import ReasLib.CategoryTheory.Sites.Topos.Cocontinuous.SheafCompose
public import ReasLib.CategoryTheory.Sites.LocallyBijective.Inverse
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Basic
public import ReasLib.Algebra.Category.Ring.Sheaf
public import ReasLib.CategoryTheory.Sites.Ringed.Map
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Sites.StructureSheaf
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings
public import ReasLib.CategoryTheory.Sites.Topos.ModuleAdjunction

/-!
# Direct image and change of coefficients for sheaves

The continuous direct image along a functor of sites commutes with composition
by a functor between coefficient categories, provided composition preserves the
sheaf condition on both sites. The comparison `continuousComposeIso` is the
identity isomorphism, since the two composites agree definitionally.
-/

@[expose] public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open AlgebraicGeometry.AlgebraicSpace
noncomputable section
universe u

namespace AlgebraicGeometry.AlgebraicSpace.EtaleAdditive
variable {S : Scheme.{u}} {X Y : AlgebraicSpace S}

/-- Continuous direct image and coefficient composition have definitionally equal
carriers and maps, so their comparison is the actual identity isomorphism. -/
def continuousComposeIso
    {C D : Type _} [Category C] [Category D] {A B : Type _} [Category A] [Category B]
    (v : C ⥤ D) (F : A ⥤ B) (J : GrothendieckTopology C) (K : GrothendieckTopology D)
    [v.IsContinuous J K] [J.HasSheafCompose F] [K.HasSheafCompose F] :
    v.sheafPushforwardContinuous A J K ⋙ sheafCompose J F ≅
      sheafCompose K F ⋙ v.sheafPushforwardContinuous B J K := Iso.refl _

end AlgebraicGeometry.AlgebraicSpace.EtaleAdditive
