/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.ShortComplex.Exact
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.KernelPair
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points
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
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.PresentationRestriction
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.Pullback

/-!
# The atlas sequence of module pushforwards

A scheme atlas and its kernel pair give the canonical inclusion and difference
of restrictions computing pushforward of arbitrary structure-sheaf modules.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Modules.Atlas

variable {S : Scheme.{u}} {X Y : AlgebraicSpace S} {U : Over S}

/-- The projection `t : R ⟶ U` of the kernel pair `R = U ×_X U`. -/
def t (π : ofOver U ⟶ X)
    (hπ : (MorphismProperty.over (@AlgebraicGeometry.Etale)).presheaf π) :
    ofOver (kernelPair π hπ.rep).left ⟶ ofOver U :=
  ofOverMap (hπ.rep.fst' π)

/-- The projection `s : R ⟶ U` of the kernel pair `R = U ×_X U`. -/
def s (π : ofOver U ⟶ X)
    (hπ : (MorphismProperty.over (@AlgebraicGeometry.Etale)).presheaf π) :
    ofOver (kernelPair π hπ.rep).left ⟶ ofOver U :=
  ofOverMap (hπ.rep.snd π)

/-- `t` is `ofOverMap` of the first relatively representable kernel-pair projection. -/
theorem t_eq (π : ofOver U ⟶ X)
    (hπ : (MorphismProperty.over (@AlgebraicGeometry.Etale)).presheaf π) :
    t π hπ = ofOverMap (hπ.rep.fst' π) :=
  rfl

/-- `s` is `ofOverMap` of the second relatively representable kernel-pair projection. -/
theorem s_eq (π : ofOver U ⟶ X)
    (hπ : (MorphismProperty.over (@AlgebraicGeometry.Etale)).presheaf π) :
    s π hπ = ofOverMap (hπ.rep.snd π) :=
  rfl

/-- The two kernel-pair projections become equal after composition with `π`. -/
theorem t_comp_eq_s_comp (π : ofOver U ⟶ X)
    (hπ : (MorphismProperty.over (@AlgebraicGeometry.Etale)).presheaf π) :
    t π hπ ≫ π = s π hπ ≫ π :=
  (congrArg (fun φ ↦ φ ≫ π) (hπ.rep.map_fst' π)).trans (hπ.rep.w π)

end AlgebraicGeometry.AlgebraicSpace.Modules.Atlas
