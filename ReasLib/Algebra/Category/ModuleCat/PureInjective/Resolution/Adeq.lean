/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
public import Mathlib.CategoryTheory.Abelian.Injective.Ext
public import Mathlib.Algebra.Category.Grp.Ulift
public import Mathlib.Algebra.Group.Shrink
public import Mathlib.CategoryTheory.Abelian.Subcategory
public import ReasLib.Algebra.Homology.CochainComplex.HomComplex.Comparison
public import ReasLib.Algebra.Homology.Embedding.Functor
public import ReasLib.Algebra.Category.CommRingCat.Under.ModuleValuedFunctor.Abelian
public import ReasLib.Algebra.Category.CommRingCat.Under.ModuleValuedFunctor.Adequacy
public import ReasLib.Algebra.Category.CommRingCat.Under.ModuleValuedFunctor.Restriction
public import ReasLib.Algebra.Category.ModuleCat.PureInjective.Resolution.PureExt

/-!
# Augmentation of pure injective coresolutions

The initial map from a module to degree zero of its pure injective coresolution
is killed by the first differential. This gives the augmentation as a cochain map
from the complex concentrated in degree zero to the coresolution.
-/

@[expose] public section

open CategoryTheory Opposite

noncomputable section

universe w u

namespace ModuleCat.PureInjectiveCoresolution

variable {A : CommRingCat.{u}} {N : ModuleCat.{u} A}

/-- The augmentation of a pure injective resolution, bundled as a morphism from the
degree-zero cochain complex. -/
noncomputable def augmentation (I : PureInjectiveCoresolution N) :
    (CochainComplex.single₀ (ModuleCat.{u} A)).obj N ⟶ I.cocomplex :=
  (CochainComplex.fromSingle₀Equiv I.cocomplex N).symm ⟨I.ι, I.ι_d⟩

end ModuleCat.PureInjectiveCoresolution
