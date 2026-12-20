/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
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
public import ReasLib.Algebra.Category.CommRingCat.Under.ModuleValuedFunctor.Restriction
public import Mathlib.Algebra.Homology.Homotopy
public import Mathlib.Algebra.Module.FinitePresentation
public import ReasLib.Algebra.Category.ModuleCat.PureInjective.Resolution
public import ReasLib.Algebra.Category.ModuleCat.PureProjective.Resolution.HomComplex
public import ReasLib.Algebra.Homology.CochainComplex.HomComplex.Module

/-!
# Augmentation of pure injective coresolutions

The initial map from a module to degree zero of its pure injective coresolution
is killed by the first differential. This gives the augmentation as a cochain map
from the complex concentrated in degree zero to the coresolution.
-/

/-!
## Integer-indexed pure injective coresolutions

For use with the Hom complex in pure Ext, a pure injective coresolution is viewed as an
integer-indexed cochain complex. Its terms and differentials in nonnegative degrees come
from the original coresolution, and its terms in negative degrees are zero.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace ModuleCat.PureInjectiveCoresolution

variable {A : Type u} [CommRing A]
variable {N : ModuleCat.{v} A}

/-- The integer-indexed cochain complex obtained by extending a coresolution by zero in
negative degrees. -/
noncomputable def cochainComplex (I : PureInjectiveCoresolution N) :
    CochainComplex (ModuleCat.{v} A) ℤ :=
  I.cocomplex.extend ComplexShape.embeddingUpNat

end ModuleCat.PureInjectiveCoresolution

end

end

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
