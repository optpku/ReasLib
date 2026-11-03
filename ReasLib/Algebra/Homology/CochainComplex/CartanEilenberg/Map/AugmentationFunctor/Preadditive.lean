/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.CartanEilenberg.Map.AugmentationFunctor
public import ReasLib.Algebra.Homology.CochainComplex.CartanEilenberg.Map.TotalFunctor.Preadditive

/-!
# Additive source functors for Cartan--Eilenberg augmentations

The source complexes occurring in raw and mapped augmentation transformations inherit canonical
additive structures.  Registering them here keeps augmentation arguments free of local instance
reconstruction.
-/

@[expose] public section

open CategoryTheory ComplexShape

noncomputable section

universe v₁ v₂ u₁ u₂

namespace CochainComplex.CartanEilenbergResolution.Bundled

variable {A : Type u₁} [Category.{v₁} A] [Abelian A]

namespace Total

end Total

namespace MappedTotal

variable {B : Type u₂} [Category.{v₂} B] [Abelian B]

end MappedTotal

end CochainComplex.CartanEilenbergResolution.Bundled
