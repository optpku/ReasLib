/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.Coextension.Perfect
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.Coextension.RHom
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.Tensor.ChangeOfRings
public import ReasLib.RingTheory.PicardGroup.Invertible

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace CategoryTheory.ModuleCat.DerivedCoextension

variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
  [Module.Invertible R (RingHom.ker (algebraMap R A))]

end CategoryTheory.ModuleCat.DerivedCoextension
