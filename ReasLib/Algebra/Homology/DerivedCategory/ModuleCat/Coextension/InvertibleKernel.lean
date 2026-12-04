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

/-!
# Derived coextension and invertible kernels

This module brings together derived coextension, perfect complexes, derived
internal Hom, and the derived tensor product under change of rings. It also
reexports the theory of tensor-invertible modules, including their
characterization as finite locally free modules of rank one, for use when the
kernel of an algebra map is invertible.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace CategoryTheory.ModuleCat.DerivedCoextension

variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
  [Module.Invertible R (RingHom.ker (algebraMap R A))]

end CategoryTheory.ModuleCat.DerivedCoextension
