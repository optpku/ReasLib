/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.KrullDimension.Module
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import ReasLib.Algebra.Category.ModuleCat.TensorProduct
public import ReasLib.Algebra.Category.ModuleCat.Tor.EulerCharacteristic

/-!
# Intersection multiplicity of modules

This module records finiteness, dimension, vanishing, and positivity properties
of the Tor Euler characteristic over a regular local ring.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace CategoryTheory.ModuleCat.Tor

variable {R : Type u} [CommRing R] [IsRegularLocalRing R]
variable (M N : ModuleCat.{u} R)
  [hM_finite : Module.Finite R M] [hN_finite : Module.Finite R N]
  [hM_nontrivial : Nontrivial M] [hN_nontrivial : Nontrivial N]
variable (h_support :
  Module.support R (ModuleCat.TensorProduct.obj R M N) ⊆ {IsLocalRing.closedPoint R})

include hM_finite hN_finite hM_nontrivial hN_nontrivial h_support

end CategoryTheory.ModuleCat.Tor
