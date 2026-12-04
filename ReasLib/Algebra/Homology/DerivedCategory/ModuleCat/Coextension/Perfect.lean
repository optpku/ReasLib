/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.RingHom
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.Coextension
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.Tensor.ChangeOfRings
public import ReasLib.Algebra.Homology.DerivedCategory.Perfect

/-!
# Derived coextension and perfect complexes

This module re-exports derived coextension of scalars and the derived tensor
product obtained by first extending scalars and then tensoring over the target
ring. It also exposes the perfectness predicates for modules and derived
objects, defined through bounded complexes of finite projective modules.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace CategoryTheory.ModuleCat.DerivedCoextension

variable {R A : Type u} [CommRing R] [CommRing A]

end CategoryTheory.ModuleCat.DerivedCoextension
