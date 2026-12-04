/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.Coextension.BaseChange
public import ReasLib.Algebra.Homology.DerivedCategory.InternalHom.Functoriality.Perfect

/-!
# Derived coextension, base change, and internal Hom

This module re-exports derived coextension of scalars, Tor-independent base
change for extension of scalars, and finiteness infrastructure for comparing
derived tensor products with internal Hom. The comparison infrastructure
includes perfectness and pseudo-coherence for complexes of modules.
-/

@[expose] public section

noncomputable section

open CategoryTheory
open DerivedCategory
open DerivedTensor.Right.Monoidal
open InternalHom.TensorLeft

universe u

namespace CategoryTheory.ModuleCat

variable {R A R' : Type u} [CommRing R] [CommRing A] [CommRing R']
variable [Algebra R A] [Algebra R R']
variable [MonoidalCategory (DerivedCategory (ModuleCat.{u} R))]
variable [BraidedCategory (DerivedCategory (ModuleCat.{u} R))]

end CategoryTheory.ModuleCat
