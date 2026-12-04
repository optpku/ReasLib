/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.Coextension
public import ReasLib.Algebra.Homology.DerivedCategory.ScalarExtension.Pushout.TorIndependent
public import ReasLib.RingTheory.Algebra.TensorProduct.RightAlgebra

/-!
# Derived coextension and base change

This module reexports derived coextension of scalars and its adjunction with
restriction of scalars, alongside the comparison framework for Tor-independent
derived base change across a tensor-product square. It also exposes the scoped
algebra structure on a tensor product coming from its right factor.
-/

@[expose] public section

noncomputable section

open CategoryTheory
open scoped TensorProduct Algebra.TensorProduct.Right

universe u

namespace CategoryTheory.ModuleCat

variable {R A R' : Type u} [CommRing R] [CommRing A] [CommRing R']
variable [Algebra R A] [Algebra R R']

end CategoryTheory.ModuleCat
