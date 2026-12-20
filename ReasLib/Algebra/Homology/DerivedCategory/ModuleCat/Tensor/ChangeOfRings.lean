/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.ScalarExtension
public import ReasLib.Algebra.Homology.DerivedCategory.TensorProduct
import Mathlib.Tactic.CrossRefAttribute

/-!
# Derived tensor product under change of rings

For a ring map `R ⟶ A` and a fixed object of `D(A)`, this leaf packages derived scalar
extension followed by the fixed-right derived tensor product.  The resulting functor is the
canonical owner of the change-of-rings notation `K ⊗[R]^L[A] N`.

@stack 06Y6
@stack 0BYK
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace CategoryTheory

variable {R A : Type u} [CommRing R] [CommRing A]

local notation "DModA" => DerivedCategory (ModuleCat A)

namespace DerivedTensorChangeOfRings

/- The source-facing notation for the derived change-of-rings object. -/
set_option quotPrecheck false in
scoped notation:70 K:70 " ⊗[" R:70 "]^L[" A:70 "] " N:71 =>
  (CategoryTheory.derivedTensorChangeOfRings (algebraMap R A) N).obj K

end DerivedTensorChangeOfRings

end CategoryTheory
