/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.AdicCompletion.Algebra
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.TensorProduct.Maps
public import ReasLib.Algebra.Category.CommAlgCat.TopologicallyFiniteType

@[expose] public section

noncomputable section

open CategoryTheory TensorProduct

open scoped TensorProduct

universe u

variable {A1 A2 : Type u} [CommRing A1] [CommRing A2] [Algebra A1 A2]

namespace Algebra.TopologicallyFiniteType

/-- The extension of an ideal of `A2` to `B ⊗[A1] A2` along `includeRight`. -/
def tensorExtensionIdeal (I2 : Ideal A2) (B : Type u) [CommRing B] [Algebra A1 B] :
    Ideal (B ⊗[A1] A2) :=
  I2.map (Algebra.TensorProduct.includeRight : A2 →ₐ[A1] B ⊗[A1] A2).toRingHom

/-- The adic completion of `B ⊗[A1] A2` along the extended ideal of `I2`. -/
abbrev completedBaseChange (A1 : Type u) {A2 : Type u} [CommRing A1] [CommRing A2]
    [Algebra A1 A2] (I2 : Ideal A2) (B : Type u) [CommRing B] [Algebra A1 B] : Type u :=
  AdicCompletion (tensorExtensionIdeal I2 B : Ideal (B ⊗[A1] A2)) (B ⊗[A1] A2)

/-- The canonical `A2`-algebra structure on completed base change. -/
instance instAlgebra (I2 : Ideal A2) (B : Type u) [CommRing B] [Algebra A1 B] :
    Algebra A2 (completedBaseChange A1 I2 B) :=
  ((algebraMap (B ⊗[A1] A2) (completedBaseChange A1 I2 B)).comp
    (Algebra.TensorProduct.includeRight : A2 →ₐ[A1] B ⊗[A1] A2).toRingHom).toAlgebra

end Algebra.TopologicallyFiniteType

namespace CommAlgCat.TopologicallyFiniteType

open Algebra.TopologicallyFiniteType

end CommAlgCat.TopologicallyFiniteType
