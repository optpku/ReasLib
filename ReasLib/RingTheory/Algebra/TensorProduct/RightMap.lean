/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.RingTheory.TensorProduct.Maps
public import ReasLib.RingTheory.Algebra.TensorProduct.RightAlgebra

/-!
# Right-Oriented Tensor-Product Maps

This leaf owns the tensor-product map induced by a scalar tower when the
unchanged tensor factor is written on the right.
-/

@[expose] public section

universe u v w

open scoped TensorProduct Algebra.TensorProduct.Right

namespace Algebra

variable (R : Type u) (S : Type v) [CommRing R] [CommRing S] [Algebra R S]

section

/-- The canonical right-tensor algebra map induced by a scalar tower `R → Q → S`. -/
noncomputable def tensor_right_map {Q : Type*} [CommRing Q] [Algebra R Q]
    [Algebra Q S] [IsScalarTower R Q S] {T : Type w} [CommRing T] [Algebra R T] :
    Q ⊗[R] T →ₐ[T] S ⊗[R] T :=
  (Algebra.TensorProduct.commRight R T S).toAlgHom.comp
    ((Algebra.TensorProduct.map (AlgHom.id T T) (IsScalarTower.toAlgHom R Q S)).comp
      (Algebra.TensorProduct.commRight R T Q).symm.toAlgHom)

end

end Algebra
