/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.LinearAlgebra.Dual.BaseChange
public import ReasLib.Algebra.Module.RelativeDualizing

@[expose] public section

open AlgebraicGeometry
open scoped Algebra.DualModule TensorProduct TensorProduct.Right

universe u v

/-- The canonical map from a base-changed finite model `B ⊗[R] C'` to its open
subalgebra `C`. -/
def Algebra.RelativeDual.baseChangeHom
    (R B C' C : Type u)
    [CommRing R] [CommRing B] [CommRing C'] [CommRing C]
    [Algebra R B] [Algebra R C'] [Algebra R C] [Algebra B C] [Algebra C' C]
    [IsScalarTower R B C] [IsScalarTower R C' C] :
    (B ⊗[R] C') →ₐ[B] C :=
  Algebra.TensorProduct.lift (Algebra.ofId B C)
    (IsScalarTower.toAlgHom R C' C) (fun _ _ ↦ mul_comm _ _)

/-- The canonical algebra structure on `C` over the base-changed finite model
`B ⊗[R] C'`. -/
scoped instance Algebra.RelativeDual.baseChangeAlgebra
    (R B C' C : Type u)
    [CommRing R] [CommRing B] [CommRing C'] [CommRing C]
    [Algebra R B] [Algebra R C'] [Algebra R C] [Algebra B C] [Algebra C' C]
    [IsScalarTower R B C] [IsScalarTower R C' C] :
    Algebra (B ⊗[R] C') C :=
  (Algebra.RelativeDual.baseChangeHom R B C' C).toAlgebra

open scoped Algebra.RelativeDual

namespace Algebra.RelativeDualizingModule

end Algebra.RelativeDualizingModule
