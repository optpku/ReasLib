/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Algebra.Module.Bimodule.Hom
public import ReasLib.Algebra.Module.Bimodule.RelativeTensor

/-!
# Functorial Maps on Relative Tensor Products

This file provides the maps induced in either relative tensor factor, their simultaneous
bifunctorial map, evaluation on pure tensors, interchange, identity, and composition laws.
-/

@[expose] public section

noncomputable section

namespace Module.Bimodule

universe i j u v w x y z t

variable {R : Type u} [CommRing R]
variable {A : Type v} [Ring A] [Algebra R A]
variable {B : Type w} [Ring B] [Algebra R B]

namespace RelativeTensor

variable {M : Type x} [AddCommGroup M] [Module R M] [Module Aᵐᵒᵖ M]
variable [IsScalarTower R Aᵐᵒᵖ M]
variable {N : Type y} [AddCommGroup N] [Module R N] [Module A N]
variable [IsScalarTower R A N]
variable [Module Bᵐᵒᵖ N] [IsScalarTower R Bᵐᵒᵖ N]
variable [SMulCommClass A Bᵐᵒᵖ N]

variable {M' : Type t} [AddCommGroup M'] [Module R M'] [Module Aᵐᵒᵖ M']
variable [IsScalarTower R Aᵐᵒᵖ M']

/-- The ground-ring tensor map induced by a right `A`-linear map in the first factor. -/
def mapLeftRaw (f : M →ₗ[Aᵐᵒᵖ] M') :
    Raw (R := R) (M := M) (N := N) →ₗ[R] Raw (R := R) (M := M') (N := N) :=
  TensorProduct.map (f.restrictScalars R) (LinearMap.id : N →ₗ[R] N)

variable {N' : Type z} [AddCommGroup N'] [Module R N'] [Module A N'] [Module Bᵐᵒᵖ N']
variable [IsScalarTower R A N'] [IsScalarTower R Bᵐᵒᵖ N'] [SMulCommClass A Bᵐᵒᵖ N']

/-- The ground-ring tensor map induced by a bimodule morphism in the second factor. -/
def mapRightRaw (f : Hom (R := R) (A := A) (B := B) (N := N) (N' := N')) :
    Raw (R := R) (M := M) (N := N) →ₗ[R] Raw (R := R) (M := M) (N := N') :=
  TensorProduct.map (LinearMap.id : M →ₗ[R] M) ((Hom.toRightLinearMap f).restrictScalars R)

end RelativeTensor

end Module.Bimodule
