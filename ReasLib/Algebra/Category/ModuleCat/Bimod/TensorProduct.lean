/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Module.TransferInstance
public import Mathlib.RingTheory.TensorProduct.Basic
public import ReasLib.Algebra.Module.Bimodule.Hom

/-!
# Tensor-product coefficient modules

This file restricts modules over a tensor-product algebra to the commuting module actions used by
the concrete bimodule presentation.
-/

@[expose] public section

noncomputable section

open scoped TensorProduct

namespace Module.Bimodule

universe u v w

variable {R : Type u} [CommRing R]
variable {A : Type v} [Ring A] [Algebra R A]
variable {B : Type w} [Ring B] [Algebra R B]

/-- The explicit carrier used when a module over `A ⊗[R] Bᵐᵒᵖ` is viewed as an `(A, B)`-bimodule. -/
def TensorProductModule (K : Type max v w u)
    [AddCommGroup K] [Module (A ⊗[R] Bᵐᵒᵖ) K] : Type max v w u :=
  ULift.{0} K

namespace TensorProductModule

variable {K : Type max v w u} [AddCommGroup K]
  [Module (A ⊗[R] Bᵐᵒᵖ) K]

/-- The additive structure on a restricted tensor-product module carrier. -/
instance instAddCommGroup : AddCommGroup (TensorProductModule (R := R) (A := A) (B := B) K) :=
  (Equiv.ulift : TensorProductModule (R := R) (A := A) (B := B) K ≃ K).addCommGroup

/-- The tensor-product algebra action on the restricted carrier. -/
instance instModuleCoeff : Module (A ⊗[R] Bᵐᵒᵖ)
    (TensorProductModule (R := R) (A := A) (B := B) K) :=
  (Equiv.ulift : TensorProductModule (R := R) (A := A) (B := B) K ≃ K).addEquiv.module _

/-- The induced `R`-module structure on a restricted tensor-product module carrier. -/
instance instModuleBase : Module R
    (TensorProductModule (R := R) (A := A) (B := B) K) :=
  Module.compHom _ (algebraMap R (A ⊗[R] Bᵐᵒᵖ))

/-- The induced left `A`-module structure on a restricted tensor-product module carrier. -/
instance instModuleLeft : Module A
    (TensorProductModule (R := R) (A := A) (B := B) K) :=
  Module.compHom _
    (Algebra.TensorProduct.includeLeft (R := R) (S := R) (A := A) (B := Bᵐᵒᵖ)).toRingHom

/-- The induced right `B`-module structure on a restricted tensor-product module carrier. -/
instance instModuleRight : Module Bᵐᵒᵖ
    (TensorProductModule (R := R) (A := A) (B := B) K) :=
  Module.compHom _ (Algebra.TensorProduct.includeRight (R := R) (A := A) (B := Bᵐᵒᵖ)).toRingHom

variable {K' : Type max v w u} [AddCommGroup K'] [Module (A ⊗[R] Bᵐᵒᵖ) K']

/-- The additive map induced on the restricted carriers by a tensor-product-linear map. -/
def mapAddHom (f : K →ₗ[A ⊗[R] Bᵐᵒᵖ] K') :
    TensorProductModule (R := R) (A := A) (B := B) K →+
      TensorProductModule (R := R) (A := A) (B := B) K' :=
  ((Equiv.ulift : TensorProductModule (R := R) (A := A) (B := B) K' ≃ K').addEquiv.symm.toAddMonoidHom.comp
      f.toAddMonoidHom).comp
    (Equiv.ulift : TensorProductModule (R := R) (A := A) (B := B) K ≃ K).addEquiv.toAddMonoidHom

end TensorProductModule

end Module.Bimodule
