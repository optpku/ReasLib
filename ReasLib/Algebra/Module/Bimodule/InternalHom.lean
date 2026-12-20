/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Module.TransferInstance
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Algebra.Module.Bimodule.Hom

/-!
# Concrete Relative Internal Hom

The carrier of `Hom_B(N, P)` is wrapped rather than identified definitionally with the raw space
`N →ₗ[Bᵐᵒᵖ] P`.  Its right `A`-action is precomposition with the left action on `N`; keeping that
action on a distinct carrier prevents a scalar-action diamond with postcomposition actions that
may already exist on the raw linear-map space.

The generic categorical owner is `CategoryTheory.Bimod.InternalHom`.  This leaf supplies the
universe-polymorphic concrete presentation used for calculations with algebra modules.
-/

@[expose] public section

noncomputable section

namespace Module.Bimodule

universe i j u v w x y z t

variable {R : Type u} [CommRing R]
variable {A : Type v} [Ring A] [Algebra R A]
variable {B : Type w} [Ring B] [Algebra R B]

/-- The concrete right-`B`-linear internal Hom, on a carrier distinct from the raw linear-map
space so that its precomposition action is instance-safe. -/
@[stacks 09LN "concrete relative internal Hom carrier"]
def InternalHom
    (B : Type w) [Ring B]
    (N : Type y) [AddCommGroup N] [Module Bᵐᵒᵖ N]
    (P : Type z) [AddCommGroup P] [Module Bᵐᵒᵖ P] :=
  ULift.{0} (N →ₗ[Bᵐᵒᵖ] P)

namespace InternalHom

variable {N : Type y} [AddCommGroup N] [Module Bᵐᵒᵖ N]
variable {P : Type z} [AddCommGroup P] [Module Bᵐᵒᵖ P]

/-- Wrap a right-`B`-linear map as a concrete internal-Hom element. -/
def ofLinearMap (f : N →ₗ[Bᵐᵒᵖ] P) : InternalHom B N P :=
  ⟨f⟩

/-- The underlying right-`B`-linear map of a wrapped internal Hom. -/
def toLinearMap (f : InternalHom B N P) : N →ₗ[Bᵐᵒᵖ] P :=
  f.down

/-- The equivalence between the wrapped internal Hom and its underlying right-linear map space. -/
def equiv : InternalHom B N P ≃ (N →ₗ[Bᵐᵒᵖ] P) :=
  Equiv.ulift

/-- The additive group structure transported from right-`B`-linear maps. -/
instance instAddCommGroup : AddCommGroup (InternalHom B N P) :=
  (equiv (B := B) (N := N) (P := P)).addCommGroup

/-- The ground-ring module structure transported from right-`B`-linear maps. -/
instance instModuleBase [Module R P] [IsScalarTower R Bᵐᵒᵖ P] :
    Module R (InternalHom B N P) :=
  (equiv (B := B) (N := N) (P := P)).addEquiv.module R

/-- The wrapped internal Hom is `R`-linearly equivalent to the raw right-linear map space. -/
def linearEquiv [Module R P] [IsScalarTower R Bᵐᵒᵖ P] :
    InternalHom B N P ≃ₗ[R] (N →ₗ[Bᵐᵒᵖ] P) :=
  (equiv (B := B) (N := N) (P := P)).addEquiv.linearEquiv R

/-- Wrapped internal Homs act on their source. -/
instance instCoeFun : CoeFun (InternalHom B N P) (fun _ ↦ N → P) where
  coe f := toLinearMap f

section Precomposition

variable [Module A N] [SMulCommClass A Bᵐᵒᵖ N]

end Precomposition

variable [Module R N] [Module A N]
variable [IsScalarTower R A N] [IsScalarTower R Bᵐᵒᵖ N]
variable [SMulCommClass A Bᵐᵒᵖ N]
variable [Module R P] [IsScalarTower R Bᵐᵒᵖ P]

variable {N' : Type x} [AddCommGroup N'] [Module R N'] [Module A N'] [Module Bᵐᵒᵖ N']
variable [IsScalarTower R A N'] [IsScalarTower R Bᵐᵒᵖ N'] [SMulCommClass A Bᵐᵒᵖ N']

variable {Q : Type t} [AddCommGroup Q] [Module R Q] [Module Bᵐᵒᵖ Q]
variable [IsScalarTower R Bᵐᵒᵖ Q]

end InternalHom

end Module.Bimodule
