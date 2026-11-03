/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Algebra.Module.Bimodule.InternalHom
public import ReasLib.Algebra.Module.Bimodule.RelativeTensor.Map

/-!
# Tensor-Hom Currying for Algebra Bimodules

This file owns the universe-polymorphic concrete tensor-Hom equivalence for ordinary algebra
modules.  Its relative tensor quotient and instance-safe internal Hom live in independent leaves,
so consumers can import either construction without loading grading infrastructure.
-/

@[expose] public section

noncomputable section

namespace Module.Bimodule

universe i j u v w x y z t

variable {R : Type u} [CommRing R]
variable {A : Type v} [Ring A] [Algebra R A]
variable {B : Type w} [Ring B] [Algebra R B]

namespace TensorHom

open scoped _root_.RelativeTensor

variable {M : Type x} [AddCommGroup M] [Module R M] [Module Aᵐᵒᵖ M]
variable [IsScalarTower R Aᵐᵒᵖ M]
variable {N : Type y} [AddCommGroup N] [Module R N] [Module A N] [Module Bᵐᵒᵖ N]
variable [IsScalarTower R A N] [IsScalarTower R Bᵐᵒᵖ N]
variable [SMulCommClass A Bᵐᵒᵖ N]
variable {P : Type z} [AddCommGroup P] [Module R P] [Module Bᵐᵒᵖ P]
variable [IsScalarTower R Bᵐᵒᵖ P]

variable {Q : Type t} [AddCommGroup Q] [Module R Q] [Module Bᵐᵒᵖ Q]
variable [IsScalarTower R Bᵐᵒᵖ Q]

variable {N' : Type i} [AddCommGroup N'] [Module R N'] [Module A N'] [Module Bᵐᵒᵖ N']
variable [IsScalarTower R A N'] [IsScalarTower R Bᵐᵒᵖ N']
variable [SMulCommClass A Bᵐᵒᵖ N']

variable {M' : Type j} [AddCommGroup M'] [Module R M'] [Module Aᵐᵒᵖ M']
variable [IsScalarTower R Aᵐᵒᵖ M']

end TensorHom

end Module.Bimodule
