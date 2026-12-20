/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Module.CharacterModule
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Character modules over opposite rings

An additive character on a left `R`-module is canonically a left
`Rᵐᵒᵖ`-module. This leaf exposes that scalar action and the corresponding
contravariant linear map without imposing commutativity on `R`.
-/

universe u v w

namespace CharacterModule

variable {R : Type u} [Semiring R]

/-- The canonical left `Rᵐᵒᵖ`-module structure on additive characters of a
left `R`-module. -/
@[stacks 01D9 "opposite scalar action on character modules"]
instance instModuleOpposite (M : Type v) [AddCommGroup M] [Module R M] :
    Module Rᵐᵒᵖ (CharacterModule M) :=
  AddMonoidHom.instDomMulActModule

section OppositeDual

variable (R : Type u) [Semiring R]

/-- The canonical `R`-module structure on the character dual of an
`Rᵐᵒᵖ`-module, obtained by restricting along `RingEquiv.opOp R`. -/
@[stacks 01DB "opposite-ring scalar action on second character duals"]
instance (priority := 900) opDualModule (M : Type v) [AddCommGroup M]
    [Module Rᵐᵒᵖ M] : Module R (CharacterModule M) :=
  Module.compHom _ (RingEquiv.opOp R).toRingHom

end OppositeDual

/- Proof strategy: use `DomMulAct.smul_addMonoidHom_apply`. -/

/- Proof strategy: extensionality at `m : M`, then use `op_smul_apply` and
`f.map_smul`. -/

/- Proof strategy: unfold `dualOpposite` and use
`CharacterModule.dual_apply`. -/

/- Proof strategy: extensionality on a character and a module element, then
use `dualOpposite_apply`. -/

/- Proof strategy: extensionality on a character and a module element, then
use `dualOpposite_apply`. -/

/- Proof strategy: extensionality on a character and a module element, then
use `dualOpposite_apply` and additivity of the character. -/

/- Proof strategy: extensionality and `dualOpposite_apply`, followed by
`map_zero`. -/

end CharacterModule
