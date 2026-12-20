/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import ReasLib.Algebra.Category.ModuleCat.CharacterModule.Functor
public import ReasLib.Algebra.Module.CharacterModule.Evaluation
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Evaluation as a natural transformation

For an arbitrary ring, character duality changes the scalar ring from `R`
to `Rᵐᵒᵖ`.  Applying it twice and restricting scalars along
`RingEquiv.opOp R` gives the canonical double-dual endofunctor on left
`R`-modules.  The commutative-ring presentation is retained as a simpler
specialization.

@stack 01DB
-/

open CategoryTheory

universe u v

noncomputable section

namespace CharacterModule

section Opposite

variable (R : Type u) [Ring R]

/-- The double character module of a left module over an arbitrary ring,
transported from `Rᵐᵒᵖᵐᵒᵖ` back to `R`. -/
@[stacks 01DB "double character module over a ring"]
abbrev opBidualObj (M : ModuleCat.{v} R) : ModuleCat.{v} R :=
  ModuleCat.of R (CharacterModule (CharacterModule M))

/- Proof strategy: unfold `opBidualFunctor` and `opBidualObj`; the two
objects are definitionally equal. -/

/- Proof strategy: extensionality at `χ : CharacterModule M`, then use
`op_smul_apply` twice and the definition of restriction of scalars. -/

/- Proof strategy: unfold `opEvaluationApp` and `opEvaluationAdd`, then
apply `CharacterModule.eval_apply`. -/

/- Proof strategy: extensionality on a module element and a character, then
use `opEvaluationApp_apply` and the pointwise formula for `opFunctor`. -/

/- Proof strategy: forget the scalar actions and apply
`CharacterModule.eval_injective`. -/

/- Proof strategy: combine `ModuleCat.mono_iff_injective` with
`opEvaluationApp_injective`. -/

end Opposite

section Commutative

variable (R : Type u) [CommRing R]

/- Proof strategy: extensionality on a module element and a character, then
use the pointwise formulas for `dualMap` and `evalLinear`. -/

/- Proof strategy: unfold `evaluation` and `evaluationApp`. -/

/- Proof strategy: identify the underlying map with `evalLinear R` and apply
`evalLinear_injective`. -/

/- Proof strategy: use `ModuleCat.mono_iff_injective` and
`evaluation_app_injective`. -/

end Commutative

end CharacterModule
