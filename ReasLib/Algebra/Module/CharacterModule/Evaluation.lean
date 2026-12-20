/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Module.CharacterModule
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Evaluation into the double character module

The primary evaluation map is additive and therefore independent of any
chosen scalar ring. A commutative-ring linear view is supplied separately.

@stack 01DB
-/

universe u v

namespace CharacterModule

/-- Evaluation of additive characters gives a canonical additive map into
the double character module. -/
@[stacks 01DB "evaluation into the double character module"]
def eval {A : Type v} [AddCommGroup A] :
    A →+ CharacterModule (CharacterModule A) :=
  AddMonoidHom.eval

/- Proof strategy: unfold `eval`; this is the application rule for
`AddMonoidHom.eval`. -/

/- Proof strategy: if every character vanishes on `a`, apply
`CharacterModule.eq_zero_of_character_apply`. -/

section Linear

variable (R : Type u) [CommRing R]
variable {M : Type v} [AddCommGroup M] [Module R M]

/- Proof strategy: extensionality at a character and two applications of
`CharacterModule.smul_apply`. -/

/- Proof strategy: unfold `evalLinear` and apply `eval_apply`. -/

/- Proof strategy: use `eval_injective`; `evalLinear` has the same underlying
function as `eval`. -/

end Linear

end CharacterModule
