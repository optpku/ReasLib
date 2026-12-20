/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Algebra.Category.ModuleCat.CharacterModule.Evaluation
public import ReasLib.Algebra.Category.ModuleCat.Free.Adjunction
public import ReasLib.CategoryTheory.Abelian.FunctorialInjectives.Definition
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Functorial injective embeddings from character modules

For a left module `M` over an arbitrary ring `R`, this file implements the
source construction `J(M) = CharacterModule (F (CharacterModule M))` with
`F` taken over `Rᵐᵒᵖ`. The second character dual is transported along
`RingEquiv.opOp R`; evaluation followed by dualization of the free-module
counit gives a natural embedding `M ⟶ J(M)`.

@stack 01DC
@stack 01DD
-/

open CategoryTheory

noncomputable section

universe u v

namespace CharacterModule.Resolution

variable (R : Type u) [Ring R]

/-- The free module over `Rᵐᵒᵖ` on the underlying set of the character
module of `M`. -/
@[stacks 01DD "free opposite-ring module in the character resolution"]
noncomputable abbrev freeObj (M : ModuleCat.{max u v} R) :
    ModuleCat.{max u v} Rᵐᵒᵖ :=
  ModuleCat.Free.obj Rᵐᵒᵖ (CharacterModule M)

/-- The canonical injective target `J(M) = CharacterModule (F
(CharacterModule M))`, with the second character dual transported from
`Rᵐᵒᵖᵐᵒᵖ` to `R`. -/
@[stacks 01DC "explicit character-module injective target"]
noncomputable abbrev obj (M : ModuleCat.{max u v} R) :
    ModuleCat.{max u v} R :=
  ModuleCat.of R (CharacterModule (freeObj R M))

/- Proof strategy: unfold `functor`, `freeObj`, and `obj`; the two sides are
definitionally equal. -/

/- Proof strategy: expand `ιApp`; use naturality of character evaluation,
naturality of the free-forget counit, and functoriality of character duality. -/

/- Proof strategy: unfold `ιAppValue`, use the application formula for
`CharacterModule.dualOpposite`, and the free-forget counit formula on
`ModuleCat.Free.mk`. -/

/- Proof strategy: evaluate the target character on the free generator
`ModuleCat.Free.mk Rᵐᵒᵖ χ`. Equality of images then implies equality under
`CharacterModule.eval`, so `CharacterModule.eval_injective` concludes. The
same argument is valid after the `Rᵐᵒᵖᵐᵒᵖ`-to-`R` scalar transport. -/

/- Proof strategy: use `mono_opEvaluationApp`, the opposite-ring dual
mono criterion, and `ModuleCat.Free.counit_app_epi`, together with
preservation of monomorphisms by restriction of scalars. -/

/- Proof strategy: apply the injectivity criterion for the character dual of
the free `Rᵐᵒᵖ`-module, then transport the resulting
`Rᵐᵒᵖᵐᵒᵖ`-module along `RingEquiv.opOp R`. -/

/- Proof strategy: use `Module.injective_iff_injective_object` and
`injective R M`. -/

end CharacterModule.Resolution
