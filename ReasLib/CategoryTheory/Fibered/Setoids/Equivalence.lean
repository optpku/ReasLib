/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.Fibered.Equivalence
public import ReasLib.CategoryTheory.Fibered.Setoids.Bicategory
public import ReasLib.CategoryTheory.Functor.IsomorphismClasses

/-!
# Equivalence criteria for categories fibred in setoids

This module collects the consequences of equivalences over a fixed base for
the setoid-fibred condition and for fiberwise isomorphism classes.
-/

@[expose] public section

universe u v uS vS uX vX uY vY

namespace CategoryTheory

open scoped Bicategory

variable {C : Type u} [Category.{v} C]

namespace BasedFunctor

variable {X : BasedCategory.{vX, uX} C}
variable {Y : BasedCategory.{vY, uY} C}

namespace IsEquivalence

/- Proof strategy: use the chosen quasi-inverse to transport fibredness and the induced equivalence
on each standard fiber to transport groupoidality and thinness. -/

end IsEquivalence

/- Proof strategy: regard the target as fibred in setoids and apply
`BasedFunctor.IsEquivalence.sourceInSetoids`. -/

/- Proof strategy: `F.fiberFunctor.isEquivalence` and discreteness of the target fiber reduce this
to `Functor.isoClassesToObj.bijective_of_isEquivalence`. -/

/- Axiom audit: both functions are explicit. `toFun` is the canonical quotient map and `invFun`
uses the named inverse based functor; `sorryAx` occurs only in the two Prop-valued inverse laws. -/

/- Proof strategy: apply `Functor.isoClassesToObj.mk` to `F.fiberFunctor U`. -/

/- Proof strategy: unfold the inverse function of the explicit equivalence. -/

namespace QuasiInverse

variable {F : X ⥤ᵇ Y}

end QuasiInverse

end BasedFunctor

namespace BasedCategory

variable {X Y : BasedCategory.{vS, uS} C}

/- Proof strategy: use closure of the fibred-in-setoids object property under bicategorical
equivalence and the canonical implication from discrete fibrations to setoid fibrations. -/

/- Proof strategy: restrict `e` to the fiber over `U`; essential surjectivity gives surjectivity
onto the discrete target fiber, while full faithfulness and discreteness give injectivity on
source isomorphism classes. -/

/- Axiom audit: the forward and inverse functions are explicit functions of `e.hom` and `e.inv`.
Only the Prop-valued inverse laws remain deferred. -/

/- Proof strategy: apply `Functor.isoClassesToObj.mk` to `e.hom.fiberFunctor U`. -/

/- Proof strategy: unfold the inverse function of the explicit equivalence. -/

end BasedCategory

end CategoryTheory
