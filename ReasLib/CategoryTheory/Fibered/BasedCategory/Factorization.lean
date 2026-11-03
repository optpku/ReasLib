/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.BasedCategory.Basic
public import ReasLib.CategoryTheory.Fibered.BasedCategory.NaturalTransformation
import Mathlib.Tactic.CrossRefAttribute

/-!
# Strict factorization over a based target

This module contains the target-forgetting and target-overcategory bridges for strict
factorizations of categories over a fixed base.  These constructions concern arbitrary based
categories; groupoid-fibration comparison theorems build on them in a separate module.
-/

@[expose] public section

universe u v uX uX' uX'' uY vX vX' vX'' vY

namespace CategoryTheory

namespace BasedFunctor

variable {C : Type u} [Category.{v} C]
variable {X : BasedCategory.{vX, uX} C}
variable {X' : BasedCategory.{vX', uX'} C}
variable {X'' : BasedCategory.{vX'', uX''} C}
variable {Y : BasedCategory.{vY, uY} C}
variable {F : X ⥤ᵇ Y} {f : X' ⥤ᵇ Y} {g : X'' ⥤ᵇ Y}

/- Proof strategy: rewrite `X'.p` and `X''.p` using `f.w` and `g.w`; after reassociation,
`h.w` gives the middle equality. -/

namespace Factorization

/- Proof strategy: apply `congrArg BasedFunctor.toFunctor` to `ha`. -/

end Factorization

end BasedFunctor

namespace BasedNatTrans

variable {C : Type u} [Category.{v} C]
variable {X' : BasedCategory.{vX', uX'} C}
variable {X'' : BasedCategory.{vX'', uX''} C}
variable {Y : BasedCategory.{vY, uY} C}
variable {f : X' ⥤ᵇ Y} {g : X'' ⥤ᵇ Y}
variable {h k l : BasedCategory.ofFunctor g.toFunctor ⥤ᵇ
  BasedCategory.ofFunctor f.toFunctor}

end BasedNatTrans

namespace BasedFunctor

variable {C : Type u} [Category.{v} C]
variable {X' : BasedCategory.{vX', uX'} C}
variable {X'' : BasedCategory.{vX'', uX''} C}
variable {Y : BasedCategory.{vY, uY} C}

/- Axiom audit: the non-Prop payloads of `forgetTarget` and `Factorization.overTarget` are exactly the
supplied total functors. Their `sorryAx` dependency is confined to the Prop-valued commuting
fields. -/

end BasedFunctor

end CategoryTheory
