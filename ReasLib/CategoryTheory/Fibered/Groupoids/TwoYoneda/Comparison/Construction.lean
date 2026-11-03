/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.Fibered.Groupoids.TwoYoneda.SplitModel

/-!
# Evaluation from the two-Yoneda split model

This file owns evaluation at the identity as a based functor from the split co-Grothendieck
model, together with its object, morphism, and projection computations. The raw functor assembly
remains private so downstream code depends only on stable computations.
-/

@[expose] public section

universe v u vS uS

namespace CategoryTheory

open scoped BasedFunctor

variable {C : Type u} [Category.{v} C]
variable {S : Type uS} [Category.{vS} S]

namespace TwoYoneda

section SplitToOriginalImplementation

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace Implementation

/- Proof strategy: expand the co-Grothendieck identity, cancel its `mapId` comparison, and
identify the tautological slice arrow over `𝟙 X.1` with the identity. -/

/- Proof strategy: use naturality of the second fiber component at the tautological slice arrow,
then the co-Grothendieck `mapComp` comparison and functoriality of the target based functor. -/

/- Proof strategy: use `Functor.ext`. On objects evaluate the based-functor projection equality
at `Over.mk (𝟙 U)`; on arrows the natural-transformation component is vertical and the
tautological slice arrow lies over the co-Grothendieck base arrow. -/

end Implementation

end SplitToOriginalImplementation

namespace splitToOriginal

/- Proof strategy: unfold the public comparison through its private implementation; its object
component is definitionally evaluation of the stored based functor at the identity slice. -/

/- Proof strategy: unfold the public comparison through its private implementation. -/

end splitToOriginal

end TwoYoneda

end CategoryTheory
