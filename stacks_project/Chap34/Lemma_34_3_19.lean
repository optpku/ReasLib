/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Zariski.BaseChange
import StacksCheckRecall

@[expose] public section

open CategoryTheory
open AlgebraicGeometry
open scoped MorphismOfTopoiIn

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme

variable {S S' T T' : Scheme.{u}}
variable (f : T ⟶ S) (g : S' ⟶ S) (f' : T' ⟶ S') (g' : T' ⟶ T)
variable (sq : IsPullback g' f' f g)

/- Lemma 34.3.19 (1): for a cartesian square of schemes, pulling the big Zariski direct image
`f_{big,*}` back along the relocalization morphism `i_g` agrees with first pulling back along
`i_{g'}` and then applying the small Zariski direct image `f'_{small,*}`. -/

/- Lemma 34.3.19 (2): for a cartesian square of schemes, pulling the big Zariski direct image
`f_{big,*}` back along `g_{big}` agrees with first pulling back along `g'_{big}` and then applying
the big Zariski direct image `f'_{big,*}`. -/

end AlgebraicGeometry.Scheme
