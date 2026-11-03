/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Representable.Presentation
import StacksCheckRecall

@[expose] public section

universe u v

namespace CategoryTheory

open scoped Bicategory

variable {C : Type u} [Category.{v} C]
variable {P Q : FiberedCategoryOver.Groupoids C} {X Y : C}

variable (f : X ⟶ Y) {F G : P ⟶ Q}

/- Lemma 4.40.3 (1), surjectivity: for categories fibred in groupoids represented by `X` and
`Y`, every morphism `X ⟶ Y` is recovered from a `1`-morphism. -/

/- Lemma 4.40.3 (1), isomorphism classes: two `1`-morphisms between represented categories
fibred in groupoids determine the same map `X ⟶ Y` exactly when they are `2`-isomorphic. -/

/- Lemma 4.40.3 (2), existence: every `f : X ⟶ Y` is induced by a `1`-morphism between the
represented categories fibred in groupoids. -/

/- Lemma 4.40.3 (2), comparison existence: two inducing `1`-morphisms admit a `2`-isomorphism.
-/

/- Lemma 4.40.3 (2), comparison uniqueness: the `2`-isomorphism between two inducing
`1`-morphisms is unique. -/

end CategoryTheory
