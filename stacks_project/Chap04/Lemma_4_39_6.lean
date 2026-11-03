/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Setoids.Components.Equivalence
import StacksCheckRecall

@[expose] public section

universe u v

namespace CategoryTheory

open scoped Bicategory

variable {C : Type u} [Category.{v} C]
variable (X Y : FiberedCategoryOver.Setoids C)
variable {F G : X ⟶ Y}

/- Lemma 4.39.6 (1): fibrewise `π₀` followed by the discrete Grothendieck construction is a
pseudofunctor to the locally discrete bicategory of categories fibred in sets. -/

/- Lemma 4.39.6 (2): equal maps on fibrewise components come from a unique `2`-isomorphism. -/

/- Lemma 4.39.6 (3): every morphism between associated categories fibred in sets is induced by a
`1`-morphism of the original categories fibred in setoids. -/

/- Lemma 4.39.6 (4): every category fibred in sets is in the essential image of fibrewise
components. -/

/- Lemma 4.39.6 (5): homs modulo `2`-isomorphism are the homs of fibrewise-component
presheaves. -/

end CategoryTheory
