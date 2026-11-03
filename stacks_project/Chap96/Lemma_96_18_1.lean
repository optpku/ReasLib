/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Basic
public import ReasLib.CategoryTheory.Fibered.Groupoids.Cech.Comparison

/-!
# Generalities on Čech complexes of categories fibred in groupoids

A 2-commutative square of categories fibred in groupoids over `(Sch/S)_fppf`
induces a morphism of Čech complexes, which is an isomorphism when the
horizontal arrows are equivalences; 2-isomorphic 1-morphisms have isomorphic
Čech complexes.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Functor FiberedCategoryOver.Groupoids
open scoped Bicategory Simplicial

noncomputable section

universe u

variable {S : Scheme.{u}} {U X : GroupoidsOver S}

variable {V Y : GroupoidsOver S}
variable {f : U ⟶ X} {g : V ⟶ Y} {h : V ⟶ U} {e : Y ⟶ X}

/- Lemma 96.18.1 (1): a two-commutative square induces the canonical morphism
of Čech complexes for an abelian presheaf. -/

/- The degreewise map is pullback along the explicit covering-simplex comparison. -/

/- Lemma 96.18.1 (2): equivalences on the horizontal arrows make the canonical
comparison an isomorphism. -/

/- Lemma 96.18.1 (3): two-isomorphic morphisms have canonically isomorphic
Čech complexes. -/

/- The forward component is the pullback along the two-isomorphism reindexing. -/

end
