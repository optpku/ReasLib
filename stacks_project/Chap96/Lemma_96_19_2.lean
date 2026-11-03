/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Basic
public import ReasLib.CategoryTheory.Fibered.Groupoids.RelativeCech.Comparison

/-!
# Generalities on relative Čech complexes

A two-commutative square induces an inverse-image comparison of relative Čech
complexes. Horizontal equivalences make it invertible, and two-isomorphic
covering morphisms have canonically isomorphic relative complexes.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Functor FiberedCategoryOver.Groupoids
open scoped Bicategory Simplicial

noncomputable section

universe u

variable {S : Scheme.{u}} {U X : GroupoidsOver S}

section Square

variable {V Y : GroupoidsOver S} {f : U ⟶ X} {g : V ⟶ Y} {h : V ⟶ U} {e : Y ⟶ X}
variable (t : h ≫ f ≅ g ≫ e) (F : X.totalᵒᵖ ⥤ AddCommGrpCat.{u + 1}) (n : ℕ)

/- Lemma 96.19.2 (1): a two-commutative square induces the canonical comparison
of relative Čech complexes. -/

section Equivalences

variable [hh : BasedFunctor.IsEquivalence (toBasedFunctor h)]
variable [he : BasedFunctor.IsEquivalence (toBasedFunctor e)]

/- Lemma 96.19.2 (2): horizontal equivalences make the canonical comparison
an isomorphism. -/

end Equivalences
end Square

section TwoIso

variable {f f' : U ⟶ X} (t : f ≅ f') (F : X.totalᵒᵖ ⥤ AddCommGrpCat.{u + 1}) (n : ℕ)

/- Lemma 96.19.2 (3): two-isomorphic covering morphisms have canonically
isomorphic relative Čech complexes. -/

end TwoIso

end
