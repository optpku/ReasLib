/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.BasedCategory.Factorization
public import ReasLib.CategoryTheory.Fibered.Groupoids.Hom
public import ReasLib.CategoryTheory.Fibered.InGroupoids.PseudoPullback
public import ReasLib.CategoryTheory.Fibered.TwoFibreProduct.FullSubbicategory.Graph
import Mathlib.Tactic.CrossRefAttribute

/-!
# Comparison of groupoid-fibration factorizations

This module supplies the fixed-target comparison API for factorizations through functors fibred
in groupoids. Morphisms in `Cat/Y` are represented as based functors between
`BasedCategory.ofFunctor` objects; their underlying morphisms in `Cat/C` are obtained by a
separate forgetful bridge.
-/

@[expose] public section

universe u v uX uX' uX'' uY

namespace CategoryTheory

namespace BasedCategory.FactorizationOverTarget

variable {C : Type u} [Category.{v} C]
variable {X : BasedCategory.{v, uX} C}
variable {X' : BasedCategory.{v, uX'} C}
variable {X'' : BasedCategory.{v, uX''} C}
variable {Y : BasedCategory.{v, uY} C}
variable {F : X ⥤ᵇ Y} {a : X ⥤ᵇ X'} {b : X ⥤ᵇ X''}
variable {f : X' ⥤ᵇ Y} {g : X'' ⥤ᵇ Y}

/- Proof strategy: compare both factorizations with the identity pseudo-pullback factorization.
The comparison functors are equivalences because this can be checked fiberwise; compose one with
a quasi-inverse of the other and paste the source comparison isomorphisms. -/

/- Proof strategy: apply `existsComparison` to the identity triangle
isomorphisms. Strict commutativity makes the resulting comparison vertical over `Y`. -/

/- Proof strategy: unpack `existsStrictComparison`, retain its comparison over
`Y`, and forget that comparison along `Y.p` to obtain the displayed comparison over `C`. -/

end BasedCategory.FactorizationOverTarget

namespace FiberedCategoryOver.Groupoids.Factorization

open scoped Bicategory

variable {C : Type u} [Category.{v} C]
variable {X X' X'' Y :
  FiberedCategoryOver.Groupoids.{u, v, max uX (max u v), v} C}
variable {F : X ⟶ Y} {f : X' ⟶ Y} {g : X'' ⟶ Y}

/- Proof strategy: take the three canonical identity-leg pseudo-pullback witnesses described
above. `TwoFibreProduct.graph.snd F` gives strict commutativity, while the raw
`BasedCategory.PseudoPullback.Snd.inGroupoids` instance gives the target-leg property. -/

/- Proof strategy: apply the heterogeneous factorization comparison to the underlying based
functors, then upgrade its same-universe comparison over `Y.total` with
`BasedFunctor.isEquivalence_iff_exists_equivalence`. -/

/- Proof strategy: specialize `existsComparison` to the identity triangle
isomorphisms and retain the resulting forward morphism in `Cat/Y`. -/

end FiberedCategoryOver.Groupoids.Factorization

end CategoryTheory
