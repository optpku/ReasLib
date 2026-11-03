/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.CartesianBasedFunctor.Reindex.MapIso.Naturality

/-!
# Coherence of cartesian-functor reindexing comparisons

This module records compatibility with identity and composition of cartesian based functors and
with identity and specified composition of base morphisms.
-/

@[expose] public section

universe u v

namespace CategoryTheory

variable {C : Type u} [Category.{v} C]

universe uS₁ vS₁ uS₂ vS₂ uS₃ vS₃

namespace CartesianBasedFunctor

variable {S₁ : Type uS₁} {S₂ : Type uS₂} [Category.{vS₁} S₁] [Category.{vS₂} S₂]
variable {p₁ : S₁ ⥤ C} {p₂ : S₂ ⥤ C}

/- Proof strategy: forget to the target total category and postcompose with the chosen cartesian
arrows over `g` and `f`. Use `Reindex.mapIso.hom.fac` and the source and target
`Functor.Cleavage.Reindex.specifiedCompIsoApp.hom.fac` laws; both sides reduce to the image under
`F` of the chosen lift over `gf`. -/

/- Proof strategy: postcompose `Reindex.mapIso.specifiedComp.hom F χ₁ χ₂ f g gf hgf x` with
the inverse comparison over `g`, reassociate, and cancel its hom-inverse pair. -/

/- Proof strategy: invert `Reindex.mapIso.specifiedComp.hom F χ₁ χ₂ f g gf hgf x`, then cancel
the source and target composition isomorphisms and the three comparison inverse pairs. -/

end CartesianBasedFunctor

end CategoryTheory
