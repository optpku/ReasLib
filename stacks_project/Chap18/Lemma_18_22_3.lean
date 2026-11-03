/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Topos.Localization
public import ReasLib.AlgebraicGeometry.RingedSite.Topos.TwoMorphism.Square
import StacksCheckRecall

/-!
# Lemma 18.22.3

Compatibility facade for a localized morphism defined by a map `F ⟶ f⁻¹G` and for its
functorial base-change square.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open scoped MorphismOfTopoiIn

noncomputable section

universe uX vX uY vY w uA vA uB vB uC vC uD vD

namespace RingedSite.Hom

variable [UnivLE.{max uX vX, w}] [UnivLE.{max uY vX, w}]

/- Lemma 18.22.3 (2) (04J8): commutativity at the ringed-topos level is represented by a
chosen invertible `2`-cell, rather than only by a proposition that one exists. -/

/- Lemma 18.22.3 (1) (04J8): the inverse image of the morphism defined by
`s : F ⟶ f⁻¹G` is localized inverse image followed by pullback along `s`. -/

/- Lemma 18.22.3 (1) (04J8): the corresponding inverse-image-form map on forgotten structure
sheaves. -/

/- Lemma 18.22.3 (2) (04J8): a commuting square of localization parameters induces the
canonical base-change isomorphism of inverse-image functors. -/

/- Lemma 18.22.3 (2) (04J8): the base-change comparison respects the localized structure maps. -/

end RingedSite.Hom
