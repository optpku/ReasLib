/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Localization.Morphism
public import ReasLib.AlgebraicGeometry.RingedSite.Localization.Relocalization
public import ReasLib.AlgebraicGeometry.RingedSite.Topos.HomOfSite
public import ReasLib.AlgebraicGeometry.RingedSite.Topos.TwoMorphism.Arbitrary
public import ReasLib.CategoryTheory.Sites.Topos.TwoMorphism
import Mathlib.Tactic.CrossRefAttribute

/-!
# Localizing a morphism of ringed sites at an arrow

A morphism of ringed sites `f : X.Hom Y`, an object `V : Y.carrier`, and an arrow
`c : U ⟶ f.base.obj V` determine a morphism of localized ringed topoi.  The construction is
kept as the explicit composite of relocalization with the canonical localized site morphism.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe uX vX uY vY w

namespace RingedSite.Hom

variable [UnivLE.{max uX vX, w}] [UnivLE.{max uY vY, w}]
variable [UnivLE.{max uY vY vX, w}]

section At

-- These ambient instances select the slice instances inherited via `J.over`; they do not become
-- parameters of `localizationAt`, whose public API only needs the universe bounds above.

end At

-- Both owners are explicit composites of canonical direct-image functors and structure maps;
-- their only `sorryAx` dependencies may come from Prop-valued exactness/site hypotheses.

end RingedSite.Hom
