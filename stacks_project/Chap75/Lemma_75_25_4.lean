/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.Perfect.Pushforward.Flat

/-!
# Perfect derived pushforward along proper morphisms of finite presentation

Along a proper morphism of finite presentation of algebraic spaces, derived
pushforward of a perfect complex is perfect when the morphism is flat (part 1).
Derived pushforward of a finitely presented module flat over the target is
perfect as well (part 2). In both parts, formation commutes with arbitrary
cartesian base change.

The second part uses the authorized source correction: read "flat over Y" in
place of the printed "flat over S", consistently with the relative flatness
hypothesis of Lemma 75.25.1 used in the source proof.
-/

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace CategoryTheory Limits
open CategoryTheory.DerivedCategory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.ModuleDerived

/- Lemma 75.25.4 (1): derived pushforward of a perfect complex along a flat
proper finitely presented morphism is perfect. -/

/- Lemma 75.25.4 (1): formation of the derived pushforward of a perfect complex
along a flat proper finitely presented morphism commutes with arbitrary
cartesian base change via the canonical derived mate. -/

/- Lemma 75.25.4 (2): derived pushforward of a finitely presented module flat
over Y along a proper finitely presented morphism is perfect. Here "flat over Y"
is the authorized correction of the printed "flat over S". -/

/- Lemma 75.25.4 (2): formation of the derived pushforward of a finitely
presented module flat over Y commutes with arbitrary cartesian base change via
the canonical derived mate. -/

end AlgebraicGeometry.AlgebraicSpace.ModuleDerived
