/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.CohomologyBaseChange.InternalHomPushforward

/-! # Internal-Hom pushforward base change for relatively flat complexes -/

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace CategoryTheory Limits
open CategoryTheory.DerivedCategory CategoryTheory.MonoidalCategory
open CategoryTheory.MonoidalClosed ComplexShape

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.DerivedQCoh

variable {S : Scheme.{u}} {X' X Y' Y : AlgebraicSpace S}

/- Lemma 75.21.5 (1): internal-Hom pushforward base change for
a perfect derived module and a bounded-above relatively flat complex. -/

/- Lemma 75.21.5 (2): internal-Hom pushforward base change for
a pseudo-coherent derived module and a bounded relatively flat complex. -/

end AlgebraicGeometry.AlgebraicSpace.DerivedQCoh
