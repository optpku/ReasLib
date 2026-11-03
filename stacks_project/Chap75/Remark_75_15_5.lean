/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.Quasicoherent.Pushforward.Conservative
import StacksCheckRecall

/-!
The source assumes quasi-compact, quasi-separated algebraic spaces. The checks below
use the more general morphism-level hypotheses: the source assumptions imply these
by `QuasiCompact.of_isQuasiCompact` and `QuasiSeparated.of_isAbsolutelyQuasiSeparated`.
The equivalences use exactness and adjunction and require no additional object-level
compactness assumptions.
-/

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace CategoryTheory
open CategoryTheory.Limits
open AlgebraicGeometry.AlgebraicSpace.DerivedQCoh

universe u

/- Remark 75.15.5 (1): for a quasi-compact and quasi-separated morphism of algebraic
spaces, derived pushforward reflects zero objects exactly when it reflects
isomorphisms. -/

/- Remark 75.15.5 (2): for a weak generator on the target, derived pushforward reflects
zero objects exactly when its derived pullback is a weak generator. -/

/- Remark 75.15.5 (3): derived pushforward along an affine morphism of algebraic spaces
reflects isomorphisms. -/

/- Remark 75.15.5 (4): derived pushforward along an open immersion of algebraic spaces
reflects isomorphisms. -/

/- Remark 75.15.5 (5): conservativity of derived pushforward is stable under composition. -/

