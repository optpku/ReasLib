/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.CohomologyIn
import StacksCheckRecall

@[expose] public section

/-!
Lemma 21.28.7 (0D7W) is the local bounded-cohomology-basis refinement of Lemma 21.28.6.  The
pullback-specific basis is the explicit `RingedSite.Hom.PullbackBasis` datum; it is not replaced by
the site-only basis.  The reusable unit/counit criteria and the equivalence root are owned by
`RingedSite.Hom.moduleDerivedCohomologyIn`.
-/

open CategoryTheory
open CategoryTheory.ObjectProperty

namespace RingedSite.Hom.moduleDerivedCohomologyIn

end RingedSite.Hom.moduleDerivedCohomologyIn

end
