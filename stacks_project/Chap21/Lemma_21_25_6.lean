/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Pushforward.BoundedCohomology
import StacksCheckRecall

@[expose] public section

/-!
Lemma 21.25.6 (0D6W).  The source's Situation `21.25.5` hypothesis is represented by the
explicit `RingedSite.Hom.BoundedCohomologyBasis f A` owner.  It is part of the public statement,
because it records the target-site covers and the vanishing after pullback; it is not replaced by
the weaker site-only basis from Lemma 21.25.4.
-/

open CategoryTheory

end
