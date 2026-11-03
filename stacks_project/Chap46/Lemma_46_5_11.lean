/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Module.Adequacy.Category
import StacksCheckRecall

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry

universe u

namespace SheafOfModules.Adeq

variable (S : Scheme.{u}) (τ : StandardTopology)

/- Lemma 46.5.11 (1): adequate module sheaves form an abelian category. -/

/- Lemma 46.5.11 (2): the inclusion of adequate module sheaves is exact. -/

/- Lemma 46.5.11 (3): adequacy is closed under short exact extensions. -/

/- Lemma 46.5.11 (4): adequate module sheaves have all small colimits and the inclusion preserves them. -/

/- Lemma 46.5.11 (5): the inclusion preserves all small colimits. -/

end SheafOfModules.Adeq
