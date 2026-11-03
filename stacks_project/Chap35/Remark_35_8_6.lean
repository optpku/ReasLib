/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
import ReasLib.AlgebraicGeometry.Scheme.Sites.Module.Restriction

open CategoryTheory
open AlgebraicGeometry

noncomputable section

universe u

/- Remark 35.8.6 (1), standard-big case: the associated module is inverse image from
the small Zariski ringed site. -/

/- Remark 35.8.6 (1), small-étale case: the associated module is inverse image from
the small Zariski ringed site. -/

/- Remark 35.8.6 (2), standard-big case: associated modules commute canonically with
pullback along a morphism between standard big sites. -/

/- Remark 35.8.6 (2), small-étale case: associated modules commute canonically with
pullback along a morphism of small étale sites. -/

section

variable (X Y : Scheme.{u}) (f : X ⟶ Y) (F : Y.Modules)

/- The corresponding small-Zariski pullback comparison is the reflexive isomorphism. -/

end
