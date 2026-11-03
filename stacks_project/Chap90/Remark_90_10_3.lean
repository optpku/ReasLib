/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.FormalDeformation.Schlessinger.Types

/-!
# Schlessinger's conditions (H1) and (H2)

When a category cofibered in groupoids over `ArtinianLocalAlgCat Λ k` is cofibered in sets,
the categorical conditions (S1) and (S2) are equivalent to Schlessinger's (H1) and (H2).
-/

@[expose] public section

open CategoryTheory ArtinianLocalAlgCat

universe u v

variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]

namespace CategoryTheory.Functor

/- Remark 90.10.3 (1) -/

/- Remark 90.10.3 (2) -/

/- Remark 90.10.3 (3) -/

end CategoryTheory.Functor
