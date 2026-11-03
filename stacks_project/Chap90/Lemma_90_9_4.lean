/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.FormalDeformation.SmoothCategory.Versal

/-!
# Unobstructed predeformation categories and versal bases

Source bridge for the versal-base unobstructedness criteria.
-/

@[expose] public section

open CategoryTheory IsLocalRing ArtinianLocalAlgCat CompleteLocalAlgCat

universe u

variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]
variable {F : Type (u + 1)} [Category.{u + 1} F]

namespace CategoryTheory.Functor

/- Lemma 90.9.4 -/

end CategoryTheory.Functor
