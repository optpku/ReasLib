/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.FormalDeformation.RimSchlessinger.PseudoPullback
public import stacks_project.Chap90.Remarks_90_5_2_Groupoids

/-!
# 2-fibre products of Rim-Schlessinger categories

The Rim-Schlessinger condition (RS) is stable under 2-fibre products of
categories cofibered in groupoids over `ArtinianLocalAlgCat Λ k`.
-/

@[expose] public section

open CategoryTheory CofiberedCategoryOver.Groupoids
open scoped Bicategory

universe u

variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]

namespace CategoryTheory.Functor

/- Lemma 90.16.12: the two-fibre product of three categories cofibered in groupoids
over `ArtinianLocalAlgCat Λ k` satisfying (RS) again satisfies (RS). -/

end CategoryTheory.Functor
