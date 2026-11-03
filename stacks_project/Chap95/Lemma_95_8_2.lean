/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Spaces.FiniteType.Small
import StacksCheckRecall

/-!
# Lemma 95.8.2

There exists a full subcategory `Spaces_ft,small ⊂ Spaces_ft` whose inclusion is fully
faithful and essentially surjective, and whose restricted projection is a stack over
`(Sch/S)_fppf`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

noncomputable section

universe u

/- Lemma 95.8.2: there exists a subcategory `Spaces_ft,small ⊂ Spaces_ft` whose inclusion
functor `P.ι : Spaces_ft,small ⟶ Spaces_ft` is fully faithful (the canonical `Full`/`Faithful`
instances) and essentially surjective, and whose restricted projection
`p_ft,small = P.ι ⋙ (stack S).p` turns `Spaces_ft,small` into a stack over `(Sch/S)_fppf`.
Fiberwise `Small.{u}` is the big-site meaning of `ft,small`, since the ambient fibre is
only `EssentiallySmall.{u}`. -/

-- The ambient fibers satisfy the essential-smallness condition of Remark 8.4.9.

