/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicTopology.SimplicialObject.Skeleton.Generated.Abelian
import StacksCheckRecall

/-!
@stack 018U

# Lemma 14.21.10 compatibility facade

ReasLib owns the image identification, its monomorphic subobject form, and the canonical
isomorphisms identifying the simplicial skeleton with bounded-degree generation.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.SimplicialObject

universe u v

namespace CategoryTheory.SimplicialObject.Skeleton

variable {A : Type u} [Category.{v} A] [Abelian A]
variable (n : ℕ) (U : SimplicialObject A)

/- Lemma 14.21.10 (1): the image of the skeleton counit is the generated subobject. -/

/- Lemma 14.21.10 (2): the resulting canonical subobject identification. -/

end CategoryTheory.SimplicialObject.Skeleton
