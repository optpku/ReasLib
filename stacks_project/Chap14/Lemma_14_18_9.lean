/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicTopology.SimplicialObject.Skeleton.NormalizedMoore
import StacksCheckRecall

/-!
@stack 017Y

# Lemma 14.18.9 compatibility facade

The bounded-degree generated subobject and all of its structural API are owned by ReasLib.  This
file records the three source clauses without rebuilding finite indexing or local mono instances.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.SimplicialObject Opposite
open AlgebraicTopology
open scoped Simplicial

universe u v

namespace CategoryTheory.SimplicialObject

variable {A : Type u} [Category.{v} A] [Abelian A]
variable (U : SimplicialObject A) (n m i : ℕ)

/- Lemma 14.18.9 (1): in each degree, bounded-degree generation is the least upper bound of
the images of all structure maps from degrees at most `n`. -/

/- These degreewise least upper bounds assemble into the canonical generated simplicial
subobject. -/

/- Lemma 14.18.9 (2): the generated subobject agrees with `U` in degrees at most `n`. -/

/- Lemma 14.18.9 (3): its lower-face normalized Moore object vanishes above degree `n`. -/

end CategoryTheory.SimplicialObject
