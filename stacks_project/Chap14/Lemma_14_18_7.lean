/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicTopology.SimplicialObject.DoldKan.Reflects
import StacksCheckRecall

/-!
@stack 017W

# Lemma 14.18.7 compatibility facade

Mathlib's reflection typeclasses are the categorical owner. ReasLib adds only the lower-face
componentwise bridge used by this source statement; no proof-local faithful or reflection
instances are required.
-/

@[expose] public section

open CategoryTheory Opposite AlgebraicTopology
open scoped Simplicial

universe u v

namespace CategoryTheory.Abelian.DoldKan.N.lowerFace

variable {A : Type u} [Category.{v} A] [Abelian A]
variable {U V : SimplicialObject A} (f : U ⟶ V)

/- Lemma 14.18.7 (1): normalization reflects degreewise monomorphisms. -/

/- Lemma 14.18.7 (2): normalization reflects degreewise epimorphisms. -/

/- Lemma 14.18.7 (3): normalization reflects degreewise isomorphisms. -/

end CategoryTheory.Abelian.DoldKan.N.lowerFace
