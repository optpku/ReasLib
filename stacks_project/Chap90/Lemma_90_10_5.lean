/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Discrete.Basic
public import Mathlib.Combinatorics.Quiver.Basic
public import ReasLib.AlgebraicGeometry.FormalDeformation.Schlessinger.Associated
import StacksCheckRecall

/-!
# Transfer of Schlessinger's conditions to the associated functor

If a category cofibered in groupoids over `ArtinianLocalAlgCat Λ k` satisfies (S1), then so
does the associated functor of isomorphism classes. The same holds for (S2) under an extra
hypothesis on the fibre over `k` or on automorphisms along `k[ε] ⟶ k`.
-/

@[expose] public section

open CategoryTheory ArtinianLocalAlgCat

universe u v w

variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]
variable {F : Type v} [Category.{w} F]

namespace CategoryTheory.Functor

/- Lemma 90.10.5 (1): if a category cofibered in groupoids over `ArtinianLocalAlgCat Λ k`
satisfies (S1), then so does the associated functor of isomorphism classes. -/

/- Lemma 90.10.5 (2): if a category cofibered in groupoids over `ArtinianLocalAlgCat Λ k`
satisfies (S2), then so does the associated functor of isomorphism classes, provided `p` is a
predeformation category, the fibre over `k` is a set or a setoid, or Aut pushforward along every
lift of `k[ε] ⟶ k` is surjective. -/

end CategoryTheory.Functor
