/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Endofunctor.ComonadResolution.Augmentation
import StacksCheckRecall

@[expose] public section

/-!
@stack 0G5N

# Lemma 14.33.2

The reusable construction is owned by
`ReasLib.CategoryTheory.Endofunctor.ComonadResolution`. The canonical interface is Mathlib's
`CategoryTheory.Comonad`; the raw bridge remains available for consumers that start from
unbundled counit and comultiplication data.
-/

open Opposite
open CategoryTheory
open CategoryTheory.SimplicialObject
open scoped CategoryTheory.IteratedEndofunctor Simplicial

universe v u

namespace CategoryTheory

variable {C : Type u} [Category.{v} C]
variable {Y : C ⥤ C} (d : Y ⟶ 𝟭 C) (s : Y ⟶ Y ⋙ Y)
variable
  (hσδ₀ : IteratedEndofunctor.degeneracy s 0 0 ≫
    IteratedEndofunctor.face d 0 0 = 𝟙 Y)
  (hσδ₁ : IteratedEndofunctor.degeneracy s 0 0 ≫
    IteratedEndofunctor.face d 0 1 = 𝟙 Y)
  (hσσ : IteratedEndofunctor.degeneracy s 0 0 ≫
      IteratedEndofunctor.degeneracy s 1 0 =
    IteratedEndofunctor.degeneracy s 0 0 ≫
      IteratedEndofunctor.degeneracy s 1 1)

/- Lemma 14.33.2 (1): the raw counit/comultiplication presentation determines the source
simplicial resolution. -/

/- Canonical owner: the same construction after bundling the coherence data as a `Comonad`. -/

/- The source's counit-like and comultiplication-like maps are bundled once, then all downstream
results use the canonical comonad API rather than repeatedly carrying three coherence proofs. -/

/- Raw five-argument realization checks are compatibility bridges, not the reusable owner. -/

/- Lemma 14.33.2 (2): the source counit-like map gives the augmentation. -/

/- Canonical owner after bundling the source data as a `Comonad`. -/

end CategoryTheory
