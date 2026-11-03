/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.UniversallyExact
import StacksCheckRecall

@[expose] public section

open CategoryTheory LinearMap

universe u v

variable {R : Type u} [CommRing R]

/- Lemma 46.8.4 (1): if `L ⟶ M ⟶ N` remains exact after tensoring with every
`R`-module, then the inclusion of the range of `M ⟶ N` into `N` is universally injective. -/

/- Lemma 46.8.4 (2): a complex which remains exact after tensoring with every
`R`-module decomposes degreewise into universally exact short exact sequences
`0 ⟶ cycles i ⟶ C.X i ⟶ cycles (i + 1) ⟶ 0`. -/

