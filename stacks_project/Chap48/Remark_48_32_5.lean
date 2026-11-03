/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import stacks_project.Chap48.Remark_48_32_5_Flattening
import StacksCheckRecall

open CategoryTheory Opposite
open scoped CategoryTheory

universe u v

/- Remark 48.32.5: after choosing sequential presentations `M k` for the objects `Rg_! Mₖ`
and sequential representatives for their transition morphisms, `diagonalPro M r` models
`Rg_! Rf_! K`. Its realized Hom functor is naturally identified, componentwise bijectively,
with the iterated colimit of the stagewise Hom functors. This characterization determines its
pro-isomorphism class; functoriality in `K` is deferred to the next lemma.
-/

