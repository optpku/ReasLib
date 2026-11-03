/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DifferentialGradedModule.DerivedMorita.Tensor
import StacksCheckRecall

@[expose] public section

universe u v

open CategoryTheory CategoryTheory.Limits

variable {R : Type u} [CommRing R]
variable {A B : CochainDGAlgebra.{u, v} R}

/- Lemma 22.37.2 (09S7): the derived tensor functor associated to a DG bimodule is an
`R`-linear triangulated equivalence under the compactness, generation, and canonical
self-extension hypotheses. -/

