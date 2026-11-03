/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Coherent.FunctorExtension
import StacksCheckRecall

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry

universe u w

/- Lemma 56.7.1 (1): a functor between coherent modules on Noetherian schemes extends
to quasicoherent modules, preserves filtered colimits, and is unique up to the unique natural
isomorphism compatible with its restriction to coherent modules. -/

/- Lemma 56.7.1 (2): the filtered-colimit-preserving extension of an additive functor on
coherent modules preserves arbitrary direct sums. -/

/- Lemma 56.7.1 (3): the filtered-colimit-preserving extension of an exact functor on
coherent modules is exact. -/

/- Lemma 56.7.1 (4): the filtered-colimit-preserving extension of a left exact functor on
coherent modules is left exact. -/

/- Lemma 56.7.1 (5): the filtered-colimit-preserving extension of a right exact functor on
coherent modules is right exact. -/

