/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Completion.FormalFunctions
import StacksCheckRecall

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.ModuleDerived.DerivedCompletion

universe u

/- Lemma 52.7.3 (1): for a Noetherian ring `A`, a Noetherian scheme `X` over
`Spec A`, and a coherent module `F` with finite cohomology in every degree,
the `I`-adic completion of cohomology fits into the Milnor short exact sequence
with the positive quotient cohomology tower. -/

/- Lemma 52.7.3 (2): under the same Noetherian, coherence, and finite-cohomology
hypotheses, if `f` is proper then the first derived limit of the positive
quotient cohomology tower vanishes in every degree. -/

