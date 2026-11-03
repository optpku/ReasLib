/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.Module.Cohomology.IdealComplement

@[expose] public section

open CategoryTheory
open CategoryTheory.DerivedCategory
open CategoryTheory.Limits
open AlgebraicGeometry
open LocalCohomology
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules
namespace IdealComplement

/- Lemma 51.8.2 (1): a coherent module on `Spec A ∖ V(I)` is the restriction of
the tilde module of some finite `A`-module. -/

/- Lemma 51.8.2 (2): a finite extension of `F` yields the five-term exact sequence
from supported cohomology to cohomology on `Spec A ∖ V(I)`. -/

/- Lemma 51.8.2 (3): positive-degree cohomology on `Spec A ∖ V(I)` is the
next supported-cohomology module of a finite extension. -/

/- Lemma 51.8.2 (4): the `p`-th higher direct image of `F` is coherent exactly
when the corresponding cohomology module on `Spec A ∖ V(I)` is finite. -/

/- Lemma 51.8.2 (5): for a finite extension and every `p`, including `p = 0`,
finiteness of cohomology on `Spec A ∖ V(I)` is equivalent to finiteness of the
next supported cohomology. -/

/- Lemma 51.8.2 (6): when degree-zero cohomology is finite, it gives the
canonical finite extension whose tilde module restricts to `F`. -/

/- Lemma 51.8.2 (7): the canonical finite degree-zero extension has vanishing
degree-zero supported cohomology. -/

/- Lemma 51.8.2 (8): the canonical finite degree-zero extension has vanishing
degree-one supported cohomology. -/

end IdealComplement
end AlgebraicGeometry.Scheme.Modules
