/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.GroupScheme.ClassifyingStack.Abelian
public import ReasLib.AlgebraicGeometry.HomStack.NonAlgebraic
import StacksCheckRecall

/-!
# Non-effective formal objects for a non-algebraic Hom-stack

In the setup of Proposition 110.72.5, the Hom-stack of morphisms from `X` into
the classifying stack of fppf torsors under a constant abelian scheme has a
non-effective formal object, and that classifying stack is separated.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits
open AlgebraicGeometry.GroupoidsOver
open AlgebraicGeometry.Scheme.Hom
open scoped CategoryTheory.MonObj

noncomputable section

universe u

namespace AlgebraicGeometry.HomStack

/- Remark 110.72.6 (1): in the setup of Proposition 110.72.5, the Hom-stack
`homStack X (classifyingTorsors (constantAbelianScheme A0))` has a non-effective
formal object. This is the obstruction contradicting Aoki's Theorem 1.1. -/

/- Remark 110.72.6 (2): the classifying stack
`classifyingTorsors (constantAbelianScheme A0)` is separated, in the sense that
its diagonal is proper. Combined with `not_isAlgebraic`, this contradicts the
Erratum's claim that a Hom-stack `homStack Y Z` is algebraic whenever `Z` is
separated. -/

end AlgebraicGeometry.HomStack
