/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
import ReasLib.AlgebraicGeometry.Scheme.OverField.Normalization.FiniteType

@[expose] public section

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry

section LocallyAlgebraic

variable {k : Type u} [Field k]
variable (X : SchemeOverField k) [LocallyAlgebraic X]

/- Lemma 33.27.1: let `k` be a field and let `X` be a locally algebraic scheme over `k`. The
normalization morphism `X.left.normalizationTo` is finite and dominant; its source is the
coproduct of normal irreducible locally algebraic normalized components; and it factors through
the reduction as the normalization morphism of the reduction. If `X` is reduced algebraic, the
normalization morphism is birational. If `X` is a variety, its normalization is a variety and the
normalization morphism is finite and birational. -/

end LocallyAlgebraic

section ReducedAlgebraic

variable {k : Type u} [Field k]
variable (X : SchemeOverField k) [Algebraic X] [IsReduced X.left]

end ReducedAlgebraic

section Variety

variable {k : Type u} [Field k]
variable (X : SchemeOverField k) [Variety X]

end Variety

end AlgebraicGeometry
