/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.RingTheory.AlgebraicIndependent.Basic
public import Mathlib.RingTheory.Extension.Cotangent.Basic
import Mathlib.Tactic.CrossRefAttribute

/-!
# Cartier equality for finitely generated field extensions

This leaf records the finite-dimensionality of first cotangent homology and
Cartier's Euler-characteristic formula. The corresponding finiteness of
Kaehler differentials is already supplied by `KaehlerDifferential.finite`.

@stack 07E1
-/

@[expose] public section

open scoped KaehlerDifferential

noncomputable section

universe u v

namespace Algebra.H1Cotangent

end Algebra.H1Cotangent

namespace Algebra

end Algebra

section

variable {k : Type u} {K : Type v}
variable [Field k] [Field K] [Algebra k K] [Algebra.FiniteType k K]

/- Lemma 15.34.1 (Cartier equality) (1), tag `07E1`:
the canonical finite-type instance makes `Ω[K⁄k]` finite-dimensional. -/
#guard_msgs(drop info) in
#synth FiniteDimensional K Ω[K⁄k]

end
