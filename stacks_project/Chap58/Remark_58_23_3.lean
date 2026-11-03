/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.PuncturedSpectrum.FiniteEtaleNeighborhood
import StacksCheckRecall

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.PuncturedSpectrum

/- Remark 58.23.3 (1): if `(A, m)` is a complete local Noetherian ring, `f ∈ m`
is nonzero, `A_f` is `(S₂)`, and every irreducible component of `Spec A` has
dimension at least `4`, then restriction
`colim_{U₀ ⊂ U' ⊂ U open} FÉt_{U'} ⟶ FÉt_{U₀}` is an equivalence. -/

/- Remark 58.23.3 (2): the same restriction is an equivalence in particular
when `A` is a normal domain of dimension at least `4`. -/

end AlgebraicGeometry.PuncturedSpectrum
