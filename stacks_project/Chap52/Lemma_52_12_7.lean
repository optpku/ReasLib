/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.CoherentFormalModule.Completion.LocalCohomology
import StacksCheckRecall

@[expose] public section

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules
namespace IdealComplement

open CoherentCompletion

/- Lemma 52.12.7: let `U = Spec A ∖ V(𝔞)`. If `f ∈ 𝔞`, `M` is finite,
`A` is `(f)`-adically complete, and powers of `f` annihilate both `H¹_𝔞(M)` and
`H²_𝔞(M)`, then the canonical map from the sections of `(AlgebraicGeometry.tilde M)|_U`
to the inverse limit of its positive `f`-power quotient sections is an isomorphism.
The positive system indexes the quotient by `f ^ (n + 1)` at stage `n`. -/

end IdealComplement
end AlgebraicGeometry.Scheme.Modules
