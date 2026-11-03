/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import stacks_project.Chap65.Definition_65_6_3_Hom
public import stacks_project.Chap65.Lemma_65_6_2_OfOver
public import ReasLib.AlgebraicGeometry.FormalSpectrum.AlgebraicSpaceComparison

/-!
# Comparison from Spec to Spf for algebraic-space targets

Precomposition with `spfToSpec` yields the natural map
`Mor_S(Spec(R), X) → Mor_S(Spf(R), X)` when `X` is an algebraic space over `S`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.AffineFormalAlgebraicSpace

end AlgebraicGeometry.AffineFormalAlgebraicSpace
