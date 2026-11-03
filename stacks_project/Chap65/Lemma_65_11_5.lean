/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.EtaleAtlas
import StacksCheckRecall

/-!
# Representable morphisms from étale atlas pullbacks

A map of fppf sheaves into an algebraic space that becomes representable with property `P`
after pullback along a surjective étale atlas is itself representable with property `P`,
provided `P` is stable under base change, fppf-local on the target, and satisfies fppf
descent. The source sheaf is then an algebraic space.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits MorphismProperty

universe u

/- Lemma 65.11.5: let `S` be a scheme, let `a : G ⟶ F.functorOfPoints` be a
transformation of presheaves on `(Sch/S)_fppf`, and let `P` be a property of morphisms
of schemes that is stable under base change, fppf local on the target, and satisfies
descent for fppf coverings in the sense of `P.SatisfiesDescent DescentTopology.fppf`.
Assume `G` is an fppf sheaf, `F` is an algebraic space, and there is a scheme `U` over
`S` with a surjective étale morphism `q : yoneda.obj U ⟶ F.functorOfPoints` such that
the fibre product `V = G ×_F U` is representable and `V ⟶ U` has property `P`. Then
`a` is representable and has property `P`; `G` is an algebraic space via
`AlgebraicSpace.ofRelativelyRepresentable` applied to the representability conclusion. -/

