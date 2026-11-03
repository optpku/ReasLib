/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.PreRelation.OrbitSpace
public import stacks_project.Chap83.Definition_83_4_1_Invariant

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicSpace Limits

universe u

namespace AlgebraicGeometry.AlgebraicSpace.PreRelation

/- Lemma 83.5.19: let `B ⟶ S` as in Section 83.2, and let `j : R ⟶ U ×_B U` be a
set-theoretic pre-equivalence relation. A morphism `φ : U ⟶ X` is an orbit space for
`R` if and only if `φ` is `R`-invariant (`P.t ≫ φ = P.s ≫ φ`), the induced morphism
`(t, s) : R ⟶ U ×_X U` given by `P.induced hφ : P.left ⟶ pullback φ φ` is surjective,
and `φ` is surjective. This characterization applies for example if `j` is a
pre-equivalence relation, or comes from a groupoid in algebraic spaces over `B`, or
comes from the action of a group algebraic space over `B` on `U`. -/

end AlgebraicGeometry.AlgebraicSpace.PreRelation
