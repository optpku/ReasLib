/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.CompletionAlong.FormalModification
import StacksCheckRecall

/-!
# Formal modifications from completed proper morphisms

In the Section 88.23 completion-functor setup, a proper morphism of algebraic
spaces that is an isomorphism off a closed subset induces a formal modification
of formal completions.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open TopologicalSpace

noncomputable section

universe u

/- Lemma 88.24.3: in the Section 88.23 setup, with `U` the open complement of
the closed subset `T ⊆ Points X`, `T'` the closed preimage of `T` along `f`,
and `U'` the inverse image of `U`, if `X` is locally Noetherian, `f` is proper,
and the comparison `openInverseImageTo f (OpenSubspace.ofOpensι T.compl)` is an
isomorphism, then `completionAlong.map f T` is a formal modification. -/

