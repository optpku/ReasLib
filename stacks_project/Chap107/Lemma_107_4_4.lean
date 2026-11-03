/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.FormalBranches.Multiplicity

import StacksCheckRecall

open CategoryTheory AlgebraicGeometry TopologicalSpace IsLocalRing
open scoped Bicategory

universe u

/- Lemma 107.4.4: Let `X` be an algebraic stack locally of finite type over a
locally Noetherian scheme `S`. Let `x0` be a finite-type field-valued point of
`X` with image `s ∈ S`. If `S.presheaf.stalk s` is a G-ring, then the map
`toComponent` of Lemma 107.4.2 preserves multiplicities: the multiplicity of a
formal branch equals the multiplicity of its image irreducible component of
`|X|`. -/

