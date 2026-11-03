/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ProjectiveSpace.Regularity.Multiplication
import StacksCheckRecall

@[expose] public section

noncomputable section

universe u

/- Lemma 33.35.11: Let `k` be a field, `n : ℕ`, and `ℱ` a coherent sheaf on
`AlgebraicGeometry.ProjectiveSpace.scheme k n`. If `ℱ` is `m`-regular, then the canonical
multiplication map
`H⁰(ℱ(m)) ⊗[k] H⁰(𝒪(1)) → H⁰(ℱ(m + 1))`
is surjective. -/

