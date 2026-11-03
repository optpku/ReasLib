/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.ClosedImmersion
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Quasicoherent.ClosedImmersion
import StacksCheckRecall

/-!
# Lemma 67.14.1

For a closed immersion of algebraic spaces, the adjunction unit induces
`F / I F ≅ i_* i^* F`, the counit `i^* i_* G ⟶ G` is an isomorphism, and
quasi-coherent pushforward is exact and fully faithful with essential image
the modules annihilated by the kernel ideal sheaf of `i`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open AlgebraicGeometry.AlgebraicSpace

noncomputable section

universe u

/- Lemma 67.14.1: for a closed immersion, the adjunction unit identifies every
module modulo the defining ideal action with its pullback followed by pushforward. -/

