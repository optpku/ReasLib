/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Projective.CompleteLocal
import StacksCheckRecall

/-!
# Algebraization of dimension ≤ 1 cartesian ladders of algebraic spaces

A cartesian successor ladder of algebraic spaces over the adic spectra of a
complete local Noetherian ring, with proper first stage of dimension at most
one, algebraizes to a projective morphism of schemes.
-/

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

/- Lemma 76.43.5: Let `(A, m, κ)` be a complete local Noetherian ring. Set
`S = Spec(A)` and `S_n = Spec(A ⧸ m^n)`. Given a commutative diagram of algebraic
spaces over `S` with cartesian successor squares `X n ⟶ X (n + 1)` over
`S_n ⟶ S_{n+1}`, if `toSpec 1` is proper and `dimension (X 1) ≤ 1`, then there
exists a projective morphism of schemes `π : W ⟶ S` together with identifications
`X n ≅ W ×_S S_n` compatible with the successor maps. -/

