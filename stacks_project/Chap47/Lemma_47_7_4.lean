/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Module.Injective.FlatLocal
import StacksCheckRecall

@[expose] public section

universe u v w

/- Lemma 47.7.4: Let `f : R →+* S` be a flat local homomorphism of Noetherian local
rings such that the induced map
`R ⧸ IsLocalRing.maximalIdeal R →+* S ⧸ (IsLocalRing.maximalIdeal R).map f` is an
isomorphism. Then any injective hull of the residue field of `R` is isomorphic, as an
`R`-module, to the restriction of scalars of any injective hull of the residue field of
`S`. -/

