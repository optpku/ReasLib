/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.ExternalTensor.Generation
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory
open CategoryTheory.Limits
open scoped CategoryTheory.ObjectProperty.GeneratedNotation

universe u

/- Lemma 57.9.6: if `k` is a field and `f : X ⟶ Spec (CommRingCat.of k)` is a
quasi-compact separated smooth morphism, then there exist finite locally free
`X.Modules` `E` and `G` such that the diagonal module
`singleFunctor 0 (pushforwardStructureModule (pullback.diagonal f))` lies in
`⟨singleFunctor 0 (externalTensorProduct f f E G)⟩` in
`D((pullback f f).Modules)`. -/

