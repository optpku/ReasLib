/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.ExternalTensor.DiagonalResolution
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory
open CategoryTheory.Limits

universe u

/- Lemma 57.9.3: for a Noetherian commutative ring `R` and a separated finite-type
morphism `f : X ⟶ Spec (CommRingCat.of R)` with the resolution property, the diagonal
module has a quasi-isomorphic chain-complex resolution whose terms are external tensor
products of finite locally free `X.Modules`. -/

