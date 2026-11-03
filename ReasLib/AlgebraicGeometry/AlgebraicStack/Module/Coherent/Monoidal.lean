/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.Module.Coherent.Tensor
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Module.Coherent.FiniteLocallyFree
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Module.Quasicoherent.TensorUnit

/-! # Symmetric monoidal coherent modules

Coherent modules on a locally Noetherian algebraic stack inherit the ambient
fppf tensor product and its symmetric monoidal structure.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.ObjectProperty
open AlgebraicGeometry.GroupoidsOver
open scoped MonoidalCategory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicStack.Coh

variable {S : Scheme.{u}}

end AlgebraicGeometry.AlgebraicStack.Coh
