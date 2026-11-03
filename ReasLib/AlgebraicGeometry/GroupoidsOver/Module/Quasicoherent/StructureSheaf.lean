/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSiteTensorUnit
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Module.Quasicoherent.Pullback
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Module.Quasicoherent.FppfTensor
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Module.Monoidal

/-! # Quasi-coherent structure modules and their multiplication -/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.ObjectProperty
open CategoryTheory.MonoidalCategory SheafOfModules.RingedSite
open scoped Bicategory

noncomputable section

-- The public module map uses private scalar and naturality proofs.
set_option backward.privateInPublic true
universe u

namespace AlgebraicGeometry.GroupoidsOver.QCoh

variable {S : Scheme.{u}}

end AlgebraicGeometry.GroupoidsOver.QCoh

