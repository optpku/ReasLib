/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidsOver.Module.CommFppf
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Etale.Module
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Tensor
public import Mathlib.CategoryTheory.Monoidal.Braided.Transport

/-! # Coefficient transport and sheafification on the fppf and étale sites -/

@[expose] public section

open AlgebraicGeometry CategoryTheory SheafOfModules.RingedSite PresheafOfModules

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidsOver

variable {S : Scheme.{u}}

variable {X : GroupoidsOver S}

end AlgebraicGeometry.GroupoidsOver
