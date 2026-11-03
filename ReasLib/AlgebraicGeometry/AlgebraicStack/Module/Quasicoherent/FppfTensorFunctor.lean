/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.Module.Quasicoherent.FppfTensor
public import Mathlib.CategoryTheory.Products.Basic

/-! # Functoriality of the direct fppf quasi-coherent tensor product -/

@[expose] public section

open AlgebraicGeometry CategoryTheory AlgebraicGeometry.GroupoidsOver
  SheafOfModules.RingedSite

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidsOver.QCoh.Fppf

variable {S : Scheme.{u}} {X : GroupoidsOver S} 

end AlgebraicGeometry.GroupoidsOver.QCoh.Fppf
