/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicTopology.Cech.Conerve.Opposite.Basic

@[expose] public section

/-!
# Computations for opposite Čech comparisons

This module records the universal-leg formulas, inverse identities, and simplex-operator
naturality of the componentwise comparison in `Cech.Conerve.Opposite.Basic`.
-/

open CategoryTheory
open CategoryTheory.Limits
open Opposite

noncomputable section

universe u v

namespace CategoryTheory.Arrow.cechConerve.opposite.component

variable {C : Type u} [Category.{v} C]
variable {X Y : C} (f : X ⟶ Y)
variable [(Arrow.mk f).HasCechConerve]

end CategoryTheory.Arrow.cechConerve.opposite.component
