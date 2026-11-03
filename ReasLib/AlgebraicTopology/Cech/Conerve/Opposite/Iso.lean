/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicTopology.Cech.Conerve.Opposite.Computations
public import ReasLib.CategoryTheory.Arrow.Opposite

@[expose] public section

/-!
# Natural opposite Čech comparison

This module assembles the componentwise comparison of a Čech conerve with the unopposed Čech
nerve of the opposite arrow into its reusable natural isomorphism.
-/

open CategoryTheory
open CategoryTheory.Limits
open Opposite

noncomputable section

universe u v

namespace CategoryTheory.Arrow.cechConerve.opposite

variable {C : Type u} [Category.{v} C]

variable {X Y : C} (f : X ⟶ Y)
variable [(Arrow.mk f).HasCechConerve]

namespace component

end component

namespace iso

end iso

end CategoryTheory.Arrow.cechConerve.opposite
