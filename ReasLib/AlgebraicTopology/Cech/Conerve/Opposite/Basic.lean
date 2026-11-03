/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicTopology.Cech.Conerve.Coprojection
public import ReasLib.AlgebraicTopology.Cech.Nerve.Projection

@[expose] public section

/-!
# Opposite Čech nerve and Čech conerve components

This module owns the objectwise comparison between the Čech conerve of an arrow and the
unopposed Čech nerve of its opposite.  It records the universal-property maps themselves;
their inverse, naturality, and assembled natural isomorphism live in sibling leaves.
-/

open CategoryTheory
open CategoryTheory.Limits
open Opposite

noncomputable section

universe u v

namespace CategoryTheory.Arrow

variable {C : Type u} [Category.{v} C]
variable {X Y : C} (f : X ⟶ Y)
variable [(Arrow.mk f).HasCechConerve]

namespace cechConerve

namespace opposite

namespace component

end component

end opposite

end cechConerve

end CategoryTheory.Arrow
