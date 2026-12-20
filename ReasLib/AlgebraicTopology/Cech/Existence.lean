/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.AlgebraicTopology.CechNerve
public import Mathlib.CategoryTheory.Limits.Opposites
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.Arrow.Opposite
public import ReasLib.CategoryTheory.Limits.WidePullback.Finite

/-!
# Existence conditions for Cech nerves and conerves

This file names the arrow-specific families of wide limits and colimits required by mathlib's
Cech constructions. The conditions are reducible propositions: they do not choose new limit
data and unfold directly to the instances expected by `Arrow.cechNerve` and
`Arrow.cechConerve`.
-/

@[expose] public section

open CategoryTheory.Limits

noncomputable section

universe u v

namespace CategoryTheory.Arrow

variable {C : Type u} [Category.{v} C]

/-- The wide pullbacks required to form every degree of the Cech nerve of `f`. -/
@[stacks 016E "Cech-nerve existence condition"]
abbrev HasCechNerve (f : Arrow C) : Prop :=
  ∀ n : ℕ, HasWidePullback.{0} f.right
    (fun _ : Fin (n + 1) ↦ f.left) (fun _ ↦ f.hom)

/-- The wide pushouts required to form every degree of the Cech conerve of `f`. -/
@[stacks 016N "Cech-conerve existence condition"]
abbrev HasCechConerve (f : Arrow C) : Prop :=
  ∀ n : ℕ, HasWidePushout.{0} f.left
    (fun _ : Fin (n + 1) ↦ f.right) (fun _ ↦ f.hom)

namespace HasCechNerve

variable {X Y : C}

/-- Pullbacks construct every finite wide pullback occurring in the Cech nerve of an arrow. -/
@[stacks 018I "Cech-nerve existence from pullbacks"]
instance ofPullbacks (f : Arrow C) [HasPullbacks C] : f.HasCechNerve :=
  fun n ↦
    (HasPullbacks.widePullbackShape (C := C) (J := Fin (n + 1))).has_limit
      (WidePullbackShape.wideCospan f.right
        (fun _ : Fin (n + 1) ↦ f.left) (fun _ ↦ f.hom))

end HasCechNerve

namespace HasCechConerve

variable {X Y : C}

/-- Pushouts construct every finite wide pushout occurring in the Cech conerve of an arrow. -/
@[stacks 016N "Cech-conerve existence from pushouts"]
instance ofPushouts (f : Arrow C) [HasPushouts C] : f.HasCechConerve :=
  fun n ↦
    (HasPushouts.widePushoutShape (C := C) (J := Fin (n + 1))).has_colimit
      (WidePushoutShape.wideSpan f.left
        (fun _ : Fin (n + 1) ↦ f.right) (fun _ ↦ f.hom))

end HasCechConerve

end CategoryTheory.Arrow
