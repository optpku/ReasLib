/-
Source: https://github.com/ShangtongZhang/rl-theory-in-lean
See LICENSES/LeanRLTheory.LICENSE for the MIT terms.
-/

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, LeanRLTheory, Shangtong Zhang

Portions from LeanRLTheory are copyright (c) 2025 Shangtong Zhang <shangtong.zhang.cs@gmail.com>
and are released under the MIT license as described in LICENSES/LeanRLTheory.LICENSE.
-/

module

public import Mathlib.MeasureTheory.MeasurableSpace.Constructions
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Probability.Kernel.Composition.MapComap

/-!
# Kernels on finite histories

A kernel on states pulls back to histories on the natural times from zero through
`n` by evaluating each history at time `n`.
-/

public section

open MeasureTheory

namespace ProbabilityTheory.Kernel

variable {α : Type*} [MeasurableSpace α]

/-- Pull back a kernel `κ` along evaluation at the last coordinate of a history
indexed by `Finset.Iic n`. -/
@[expose] noncomputable def comap_last (κ : Kernel α α) (n : ℕ) :
    Kernel (Finset.Iic n → α) α :=
  κ.comap (fun h ↦ h ⟨n, Finset.mem_Iic.2 le_rfl⟩) (measurable_pi_apply _)

/-- The row at a history `h` is the measure assigned by `κ` to its time-`n` state. -/
theorem comap_last_apply (κ : Kernel α α) (n : ℕ) (h : Finset.Iic n → α) :
    comap_last κ n h = κ (h ⟨n, Finset.mem_Iic.2 le_rfl⟩) :=
  rfl

end ProbabilityTheory.Kernel
