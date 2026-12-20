/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Order.Monotone.Defs
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Defs.Filter

/-!
# Monotone pointwise convergence

A family of functions on a common domain increases or decreases pointwise to a limit if,
at each point, its values are monotone or antitone in the index and converge along
`atTop` to the value of the limit function. The `PointwiseMonotoneConvergence` scope
provides the notation `F ↑ f` and `F ↓ f` for these two properties.
-/

public section

open Filter

universe u v w

variable {ι : Type u} {Ω : Type v} {α : Type w}
variable [Preorder ι] [Preorder α] [TopologicalSpace α]

namespace Function

/-- A family of functions `F` increases pointwise to `f` if at every point `ω` the values
`F i ω` are monotone in `i` and converge to `f ω` along `atTop`. -/
@[expose] def MonotoneConvergesPointwise (F : ι → Ω → α) (f : Ω → α) : Prop :=
  (∀ ω, Monotone (fun i ↦ F i ω)) ∧
    (∀ ω, Tendsto (fun i ↦ F i ω) atTop (nhds (f ω)))

/-- A family that increases pointwise to `f` is monotone in the index at each point. -/
theorem MonotoneConvergesPointwise.mono {F : ι → Ω → α} {f : Ω → α}
    (h : MonotoneConvergesPointwise F f) (ω : Ω) : Monotone (fun i ↦ F i ω) :=
  h.1 ω

/-- A family that increases pointwise to `f` converges at each point `ω` to `f ω` along `atTop`. -/
theorem MonotoneConvergesPointwise.tendsto {F : ι → Ω → α} {f : Ω → α}
    (h : MonotoneConvergesPointwise F f) (ω : Ω) :
    Tendsto (fun i ↦ F i ω) atTop (nhds (f ω)) :=
  h.2 ω

/-- A family of functions `F` decreases pointwise to `f` if at every point `ω` the values
`F i ω` are antitone in `i` and converge to `f ω` along `atTop`. -/
@[expose] def AntitoneConvergesPointwise (F : ι → Ω → α) (f : Ω → α) : Prop :=
  (∀ ω, Antitone (fun i ↦ F i ω)) ∧
    (∀ ω, Tendsto (fun i ↦ F i ω) atTop (nhds (f ω)))

/-- A family that decreases pointwise to `f` is antitone in the index at each point. -/
theorem AntitoneConvergesPointwise.antitone {F : ι → Ω → α} {f : Ω → α}
    (h : AntitoneConvergesPointwise F f) (ω : Ω) : Antitone (fun i ↦ F i ω) :=
  h.1 ω

/-- A family that decreases pointwise to `f` converges at each point `ω` to `f ω` along `atTop`. -/
theorem AntitoneConvergesPointwise.tendsto {F : ι → Ω → α} {f : Ω → α}
    (h : AntitoneConvergesPointwise F f) (ω : Ω) :
    Tendsto (fun i ↦ F i ω) atTop (nhds (f ω)) :=
  h.2 ω

end Function

namespace PointwiseMonotoneConvergence

scoped infixl:50 " ↑ " => Function.MonotoneConvergesPointwise
scoped infixl:50 " ↓ " => Function.AntitoneConvergesPointwise

end PointwiseMonotoneConvergence
