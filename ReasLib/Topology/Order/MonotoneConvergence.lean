module

public import Mathlib.Order.Monotone.Defs
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Defs.Filter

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
