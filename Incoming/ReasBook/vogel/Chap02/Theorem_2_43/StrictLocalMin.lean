/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import ReasLib.Topology.Order.StrictLocalMin

public section

export ReasLib (IsStrictLocalMin isStrictLocalMin_iff)

open scoped Topology

universe u v

variable {α : Type u} {β : Type v} [TopologicalSpace α] [Preorder β]

/- vogel | Chap02.Theorem_2_43 | ComputationalMethodsInverseProblems_Vogel_2002.Chap02.Theorem_2_43.StrictLocalMin
A function `f` has a strict local minimum at `a` if `a` is a local minimizer and
`f a < f x` eventually holds on the punctured neighborhood `𝓝[≠] a`. -/
#check (_root_.ReasLib.IsStrictLocalMin : (f : α → β) → (a : α) → Prop)

/- A strict local minimizer is, in particular, a local minimizer. -/
#check (_root_.ReasLib.IsStrictLocalMin.isLocalMin :
  ∀ {f : α → β} {a : α}, ReasLib.IsStrictLocalMin f a → IsLocalMin f a)

/- A strict local minimizer satisfies a strict inequality on a punctured neighborhood. -/
#check (_root_.ReasLib.IsStrictLocalMin.eventually_lt :
  ∀ {f : α → β} {a : α}, ReasLib.IsStrictLocalMin f a → ∀ᶠ x in 𝓝[≠] a, f a < f x)

/- The defining specification of `IsStrictLocalMin`. -/
#check (_root_.ReasLib.isStrictLocalMin_iff :
  ∀ (f : α → β) (a : α),
    ReasLib.IsStrictLocalMin f a ↔ IsLocalMin f a ∧ ∀ᶠ x in 𝓝[≠] a, f a < f x)
