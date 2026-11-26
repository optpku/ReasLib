module

public import ReasLib.Set.Graph
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Data.EReal.Operations

@[expose] public section

open scoped InnerProductSpace

universe u

namespace ERealFunction

noncomputable section

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The subdifferential of a function with codomain coercing to `EReal` sends
`x` to the set of vectors `u` for which the affine function
`y ↦ ⟪y - x, u⟫ + f x` minorizes `f` everywhere, with function values taken in
`EReal`. This applies directly to both `EReal`-valued and `]-∞,+∞]`-valued
functions. -/
def subdifferential {α : Type*} [CoeTC α EReal] (f : H → α) : SetValuedOperator H H :=
  fun x ↦ {u | ∀ y : H, (⟪y - x, u⟫_ℝ : EReal) + (f x : EReal) ≤ (f y : EReal)}

/-- The function `f` is subdifferentiable at `x` when `x` belongs to the domain of the
subdifferential operator. -/
abbrev SubdifferentiableAt {α : Type*} [CoeTC α EReal] (f : H → α) (x : H) : Prop :=
  x ∈ SetValuedOperator.dom (subdifferential f)

/-- Subdifferentiability at `x` is membership of `x` in the domain of the subdifferential
operator. -/
@[simp] theorem subdifferentiableAt_iff_mem_dom
    {α : Type*} [CoeTC α EReal] (f : H → α) (x : H) :
    SubdifferentiableAt f x ↔ x ∈ SetValuedOperator.dom (subdifferential f) :=
  Iff.rfl

/-- Membership in the subdifferential is exactly the global affine-minorant inequality. -/
@[simp] theorem mem_subdifferential_iff
    {α : Type*} [CoeTC α EReal] (f : H → α) (x u : H) :
    u ∈ subdifferential f x ↔
      ∀ y : H, (⟪y - x, u⟫_ℝ : EReal) + (f x : EReal) ≤ (f y : EReal) :=
  Iff.rfl

end

end ERealFunction
