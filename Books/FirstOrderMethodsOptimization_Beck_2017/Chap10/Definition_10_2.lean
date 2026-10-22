module

public import Mathlib.Algebra.Notation.Pi.Defs
public import Mathlib.Order.Filter.Extr

-- Declarations for this item will be appended below by the statement pipeline.

@[expose] public section

universe u v

section

variable {E : Type u} {α : Type v} [Add α]

/- The textbook introduces the composite optimization model through its objective
`F(x) = f(x) + g(x)`. Mathlib owns the canonical pointwise addition on `E → α`;
the names below are source compatibility bridges to that operation. -/

/-- Definition 10.2: the composite model objective is the pointwise sum `F(x) = f(x) + g(x)`
whose minimization over `E` is the composite optimization problem. -/
public abbrev composite_model_objective (f g : E → α) : E → α := f + g

/- Definition 10.2: the composite objective evaluates by canonical pointwise addition. -/
#check (Pi.add_apply : ∀ (f g : E → α) (x : E),
  composite_model_objective f g x = f x + g x)

-- Proof sketch: `composite_model_objective` is definitionally the canonical pointwise sum `f + g`.
/-- The source-facing Chapter 10 objective is exactly the canonical pointwise sum `f + g`. -/
public theorem composite_model_objective_eq_add (f g : E → α) :
    composite_model_objective f g = f + g := rfl

-- Mathlib's pointwise-addition evaluation theorem proves the source compatibility bridge.
/-- Evaluating the composite model objective at `x` gives the sum `f x + g x`. -/
@[simp] public theorem composite_model_objective_apply (f g : E → α) (x : E) :
    composite_model_objective f g x = f x + g x := Pi.add_apply f g x

end

section

variable {E : Type u} {α : Type v} [Add α] [Preorder α]

-- Proof sketch: `composite_model_objective f g` is definitionally the canonical pointwise sum
-- `f + g`.
/-- On any domain `s`, minimizing the composite model objective is exactly minimizing the
canonical pointwise sum `f + g` on `s`; the textbook `Set.univ` case is the specialization
`s = Set.univ`. -/
public theorem isMinOn_composite_model_objective_iff
    {f g : E → α} {s : Set E} {x : E} :
    IsMinOn (composite_model_objective f g) s x ↔
      IsMinOn (f + g) s x := Iff.rfl

end

end
