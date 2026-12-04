module

public import ReasLib.Data.EReal.Function

@[expose] public section

/-- The real-height hypograph consists of points whose real height is at most the function value. -/
def ERealFunction.realHypograph {α : Type*} (g : α → EReal) : Set (α × ℝ) :=
  {p | (p.2 : EReal) ≤ g p.1}

/-- A pair lies in the real-height hypograph when its height is at most the function value. -/
@[simp] theorem ERealFunction.mem_realHypograph {α : Type*} {g : α → EReal} {p : α × ℝ} :
    p ∈ realHypograph g ↔ (p.2 : EReal) ≤ g p.1 :=
  Iff.rfl

/-- The effective domain of a concave extended-real function consists of points where its
value is strictly greater than negative infinity. -/
def extendedRealEffectiveDomain {α : Type*} (g : α → EReal) : Set α :=
  {x | (⊥ : EReal) < g x}
