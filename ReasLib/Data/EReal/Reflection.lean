module

public import Mathlib.Data.EReal.Basic

@[expose] public section

universe u

namespace ERealFunction

variable {H : Type u} [AddGroup H]

/-- The reflection of an extended-real-valued function is the precomposition `x ↦ f (-x)`. -/
def reverse (f : H → EReal) : H → EReal :=
  fun x ↦ f (-x)

scoped postfix:max "ᵛ" => ERealFunction.reverse

/-- Evaluating the reflection rewrites it as the pointwise formula `f (-x)`. -/
@[simp] theorem reverse_apply (f : H → EReal) (x : H) :
    fᵛ x = f (-x) :=
  rfl

end ERealFunction

namespace Function

variable {H : Type u} [AddGroup H]

/-- The reflection of an `]-∞,+∞]`-valued function is the precomposition `x ↦ f (-x)`. -/
def reverse (f : H → Set.Ioi (⊥ : EReal)) : H → Set.Ioi (⊥ : EReal) :=
  fun x ↦ f (-x)

scoped postfix:max "ᵛ" => Function.reverse

/-- Evaluating the reflection rewrites it as the pointwise formula `f (-x)`. -/
@[simp] theorem reverse_apply (f : H → Set.Ioi (⊥ : EReal)) (x : H) :
    fᵛ x = f (-x) :=
  rfl

end Function
