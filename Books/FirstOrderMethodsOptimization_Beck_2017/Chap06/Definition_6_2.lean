module
public import ReasLib.Optimization.Proximal.Operators.SoftThresholding
public import Mathlib.Analysis.Normed.Lp.PiLp

@[expose] public section

noncomputable section

open SignType

/-- Textbook notation for the soft thresholding operator. -/
notation "𝒯[" l "]" => soft_thresholding l

section

variable {α : Type*} [Ring α] [LinearOrder α]

#check (soft_thresholding : α → α → α)

/- Definition 6.2: the soft thresholding function is given by its positive-part/sign formula. -/
#check (soft_thresholding_apply :
  ∀ (lam y : α), 𝒯[lam] y = (|y| - lam)⁺ * sign y)

end

section

variable {α : Type*} [Ring α] [LinearOrder α] [IsStrictOrderedRing α]

#check (soft_thresholding_eq_piecewise :
  ∀ {lam : α} (_hlam : 0 ≤ lam) (y : α),
    𝒯[lam] y = if lam ≤ y then y - lam else if |y| < lam then 0 else y + lam)

end

end
