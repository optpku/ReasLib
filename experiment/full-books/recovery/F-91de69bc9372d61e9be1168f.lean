import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Definition_6_2
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_91de69bc9372d61e9be1168f



-- Declarations for this item will be appended below by the statement pipeline.

noncomputable section

open SignType

section

variable {α : Type*} [Ring α] [LinearOrder α]

/- Definition 6.2 is `source-facing`: domain sampling against
`Mathlib.Data.Sign.Defs`, `Mathlib.Data.Sign.Basic`, and
`Mathlib.Algebra.Order.Group.PosPart` shows that the primitive scalar ingredients are already the
canonical upstream owners `sign` and `(·)⁺`. The new owner here is therefore only the
soft-thresholding map built from those generic ordered-ring primitives, while its piecewise
description remains derived API. -/

/-  Definition 6.2: the soft thresholding function with parameter `λ` is the map
`y ↦ (|y| - λ)⁺ * sign y`. -/

def recovered_0 (lam : α) : α → α :=
  fun y ↦ (|y| - lam)⁺ * sign y

/-  Textbook notation for the soft thresholding operator. -/

-- Proof sketch: unfold `soft_thresholding`; the statement is exactly the defining positive-part
-- and sign formula, so it follows by definitional reduction.
/-  Evaluating the soft-thresholding operator gives its defining positive-part/sign formula. -/

example : @recovered_0 = @_root_.soft_thresholding := rfl
#print axioms recovered_0

@[simp] theorem recovered_1 (lam y : α) :
    𝒯[lam] y = (|y| - lam)⁺ * sign y := by
  first
  | exact _root_.soft_thresholding_apply
  | solve | apply _root_.soft_thresholding_apply <;> assumption

#print axioms recovered_1
end

section

variable {α : Type*} [Ring α] [LinearOrder α] [IsStrictOrderedRing α]

-- Proof sketch: assume `0 ≤ λ` and split into the three regimes `λ ≤ y`, `|y| < λ`, and
-- `y ≤ -λ`. In each regime, simplify `( |y| - λ )⁺` and `sign y` to obtain the displayed
-- branch value.
/-  For a nonnegative threshold, soft thresholding has the usual three-branch piecewise
presentation. -/

theorem recovered_2 {lam : α} (hlam : 0 ≤ lam) (y : α) :
    𝒯[lam] y =
      if lam ≤ y then y - lam else if |y| < lam then 0 else y + lam := by
  first
  | exact _root_.soft_thresholding_eq_piecewise
  | solve | apply _root_.soft_thresholding_eq_piecewise <;> assumption

#print axioms recovered_2
end


end


end Recovery_F_91de69bc9372d61e9be1168f
