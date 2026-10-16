import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap08.Definition_8_10
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_e1b27144a2411597a60a1cae



-- Declarations for this item will be appended below by the statement pipeline.

universe u

noncomputable section

section

variable {E : Type u} [NormedAddCommGroup E]

/- Definition 8.10 is `source-facing`: the textbook introduces an explicit scalar rule for the
stepsize chosen from the current objective value, the optimal value, and the current subgradient
vector. There is no existing canonical owner in mathlib for this exact optimization-specific
formula, so the clean public API is the pointwise rule itself, with no extra wrapper around
iteration data. -/

/-  Definition 8.10: Polyak's stepsize rule assigns to a point `x` with chosen subgradient vector
`g` the stepsize `(f x - fOpt) / ‖g‖^2` when `g ≠ 0`, and the fallback value `1` when `g = 0`. -/

def recovered_0 (f : E → EReal) (fOpt : ℝ) (x g : E) : ℝ :=
  if ‖g‖ = 0 then 1 else ((f x).toReal - fOpt) / ‖g‖ ^ (2 : ℕ)

-- Proof sketch: unfold `polyak_stepsize`; for `g = 0` one has `‖g‖ = 0`, so the defining `if`
-- reduces immediately to its first branch.
/-  If the chosen subgradient vector is zero, Polyak's stepsize rule returns the fallback value
`1`. -/

example : @recovered_0 = @_root_.polyak_stepsize := rfl
#print axioms recovered_0

@[simp] theorem recovered_1
    (f : E → EReal) (fOpt : ℝ) (x : E) :
    polyak_stepsize f fOpt x (0 : E) = 1 := by
  first
  | exact _root_.polyak_stepsize_zero
  | solve | apply _root_.polyak_stepsize_zero <;> assumption

#print axioms recovered_1

theorem recovered_2
    (f : E → EReal) (fOpt : ℝ) (x g : E) (hg : g ≠ 0) :
    polyak_stepsize f fOpt x g = ((f x).toReal - fOpt) / ‖g‖ ^ (2 : ℕ) := by
  first
  | exact _root_.polyak_stepsize_of_ne_zero
  | solve | apply _root_.polyak_stepsize_of_ne_zero <;> assumption

#print axioms recovered_2
end


end


end Recovery_F_e1b27144a2411597a60a1cae
