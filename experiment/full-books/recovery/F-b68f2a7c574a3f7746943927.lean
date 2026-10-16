import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap04.Definition_4_8
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_b68f2a7c574a3f7746943927




-- Declarations for this item will be appended below by the statement pipeline.

noncomputable section

universe u

section

variable {E : Type u} [AddCommGroup E] [Module ℝ E]

/- Definition 4.8 is `source-facing`: the split equality-constrained Lagrangian and the dual
value of that split problem are the chapter's source-level objects. The `core/canonical` owner
for Fenchel conjugates remains `conjugate_function` from Definition 4.1, so the only primitive
data introduced here is the split Lagrangian together with the resulting dual objective
`fenchel_dual_objective`; the infimum presentation and the dual-problem value are derived
`bridge/view` API. -/

/-  The Lagrangian of the split equality-constrained formulation
`min_{x,z} {f x + g z : x = z}` with dual variable `y ∈ E*`. -/

def recovered_0
    (f g : E → EReal) (x z : E) (y : Module.Dual ℝ E) : EReal :=
  f x + g z + (y (z - x) : EReal)

-- Proof sketch: unfold `fenchel_split_lagrangian`; this is exactly its defining formula.
/-  Evaluating the split Lagrangian gives the split objective plus the dual pairing of the equality
constraint residual `z - x`. -/

example : @recovered_0 = @_root_.fenchel_split_lagrangian := rfl
#print axioms recovered_0

@[simp] theorem recovered_1
    (f g : E → EReal) (x z : E) (y : Module.Dual ℝ E) :
    fenchel_split_lagrangian f g x z y = f x + g z + (y (z - x) : EReal) := by
  first
  | exact _root_.fenchel_split_lagrangian_apply
  | exact _root_.fenchel_split_lagrangian_apply (f := f) (g := g) (x := x) (z := z) (y := y)
  | solve | apply _root_.fenchel_split_lagrangian_apply <;> assumption

#print axioms recovered_1

theorem recovered_2
    (f g : E → EReal) (x z : E) (y : Module.Dual ℝ E) :
    fenchel_split_lagrangian f g x z y =
      -((y x : EReal) - f x) - (((-y) z : EReal) - g z) := by
  first
  | exact _root_.fenchel_split_lagrangian_eq_neg_conjugate_integrands
  | exact _root_.fenchel_split_lagrangian_eq_neg_conjugate_integrands (f := f) (g := g) (x := x) (z := z) (y := y)
  | solve | apply _root_.fenchel_split_lagrangian_eq_neg_conjugate_integrands <;> assumption

#print axioms recovered_2

def recovered_3 (f g : E → EReal) : Module.Dual ℝ E → EReal :=
  fun y ↦ -conjugate_function f y - conjugate_function g (-y)

-- Proof sketch: unfold `fenchel_dual_objective`; the statement is exactly the defining formula of
-- Fenchel's dual objective at the dual vector `y`.
/-  Evaluating Fenchel's dual objective at `y` gives `-f*(y) - g*(-y)`. -/

example : @recovered_3 = @_root_.fenchel_dual_objective := rfl
#print axioms recovered_3

@[simp] theorem recovered_4 (f g : E → EReal) (y : Module.Dual ℝ E) :
    fenchel_dual_objective f g y = -conjugate_function f y - conjugate_function g (-y) := by
  first
  | exact _root_.fenchel_dual_objective_apply
  | exact _root_.fenchel_dual_objective_apply (f := f) (g := g) (y := y)
  | solve | apply _root_.fenchel_dual_objective_apply <;> assumption

#print axioms recovered_4

lemma recovered_5 {α β : Type*} (u : α → EReal) (v : β → EReal) :
    (⨆ a, u a) + ⨆ b, v b = ⨆ p : α × β, u p.1 + v p.2 := by
  first
  | exact _root_.ereal_iSup_add_eq_iSup_prod
  | exact _root_.ereal_iSup_add_eq_iSup_prod (α := α) (β := β) (u := u) (v := v)
  | solve | apply _root_.ereal_iSup_add_eq_iSup_prod <;> assumption

#print axioms recovered_5

lemma recovered_6 (s : Set EReal) :
    sInf (-s) = -sSup s := by
  first
  | exact _root_.ereal_sInf_neg
  | exact _root_.ereal_sInf_neg (s := s)
  | solve | apply _root_.ereal_sInf_neg <;> assumption

#print axioms recovered_6

lemma recovered_7
    (f : E → EReal) (hf_proper : IsProperExtendedRealFunction f)
    (y : Module.Dual ℝ E) (x : E) :
    ((y x : EReal) - f x) ≠ ⊤ := by
  first
  | exact _root_.affinePairingMinusValue_ne_top_of_proper
  | exact _root_.affinePairingMinusValue_ne_top_of_proper (f := f) (hf_proper := hf_proper) (y := y) (x := x)
  | solve | apply _root_.affinePairingMinusValue_ne_top_of_proper <;> assumption

#print axioms recovered_7

lemma recovered_8
    (f : E → EReal) (hf_proper : IsProperExtendedRealFunction f) (y : Module.Dual ℝ E) :
    conjugate_function f y ≠ ⊥ := by
  first
  | exact _root_.conjugate_function_ne_bot_of_proper
  | exact _root_.conjugate_function_ne_bot_of_proper (f := f) (hf_proper := hf_proper) (y := y)
  | solve | apply _root_.conjugate_function_ne_bot_of_proper <;> assumption

#print axioms recovered_8

lemma recovered_9
    (f g : E → EReal) (hf_proper : IsProperExtendedRealFunction f)
    (hg_proper : IsProperExtendedRealFunction g) (y : Module.Dual ℝ E) :
    Set.range (fun xz : E × E ↦ fenchel_split_lagrangian f g xz.1 xz.2 y) =
      -Set.range
        (fun xz : E × E ↦ ((y xz.1 : EReal) - f xz.1) + (((-y) xz.2 : EReal) - g xz.2)) := by
  first
  | exact _root_.fenchel_split_lagrangian_range_eq_neg_integrand_range
  | exact _root_.fenchel_split_lagrangian_range_eq_neg_integrand_range (f := f) (g := g) (hf_proper := hf_proper) (hg_proper := hg_proper) (y := y)
  | solve | apply _root_.fenchel_split_lagrangian_range_eq_neg_integrand_range <;> assumption

#print axioms recovered_9

theorem recovered_10
    (f g : E → EReal) (hf_proper : IsProperExtendedRealFunction f)
    (hg_proper : IsProperExtendedRealFunction g) (y : Module.Dual ℝ E) :
    fenchel_dual_objective f g y =
      sInf (Set.range fun xz : E × E ↦ fenchel_split_lagrangian f g xz.1 xz.2 y) := by
  first
  | exact _root_.fenchel_dual_objective_eq_sInf_split_lagrangian
  | exact _root_.fenchel_dual_objective_eq_sInf_split_lagrangian (f := f) (g := g) (hf_proper := hf_proper) (hg_proper := hg_proper) (y := y)
  | solve | apply _root_.fenchel_dual_objective_eq_sInf_split_lagrangian <;> assumption

#print axioms recovered_10

def recovered_11 (f g : E → EReal) : EReal :=
  sSup (Set.range (fenchel_dual_objective f g))

-- Proof sketch: unfold `fenchel_dual_problem_value`; the displayed supremum over the range of the
-- dual objective is exactly the defining formula for the dual maximization problem.
/-  The dual problem value is the `EReal` supremum of the range of `fenchel_dual_objective`. -/

example : @recovered_11 = @_root_.fenchel_dual_problem_value := rfl
#print axioms recovered_11

@[simp] theorem recovered_12 (f g : E → EReal) :
    fenchel_dual_problem_value f g = sSup (Set.range (fenchel_dual_objective f g)) := by
  first
  | exact _root_.fenchel_dual_problem_value_eq_sSup
  | exact _root_.fenchel_dual_problem_value_eq_sSup (f := f) (g := g)
  | solve | apply _root_.fenchel_dual_problem_value_eq_sSup <;> assumption

#print axioms recovered_12
end


end


end Recovery_F_b68f2a7c574a3f7746943927
