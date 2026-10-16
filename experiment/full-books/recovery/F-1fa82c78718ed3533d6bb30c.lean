import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Definition_3_15
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_1fa82c78718ed3533d6bb30c






-- Declarations for this item will be appended below by the statement pipeline.

open Set

universe u

noncomputable section

/- Definition 3.15 is `source-facing`: it defines the constrained extended-real objective attached
to `f` and `C`. The owner abstractions in this domain are the chapter declarations
`extendedIndicator` for the set term, `realEpigraph` for the geometric owner view, and
`is_convex_function` for the convexity predicate. Primitive data are only the original objective
`f`, the feasible set `C`, and the source-facing rule "equal to `f` on `C`, equal to `⊤` off
`C`". The identification with the canonical owner expression `f + δ_C` is derived `bridge/view`
API only: it needs the extra hypothesis that `f` never takes the value `⊥` on `Cᶜ`, because
`x + ⊤ = ⊤` in `EReal` fails exactly at `x = ⊥`. -/
recall extendedIndicator
recall realEpigraph
recall is_convex_function

section

variable {E : Type u}

/-  Definition 3.15: the constrained problem `min {f x : x ∈ C}` is represented by the
extended-real objective that agrees with `f` on `C` and takes the value `⊤` outside `C`. -/

def recovered_0 (f : E → EReal) (C : Set E) : E → EReal :=
  open scoped Classical in
  C.piecewise f fun _ ↦ (⊤ : EReal)

-- Bridge/view layer: when `f` never takes the value `⊥` outside `C`, the source-facing
-- constrained objective agrees with the canonical indicator expression `f + δ_C`.
/-  If `f` never takes the value `⊥` outside `C`, then the constrained objective is `f + δ_C`. -/

example : @recovered_0 = @_root_.constrained_problem_objective := rfl
#print axioms recovered_0

theorem recovered_1
    (f : E → EReal) (C : Set E) (h_ne_bot : ∀ x ∉ C, f x ≠ ⊥) :
    constrained_problem_objective f C = f + extendedIndicator C := by
  first
  | exact _root_.constrained_problem_objective_eq_add_extendedIndicator
  | exact _root_.constrained_problem_objective_eq_add_extendedIndicator (f := f) (C := C) (h_ne_bot := h_ne_bot)
  | solve | apply _root_.constrained_problem_objective_eq_add_extendedIndicator <;> assumption

#print axioms recovered_1

@[simp] theorem recovered_2
    (f : E → EReal) {C : Set E} {x : E} (hx : x ∈ C) :
    constrained_problem_objective f C x = f x := by
  first
  | exact _root_.constrained_problem_objective_of_mem
  | exact _root_.constrained_problem_objective_of_mem (f := f) (C := C) (x := x) (hx := hx)
  | solve | apply _root_.constrained_problem_objective_of_mem <;> assumption

#print axioms recovered_2

@[simp] theorem recovered_3
    (f : E → EReal) {C : Set E} {x : E} (hx : x ∉ C) :
    constrained_problem_objective f C x = ⊤ := by
  first
  | exact _root_.constrained_problem_objective_of_not_mem
  | exact _root_.constrained_problem_objective_of_not_mem (f := f) (C := C) (x := x) (hx := hx)
  | solve | apply _root_.constrained_problem_objective_of_not_mem <;> assumption

#print axioms recovered_3

@[simp] theorem recovered_4
    (f : E → EReal) (C : Set E) (x : E) :
    x ∈ effective_domain (constrained_problem_objective f C) ↔
      x ∈ C ∧ x ∈ effective_domain f := by
  first
  | exact _root_.mem_effective_domain_constrained_problem_objective
  | exact _root_.mem_effective_domain_constrained_problem_objective (f := f) (C := C) (x := x)
  | solve | apply _root_.mem_effective_domain_constrained_problem_objective <;> assumption

#print axioms recovered_4

theorem recovered_5
    (f : E → EReal) (C : Set E) :
    effective_domain (constrained_problem_objective f C) = C ∩ effective_domain f := by
  first
  | exact _root_.effective_domain_constrained_problem_objective
  | exact _root_.effective_domain_constrained_problem_objective (f := f) (C := C)
  | solve | apply _root_.effective_domain_constrained_problem_objective <;> assumption

#print axioms recovered_5

theorem recovered_6
    (f : E → EReal) (C : Set E) :
    realEpigraph (constrained_problem_objective f C) =
      (C ×ˢ (Set.univ : Set ℝ)) ∩ realEpigraph f := by
  first
  | exact _root_.realEpigraph_constrained_problem_objective
  | exact _root_.realEpigraph_constrained_problem_objective (f := f) (C := C)
  | solve | apply _root_.realEpigraph_constrained_problem_objective <;> assumption

#print axioms recovered_6
end

section

variable {E : Type u} [AddCommMonoid E] [Module ℝ E]

-- Proof sketch: use `realEpigraph_constrained_problem_objective` to rewrite the real epigraph as
-- `(C ×ˢ univ) ∩ realEpigraph f`. Convexity of `C` gives convexity of the cylinder `C ×ˢ univ`,
-- while `hf` is convexity of `realEpigraph f`; their intersection is therefore convex.
/-  If `f` is convex and `C` is convex, then the extended-real objective associated to the
constrained problem is convex. -/

theorem recovered_7
    {f : E → EReal} {C : Set E} (hf : is_convex_function f) (hC : Convex ℝ C) :
    is_convex_function (constrained_problem_objective f C) := by
  first
  | exact _root_.is_convex_function_constrained_problem_objective
  | exact _root_.is_convex_function_constrained_problem_objective (f := f) (C := C) (hf := hf) (hC := hC)
  | solve | apply _root_.is_convex_function_constrained_problem_objective <;> assumption

#print axioms recovered_7
end


end


end Recovery_F_1fa82c78718ed3533d6bb30c
