import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Definition_3_2
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_b6a8c89b2c3c8ecc57492def



-- Declarations for this item will be appended below by the statement pipeline.

universe u

section

variable {E : Type u} [AddCommGroup E] [Module ℝ E]

/- Definition 3.2 is `source-facing` in the chapter subgradient API. The primitive mathematical
data already lives in Definition 3.1 as the predicate `is_subgradient_at`; the owner object
introduced here is the set-valued map `subdifferential`. Later normed/real-valued files only build
bridge/view APIs such as `strongDualSubdifferential` and `subdifferentialAt`, so this file keeps
just the owner set and its atomic membership/emptiness lemmas. -/

/-  Definition 3.2: the subdifferential `∂ f(x)` is the set of dual vectors `g ∈ E*` such that
`g` is a subgradient of `f` at `x` in the sense of Definition 3.1. Consequently, when
`x ∉ dom(f)`, this set is empty by definition. -/

def recovered_0 (f : E → EReal) (x : E) : Set (Module.Dual ℝ E) :=
  is_subgradient_at f x


example : @recovered_0 = @_root_.subdifferential := rfl
#print axioms recovered_0

-- Proof sketch: `subdifferential` is defined by collecting the subgradients from Definition 3.1,
-- so membership is exactly the predicate `is_subgradient_at`.
/-  Membership in the subdifferential means being a subgradient at the given point. -/

@[simp] lemma recovered_1 {f : E → EReal} {x : E} {g : Module.Dual ℝ E} :
    g ∈ ∂ f(x) ↔ is_subgradient_at f x g := by
  first
  | exact _root_.mem_subdifferential
  | exact _root_.mem_subdifferential (f := f) (x := x) (g := g)
  | solve | apply _root_.mem_subdifferential <;> assumption

#print axioms recovered_1

@[simp] theorem recovered_2
    {f : E → EReal} {x : E} (hx : x ∉ effective_domain f) :
    ∂ f(x) = ∅ := by
  first
  | exact _root_.subdifferential_eq_empty_of_not_mem_effective_domain
  | exact _root_.subdifferential_eq_empty_of_not_mem_effective_domain (f := f) (x := x) (hx := hx)
  | solve | apply _root_.subdifferential_eq_empty_of_not_mem_effective_domain <;> assumption

#print axioms recovered_2

lemma recovered_3
    {g₁ g₂ : Module.Dual ℝ E} {z : E} {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    ((a • g₁ + b • g₂) z) ≤ max (g₁ z) (g₂ z) := by
  first
  | exact _root_.evalConvexCombo_le_max
  | exact _root_.evalConvexCombo_le_max (g₁ := g₁) (g₂ := g₂) (z := z) (a := a) (b := b) (ha := ha) (hb := hb) (hab := hab)
  | solve | apply _root_.evalConvexCombo_le_max <;> assumption

#print axioms recovered_3

theorem recovered_4 (f : E → EReal) (x : E) :
    Convex ℝ (∂ f(x)) := by
  first
  | exact _root_.convex_subdifferential
  | exact _root_.convex_subdifferential (f := f) (x := x)
  | solve | apply _root_.convex_subdifferential <;> assumption

#print axioms recovered_4
end



end Recovery_F_b6a8c89b2c3c8ecc57492def
