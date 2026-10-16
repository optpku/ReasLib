import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Definition_3_3
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_cf5f7ba8d22e1c05997107e0



-- Declarations for this item will be appended below by the statement pipeline.

universe u

open scoped Pointwise

section

variable {E : Type u} [AddCommGroup E] [Module ℝ E]

/-
Definition 3.3 is `source-facing` in the Chapter 3 convex-analysis API: it introduces the normal
cone of a set at a point. The `core/canonical` owner declaration for this notion in the project is
Chapter 2's `polar_cone`, applied to the translated set `S -ᵥ {x}`. The only primitive data here
is the set-valued map `normal_cone`; membership and the feasible-point identification with
`polar_cone` are derived API.
-/

/-  Definition 3.3: the normal cone of a set `S ⊆ E` at `x` consists of the dual vectors that are
nonpositive on every displacement `z - x` with `z ∈ S`; when `x ∉ S`, the normal cone is empty.
This source-facing cone is the Chapter 2 owner `polar_cone` of the translated set `S -ᵥ {x}`. -/

def recovered_0 (S : Set E) (x : E) : Set (Module.Dual ℝ E) :=
  { y | x ∈ S ∧ y ∈ polar_cone (S -ᵥ ({x} : Set E)) }


-- Proof sketch: if `x ∈ S`, the extra feasibility guard in the definition of `normal_cone` is
-- redundant, so the source-facing cone is exactly the owner `polar_cone` of the translated set.
/-  At a feasible point, the normal cone is the polar cone of the translated feasible-displacement
set. -/

example : @recovered_0 = @_root_.normal_cone := rfl
#print axioms recovered_0

@[simp] lemma recovered_1 (S : Set E) {x : E} (hx : x ∈ S) :
    normal_cone S x = polar_cone (S -ᵥ ({x} : Set E)) := by
  first
  | exact _root_.normal_cone_eq_polar_cone_of_mem
  | exact _root_.normal_cone_eq_polar_cone_of_mem (S := S) (x := x) (hx := hx)
  | solve | apply _root_.normal_cone_eq_polar_cone_of_mem <;> assumption

#print axioms recovered_1

lemma recovered_2 (S : Set E) {x : E} (hx : x ∈ S) (y : Module.Dual ℝ E) :
    y ∈ normal_cone S x ↔ ∀ z ∈ S, y (z - x) ≤ 0 := by
  first
  | exact _root_.mem_normal_cone
  | exact _root_.mem_normal_cone (S := S) (x := x) (hx := hx) (y := y)
  | solve | apply _root_.mem_normal_cone <;> assumption

#print axioms recovered_2

lemma recovered_3 (S : Set E) {x : E} (hx : x ∉ S) :
    normal_cone S x = ∅ := by
  first
  | exact _root_.normal_cone_eq_empty_of_not_mem
  | exact _root_.normal_cone_eq_empty_of_not_mem (S := S) (x := x) (hx := hx)
  | solve | apply _root_.normal_cone_eq_empty_of_not_mem <;> assumption

#print axioms recovered_3
end



end Recovery_F_cf5f7ba8d22e1c05997107e0
