import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_11
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_e91233f0ccda7c6e47759978



-- Declarations for this item will be appended below by the statement pipeline.

universe u

variable {E : Type u} [SMul ℝ E] {S : Set E}

/-  Definition 2.11: A subset is a cone if it is closed under multiplication by nonnegative real
scalars. -/

def recovered_0 (S : Set E) : Prop :=
  ∀ ⦃a : NNReal⦄ ⦃x : E⦄, x ∈ S → a • x ∈ S

/-  A cone carries the canonical bundled `NNReal`-subaction on its underlying set. -/

example : @recovered_0 = @_root_.IsCone := rfl
#print axioms recovered_0

def IsCone.recovered_1 (hS : IsCone S) : SubMulAction NNReal E where
  carrier := S
  smul_mem' := fun _ _ hx ↦ hS hx


example : @IsCone.recovered_1 = @_root_.IsCone.toSubMulAction := rfl
#print axioms IsCone.recovered_1

@[simp] theorem recovered_2 (hS : IsCone S) {x : E} :
    x ∈ hS.toSubMulAction ↔ x ∈ S := by
  first
  | exact _root_.mem_toSubMulAction
  | solve | apply _root_.mem_toSubMulAction <;> assumption

#print axioms recovered_2

theorem recovered_3 :
    IsCone S ↔ ∀ ⦃a : ℝ⦄, 0 ≤ a → ∀ ⦃x : E⦄, x ∈ S → a • x ∈ S := by
  first
  | exact _root_.isCone_iff_smul_mem
  | solve | apply _root_.isCone_iff_smul_mem <;> assumption

#print axioms recovered_3



end Recovery_F_e91233f0ccda7c6e47759978
