import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Theorem_2_5
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_7f6f2c7c48a17f72e28a2433




-- Declarations for this item will be appended below by the statement pipeline.

universe u

open Set Filter

variable {E : Type u} [NormedAddCommGroup E] [ProperSpace E]

section

-- Proof sketch: choose `x₀ ∈ S ∩ effective_domain f`. The chapter owner abstraction
-- `IsCoerciveExtendedRealFunction f` supplies `Tendsto f (cocompact E) (𝓝 (⊤ : EReal))`; applying
-- `EReal.tendsto_nhds_top_iff_real` at the finite value `f x₀` gives
-- `∀ᶠ x in cocompact E ⊓ 𝓟 S, f x₀ ≤ f x`. Apply `LowerSemicontinuousOn.exists_isMinOn` to the
-- compact closed subset obtained by adjoining `x₀` to that compact part of `S`, then compare with
-- points outside the compact set using the eventual lower bound.
/-  Theorem 2.5: a proper closed coercive extended-real-valued function, equivalently here a lower
semicontinuous coercive function, attains its minimum on every closed set `S` meeting its
effective domain. -/

theorem recovered_0 (f : E → EReal) {S : Set E}
    (hf : LowerSemicontinuous f) (hcoercive : IsCoerciveExtendedRealFunction f)
    (hS_closed : IsClosed S) (hS_dom : (S ∩ effective_domain f).Nonempty) :
    ∃ x ∈ S, IsMinOn f S x := by
  first
  | exact _root_.attains_min_on_closed_set_of_coercive
  | exact _root_.attains_min_on_closed_set_of_coercive (f := f) (S := S) (hf := hf) (hcoercive := hcoercive) (hS_closed := hS_closed) (hS_dom := hS_dom)
  | solve | apply _root_.attains_min_on_closed_set_of_coercive <;> assumption

#print axioms recovered_0
end



end Recovery_F_7f6f2c7c48a17f72e28a2433
