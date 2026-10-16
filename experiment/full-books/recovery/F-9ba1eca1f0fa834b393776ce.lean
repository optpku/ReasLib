import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Theorem_2_4
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_9ba1eca1f0fa834b393776ce




-- Declarations for this item will be appended below by the statement pipeline.

universe u

variable {E : Type u} [TopologicalSpace E]

-- Proof sketch: apply `LowerSemicontinuousOn.exists_isMinOn` on the compact set `C`; then compare
-- the minimizer with a point of `C ∩ effective_domain f` to show
-- that the minimizing point also lies in `effective_domain f`.
/-  Theorem 2.4 (2): if `f` is lower semicontinuous on a compact set `C` and `C` meets the
effective domain of `f`, then `f` attains its minimum on `C`, and the minimizer can be chosen in
the effective domain. -/

theorem recovered_0 (f : E → EReal) (C : Set E)
    (h_lsc : LowerSemicontinuousOn f C)
    (hC : IsCompact C)
    (hCdom : (C ∩ effective_domain f).Nonempty) :
    ∃ x ∈ C ∩ effective_domain f, IsMinOn f C x := by
  first
  | exact _root_.exists_isMinOn_on_compact
  | exact _root_.exists_isMinOn_on_compact (f := f) (C := C) (h_lsc := h_lsc) (hC := hC) (hCdom := hCdom)
  | solve | apply _root_.exists_isMinOn_on_compact <;> assumption

#print axioms recovered_0

theorem recovered_1 (f : E → EReal) (C : Set E)
    (h_lsc : LowerSemicontinuousOn f C)
    (h_ne_bot : ∀ x ∈ C, f x ≠ ⊥)
    (hC : IsCompact C) :
    ∃ m : ℝ, ∀ x ∈ C, (m : EReal) ≤ f x := by
  first
  | exact _root_.exists_real_lower_bound_on_compact
  | exact _root_.exists_real_lower_bound_on_compact (f := f) (C := C) (h_lsc := h_lsc) (h_ne_bot := h_ne_bot) (hC := hC)
  | solve | apply _root_.exists_real_lower_bound_on_compact <;> assumption

#print axioms recovered_1
section

variable {E : Type u} [PseudoMetricSpace E] [ProperSpace E]

-- Proof sketch: choose `x₀ ∈ effective_domain f` from properness and minimize `f` on the closed
-- bounded real sublevel set `{x | f x ≤ (f x₀).toReal}`. Properness makes that sublevel set
-- compact, and points outside it have strictly larger objective value, so the same minimizer is
-- global.
/-  A proper lower-semicontinuous extended-real-valued function on a proper pseudometric space,
whose real sublevel sets are all bounded, attains its minimum on `univ`. The minimizer can be
chosen in the effective domain. -/

theorem recovered_2 (f : E → EReal)
    (hproper : IsProperExtendedRealFunction f) (h_lsc : LowerSemicontinuous f)
    (hlevel : ∀ a : ℝ, Bornology.IsBounded {x | f x ≤ (a : EReal)}) :
    ∃ x ∈ effective_domain f, IsMinOn f Set.univ x := by
  first
  | exact _root_.exists_isMinOn_univ_of_bounded_real_sublevelSets
  | exact _root_.exists_isMinOn_univ_of_bounded_real_sublevelSets (f := f) (hproper := hproper) (h_lsc := h_lsc) (hlevel := hlevel)
  | solve | apply _root_.exists_isMinOn_univ_of_bounded_real_sublevelSets <;> assumption

#print axioms recovered_2
end



end Recovery_F_9ba1eca1f0fa834b393776ce
