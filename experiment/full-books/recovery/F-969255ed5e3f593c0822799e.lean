import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap02.proposition_2_1
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_969255ed5e3f593c0822799e




-- Declarations for this item will be appended below by the statement pipeline.

open Set

universe u

/- Source-facing geometric description: the real epigraph of `δ_C` is exactly `C ×ˢ Ici 0`. -/
/-  The real epigraph of the extended-real-valued indicator function is `C ×ˢ Ici 0`. -/

theorem recovered_0 {α : Type u} (C : Set α) :
    realEpigraph (δ_ C) = C ×ˢ Ici (0 : ℝ) := by
  first
  | exact _root_.extendedIndicator_real_epigraph_eq
  | exact _root_.extendedIndicator_real_epigraph_eq (α := α) (C := C)
  | solve | apply _root_.extendedIndicator_real_epigraph_eq <;> assumption

#print axioms recovered_0
section

variable {α : Type u} [TopologicalSpace α]

-- Bridge/view layer: transport the canonical lower-semicontinuity criterion for `δ_C`
-- through the chapter equivalence between lower semicontinuity and closed real epigraph.
/-  Proposition 2.1: the indicator function `δ_C` has closed real epigraph if and only if its
underlying set `C` is closed. -/

theorem recovered_1 (C : Set α) :
    IsClosed (realEpigraph (δ_ C)) ↔ IsClosed C := by
  first
  | exact _root_.extendedIndicator_isClosed_real_epigraph_iff_isClosed
  | exact _root_.extendedIndicator_isClosed_real_epigraph_iff_isClosed (C := C)
  | solve | apply _root_.extendedIndicator_isClosed_real_epigraph_iff_isClosed <;> assumption

#print axioms recovered_1
end



end Recovery_F_969255ed5e3f593c0822799e
