import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_10
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_335d723ed526f689850d62da




-- Declarations for this item will be appended below by the statement pipeline.

universe u

section

variable {E : Type u} [AddCommGroup E] [Module ℝ E]

-- Proof sketch: unfold `support_function` and identify the `sSup` of the
-- finite image set `(fun b ↦ (y b : EReal)) '' (s : Set E)` with the nonempty finset supremum
-- `s.sup' hs (fun b ↦ (y b : EReal))` via `Finset.sup'_eq_csSup_image`.
/-  Definition 2.10: if `C` is represented by a nonempty finite set `s`, then the support
function of `C` at `y` is the maximum of the finitely many values `y b` for `b ∈ s`. -/

theorem recovered_0 (s : Finset E) (hs : s.Nonempty) (y : Module.Dual ℝ E) :
    support_function (s : Set E) y = s.sup' hs (fun b ↦ (y b : EReal)) := by
  first
  | exact _root_.support_function_finset_eq_sup'
  | exact _root_.support_function_finset_eq_sup' (s := s) (hs := hs) (y := y)
  | solve | apply _root_.support_function_finset_eq_sup' <;> assumption

#print axioms recovered_0
end



end Recovery_F_335d723ed526f689850d62da
