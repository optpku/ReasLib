module

public import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_2
public import FirstOrderMethodsOptimization_Beck_2017.Chap02.Theorem_2_2
public import ReasLib.Analysis.Convex.ExtendedIndicator

@[expose] public section

open Set

universe u

/- Source-facing geometric description: the real epigraph of `δ_C` is exactly `C ×ˢ Ici 0`. -/
/-- The real epigraph of the extended-real-valued indicator function is `C ×ˢ Ici 0`. -/
theorem extendedIndicator_real_epigraph_eq {α : Type u} (C : Set α) :
    realEpigraph (δ_ C) = C ×ˢ Ici (0 : ℝ) := by
  exact extendedIndicator_real_epigraph_set_eq C

section

variable {α : Type u} [TopologicalSpace α]

/- Proposition 2.1: the indicator function `δ_C` has closed real epigraph if and only if its
underlying set `C` is closed. -/
#check (_root_.extendedIndicator_isClosed_real_epigraph_iff_isClosed :
  ∀ (C : Set α), IsClosed (realEpigraph (δ_ C)) ↔ IsClosed C)

end
