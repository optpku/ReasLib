module

public import Mathlib.Analysis.Analytic.Composition
public import Mathlib.Analysis.Normed.Module.Basic

public section

namespace AnalyticAt

/-- If `lift` is analytic at each `inner x` on a set and sends it to `outer x`,
then composing it with a map `test` analytic at `outer x` gives an analytic map at
`inner x` whose value there is `test (outer x)`. -/
lemma comp_on_lift {X E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {S : Set X} {inner : X → E} {outer : X → F} {lift : E → F} {test : F → G}
    (hl : ∀ x ∈ S, AnalyticAt ℝ lift (inner x) ∧ lift (inner x) = outer x)
    (ht : ∀ x ∈ S, AnalyticAt ℝ test (outer x)) :
    ∀ x ∈ S, AnalyticAt ℝ (test ∘ lift) (inner x) ∧ (test ∘ lift) (inner x) = test (outer x) := by
  -- The same pointwise bridge supplies both the center and the evaluation rule.
  intro x hx
  obtain ⟨ha, he⟩ := hl x hx
  exact ⟨(ht x hx).comp_of_eq ha he, congrArg test he⟩

end AnalyticAt

namespace FormalMultilinearSeries

universe u v

variable {F : Type u} {G : Type v}
variable [NormedAddCommGroup F] [NormedSpace ℝ F]
variable [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- If the inner series coefficient for block `i` vanishes, then the entire formal
composition branch along `c` is zero. -/
theorem compAlongComposition_eq_zero_of_inner_coeff_eq_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} (q : FormalMultilinearSeries ℝ F G)
    (p : FormalMultilinearSeries ℝ E F) (c : Composition n)
    (i : Fin c.length) (h : p (c.blocksFun i) = 0) :
    q.compAlongComposition p c = 0 := by
  ext v
  rw [compAlongComposition_apply, _root_.zero_apply]
  apply ContinuousMultilinearMap.map_coord_zero _ i
  dsimp [FormalMultilinearSeries.applyComposition]
  rw [h, _root_.zero_apply]

/-- If the outer series coefficient at the length of `c` vanishes, then the formal
composition branch along `c` is zero. -/
theorem compAlongComposition_eq_zero_of_outer_coeff_eq_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} (q : FormalMultilinearSeries ℝ F G)
    (p : FormalMultilinearSeries ℝ E F) (c : Composition n)
    (h : q c.length = 0) :
    q.compAlongComposition p c = 0 := by
  ext v
  simp only [compAlongComposition_apply, h, _root_.zero_apply]

end FormalMultilinearSeries
