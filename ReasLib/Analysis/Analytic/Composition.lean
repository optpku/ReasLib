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
