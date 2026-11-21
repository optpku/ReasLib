module

public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Data.EReal.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz

universe u v

open scoped Topology

variable {E : Type u} [NormedAddCommGroup E]

/-- A Lipschitz constant for the real-valued restriction of an extended-real-valued function
on a set bounds its absolute increment between any two points of that set. -/
public lemma abs_toReal_sub_le_mul_dist_of_lipschitzOnWith
    (f : E → EReal) {s : Set E} {L : NNReal}
    (hLip : LipschitzOnWith L (fun z ↦ (f z).toReal) s) {x y : E}
    (hx : x ∈ s) (hy : y ∈ s) :
    |(f y).toReal - (f x).toReal| ≤ (L : ℝ) * dist y x := by
  -- This is the metric reformulation of `LipschitzOnWith` for a real-valued codomain.
  simpa [Real.dist_eq] using hLip.dist_le_mul y hy x hx

/-! General metric-space characterizations of local Lipschitz continuity. -/

/-- A map is Lipschitz on a neighborhood of a point exactly when it is Lipschitz
on a positive-radius metric ball centered at that point. -/
public theorem locallyLipschitzNear_iff_exists_lipschitzOnWith_ball {X : Type u}
    {Y : Type v} [MetricSpace X] [MetricSpace Y] {T : X → Y} {x : X} :
    (∃ β : NNReal, ∃ s ∈ 𝓝 x, LipschitzOnWith β T s) ↔
      ∃ ρ > 0, ∃ β : NNReal, LipschitzOnWith β T (Metric.ball x ρ) := by
  constructor
  · rintro ⟨β, s, hs, hT⟩
    rcases Metric.mem_nhds_iff.mp hs with ⟨ρ, hρ, hball⟩
    exact ⟨ρ, hρ, β, hT.mono hball⟩
  · rintro ⟨ρ, hρ, β, hT⟩
    exact ⟨β, Metric.ball x ρ, Metric.ball_mem_nhds x hρ, hT⟩

/-- A map is locally Lipschitz on a set exactly when every point of the set has
a positive-radius ambient ball on which the map is Lipschitz. -/
public theorem locallyLipschitzOnSet_iff_forall_mem_exists_lipschitzOnWith_ball
    {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y] {C : Set X} {T : X → Y} :
    (∀ x ∈ C, ∃ β : NNReal, ∃ s ∈ 𝓝 x, LipschitzOnWith β T s) ↔
      ∀ x ∈ C, ∃ ρ > 0, ∃ β : NNReal, LipschitzOnWith β T (Metric.ball x ρ) := by
  constructor
  · intro h x hx
    exact locallyLipschitzNear_iff_exists_lipschitzOnWith_ball.mp (h x hx)
  · intro h x hx
    exact locallyLipschitzNear_iff_exists_lipschitzOnWith_ball.mpr (h x hx)

/-- In metric spaces, local Lipschitz continuity is equivalent to having a
positive-radius ball around every point on which the map is Lipschitz. -/
public theorem locallyLipschitz_iff_forall_exists_lipschitzOnWith_ball {X : Type u}
    {Y : Type v} [MetricSpace X] [MetricSpace Y] {T : X → Y} :
    LocallyLipschitz T ↔
      ∀ x, ∃ ρ > 0, ∃ β : NNReal, LipschitzOnWith β T (Metric.ball x ρ) := by
  simp [LocallyLipschitz, locallyLipschitzNear_iff_exists_lipschitzOnWith_ball]

/-- A map between pseudometric spaces has a global Lipschitz bound exactly when it has a
strictly positive Lipschitz bound. Any bound `K` can be increased to `K + 1`. -/
public theorem exists_lipschitzWith_iff_exists_pos {X : Type u} {Y : Type v}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] {f : X → Y} :
    (∃ K : NNReal, LipschitzWith K f) ↔
      ∃ K : NNReal, 0 < K ∧ LipschitzWith K f := by
  constructor
  · rintro ⟨K, hK⟩
    exact ⟨K + 1, by positivity, hK.weaken (le_add_of_nonneg_right zero_le_one)⟩
  · rintro ⟨K, -, hK⟩
    exact ⟨K, hK⟩
