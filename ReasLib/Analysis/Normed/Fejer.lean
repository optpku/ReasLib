module

public import ReasLib.Analysis.Normed.Nonexpansive
public import ReasLib.Analysis.MetricSpace.Fejer
public import Mathlib.Logic.Function.Iterate
public import Mathlib.Topology.Instances.NNReal.Lemmas

public section

universe u

/-- For a quasinonexpansive self-map `T` of a subset `D` of a normed additive commutative group,
the ambient Picard orbit starting at `x₀` is Fejér monotone with respect to the ambient image of
the fixed-point set of `T`. -/
theorem IsQuasinonexpansiveOn.fejerMonotone_iterate
    {H : Type u} [NormedAddCommGroup H] {D : Set H}
    (T : D → D) (hT : IsQuasinonexpansiveOn (fun x : D ↦ (T x : H))) (x₀ : D) :
    IsFejerMonotoneWithRespectTo (fun n ↦ (T^[n] x₀ : H))
      (Subtype.val '' Function.fixedPoints T) := by
  intro z hz n
  rcases hz with ⟨y, hyfix, rfl⟩
  have hy : (T y : H) = y :=
    congrArg Subtype.val (Function.mem_fixedPoints_iff.mp hyfix)
  simpa [dist_eq_norm, Function.iterate_succ_apply', Nat.succ_eq_add_one] using
    hT ((T^[n]) x₀) y hy

section

variable {H : Type u} [NormedAddCommGroup H]
variable {C : Set H} {x : ℕ → H}

/-- A sequence `x : ℕ → H` is quasi-Fejér monotone with respect to `C` if for
every `c ∈ C` there is a summable nonnegative error sequence controlling the one-step growth of
the squared distances `‖x n - c‖ ^ 2`. -/
@[expose] def QuasiFejerMonotone (C : Set H) (x : ℕ → H) : Prop :=
  ∀ c ∈ C, ∃ ε : ℕ → NNReal, Summable ε ∧
    ∀ n : ℕ, ‖x (n + 1) - c‖ ^ 2 ≤ ‖x n - c‖ ^ 2 + ε n

-- Proof sketch: unfold `QuasiFejerMonotone` and specialize the defining quantifiers at the chosen
-- point `c ∈ C`.
/-- A quasi-Fejér-monotone sequence admits a summable nonnegative error sequence at each point of
`C` that controls the one-step squared-distance inequality. -/
theorem QuasiFejerMonotone.exists_summable_sqdist_error (h : QuasiFejerMonotone C x)
    (c : H) (hc : c ∈ C) :
    ∃ ε : ℕ → NNReal, Summable ε ∧
      ∀ n : ℕ, ‖x (n + 1) - c‖ ^ 2 ≤ ‖x n - c‖ ^ 2 + ε n := by
  -- Specialize the defining witnesses at the chosen comparison point.
  exact h c hc

/-- Fejér monotonicity implies the one-step squared-distance estimate at each comparison point. -/
lemma FejerMonotone.sqdist_step (h : IsFejerMonotoneWithRespectTo x C)
    {c : H} (hc : c ∈ C) (n : ℕ) :
    ‖x (n + 1) - c‖ ^ 2 ≤ ‖x n - c‖ ^ 2 := by
  -- Rewrite the Fejér inequality into a norm inequality in the ambient additive group.
  have hdist : ‖x (n + 1) - c‖ ≤ ‖x n - c‖ := by
    simpa [dist_eq_norm] using IsFejerMonotoneWithRespectTo.step h c hc n
  -- Square both sides; norms are nonnegative, so the ordered-ring squaring lemma applies.
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2 hdist

-- Proof sketch: for each `c ∈ C`, use the zero error sequence `ε n = 0`; it is summable, and the
-- Fejér inequality strengthens the corresponding squared-distance estimate.
/-- Every Fejér-monotone sequence is quasi-Fejér monotone with respect to the same set. -/
theorem FejerMonotone.quasiFejerMonotone (h : IsFejerMonotoneWithRespectTo x C) :
    QuasiFejerMonotone C x := by
  intro c hc
  -- Choose the zero error sequence; its summability is immediate.
  refine ⟨fun _ ↦ 0, summable_zero, ?_⟩
  intro n
  -- The squared-distance bridge closes the quasi-Fejér estimate with zero error.
  simpa using FejerMonotone.sqdist_step h hc n

end
