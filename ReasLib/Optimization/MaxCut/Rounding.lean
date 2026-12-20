/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Matrix.Sym2Weight
public import ReasLib.Optimization.MaxCut
public import ReasLib.Probability.Distributions.Gaussian.SignDisagreement
import ReasLib.Analysis.SpecialFunctions.ArccosBounds
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite

/-!
# Gaussian rounding for the Goemans–Williamson relaxation

A feasible semidefinite matrix is the Gram matrix of unit vectors. The
signs of their projections onto a Gaussian direction define a cut. The
probability of cutting an edge is the angle between its vectors divided
by π, so the expected cut weight is a weighted arccosine sum.

For nonnegative weights on a complete graph, the integer optimum bounds
this expectation from above. Comparing the expectation with the
semidefinite objective shows that their respective optima have ratio
greater than `0.87856` when the semidefinite optimum is positive.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming* (2014),
  Section 10.2.
-/

public section

open scoped MatrixOrder

namespace SimpleGraph.GoemansWilliamson

variable {n : ℕ}

private theorem classicalCompleteEdgeFinset_eq :
    @SimpleGraph.edgeFinset (Fin n) (⊤ : SimpleGraph (Fin n))
        (@SimpleGraph.fintypeEdgeSet (Fin n) (⊤ : SimpleGraph (Fin n)) inferInstance
          (Classical.decRel (⊤ : SimpleGraph (Fin n)).Adj)) =
      (⊤ : SimpleGraph (Fin n)).edgeFinset := by
  ext e
  simp only [SimpleGraph.mem_edgeFinset]

/-- The Goemans-Williamson attainable-value set is nonempty because the
identity matrix is a feasible witness. -/
private lemma goemansWilliamsonObjectiveValues_nonempty
    (w : Sym2 (Fin n) → ℝ) :
    (goemans_williamson_objective_values (⊤ : SimpleGraph (Fin n)) w).Nonempty := by
  -- Register the identity matrix as an explicit feasible point of the relaxation.
  refine ⟨goemans_williamson_objective (⊤ : SimpleGraph (Fin n)) w
    (1 : Matrix (Fin n) (Fin n) ℝ), ?_⟩
  refine ⟨(1 : Matrix (Fin n) (Fin n) ℝ), ?_, rfl⟩
  refine goemans_williamson_feasible.mk ?_ ?_
  · simpa using (Matrix.PosSemidef.one : Matrix.PosSemidef (1 : Matrix (Fin n) (Fin n) ℝ))
  · intro v
    simp

/-- A pointwise approximation factor on every feasible
Goemans-Williamson witness upgrades directly to the ratio bound on the optimal values. -/
private lemma goemansWilliamsonRatioLowerBound_of_pointwiseApprox
    (w : Sym2 (Fin n) → ℝ)
    {β : ℝ}
    (hβ : (87856 : ℝ) / 100000 < β)
    (hScaled :
      ∀ {X : Matrix (Fin n) (Fin n) ℝ}, goemans_williamson_feasible X →
        β * goemans_williamson_objective (⊤ : SimpleGraph (Fin n)) w X ≤
          max_cut_integer_value (⊤ : SimpleGraph (Fin n)) w)
    (hsdp_pos : 0 < goemans_williamson_value (⊤ : SimpleGraph (Fin n)) w) :
    max_cut_integer_value (⊤ : SimpleGraph (Fin n)) w /
        goemans_williamson_value (⊤ : SimpleGraph (Fin n)) w >
      (87856 : ℝ) / 100000 := by
  have hβ_pos : 0 < β := by
    -- The target constant is positive, so any strict improvement is also positive.
    exact lt_trans (by norm_num : (0 : ℝ) < (87856 : ℝ) / 100000) hβ
  have hValueLe :
      goemans_williamson_value (⊤ : SimpleGraph (Fin n)) w ≤
        max_cut_integer_value (⊤ : SimpleGraph (Fin n)) w / β := by
    -- Bound the supremum by checking the scaled inequality on each feasible witness.
    rw [goemans_williamson_value_eq_sSup]
    refine csSup_le (goemansWilliamsonObjectiveValues_nonempty (n := n) w) ?_
    intro r hr
    rcases hr with ⟨X, hX, rfl⟩
    have hScaled' :
        goemans_williamson_objective (⊤ : SimpleGraph (Fin n)) w X * β ≤
          max_cut_integer_value (⊤ : SimpleGraph (Fin n)) w := by
      simpa [mul_comm] using hScaled hX
    exact (le_div_iff₀ hβ_pos).2 hScaled'
  have hScaledValue :
      β * goemans_williamson_value (⊤ : SimpleGraph (Fin n)) w ≤
        max_cut_integer_value (⊤ : SimpleGraph (Fin n)) w := by
    -- Multiply the supremum bound by `β` and simplify the right-hand side.
    calc
      β * goemans_williamson_value (⊤ : SimpleGraph (Fin n)) w ≤
          β * (max_cut_integer_value (⊤ : SimpleGraph (Fin n)) w / β) :=
        mul_le_mul_of_nonneg_left hValueLe hβ_pos.le
      _ = β * (max_cut_integer_value (⊤ : SimpleGraph (Fin n)) w * β⁻¹) := by
        rw [div_eq_mul_inv]
      _ = max_cut_integer_value (⊤ : SimpleGraph (Fin n)) w * (β * β⁻¹) := by
        ring
      _ = max_cut_integer_value (⊤ : SimpleGraph (Fin n)) w := by
        simp [hβ_pos.ne']
  have hRatio : β ≤
      max_cut_integer_value (⊤ : SimpleGraph (Fin n)) w /
        goemans_williamson_value (⊤ : SimpleGraph (Fin n)) w := by
    -- Divide by the positive semidefinite optimum to recover the ratio lower bound.
    exact (le_div_iff₀ hsdp_pos).2 hScaledValue
  exact lt_of_lt_of_le hβ hRatio

/-- A feasible Goemans-Williamson matrix is the Gram matrix of a unit
family of column vectors in `ℝ^n`. -/
private lemma existsUnitVectorFamilyOfGoemansWilliamsonFeasible
    {X : Matrix (Fin n) (Fin n) ℝ} (hX : goemans_williamson_feasible X) :
    ∃ U : Matrix (Fin n) (Fin n) ℝ,
      (∀ i j, dotProduct (fun k ↦ U k i) (fun k ↦ U k j) = X i j) ∧
      (∀ i, dotProduct (fun k ↦ U k i) (fun k ↦ U k i) = 1) := by
  -- Factor the feasible PSD matrix as `Uᵀ * U`, then read the columns of `U`.
  obtain ⟨U, hGram⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp
    (goemans_williamson_feasible.posSemidef hX).nonneg
  have hDot :
      ∀ i j, dotProduct (fun k ↦ U k i) (fun k ↦ U k j) = X i j := by
    intro i j
    -- Expanding one matrix entry turns the factorization into a dot product identity.
    calc
      dotProduct (fun k ↦ U k i) (fun k ↦ U k j) = (star U * U) i j := by
        simp [Matrix.mul_apply, dotProduct]
      _ = X i j := by
        simpa using congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M i j) hGram.symm
  refine ⟨U, hDot, ?_⟩
  intro i
  -- The diagonal constraint identifies each self-dot-product with `1`.
  calc
    dotProduct (fun k ↦ U k i) (fun k ↦ U k i) = X i i := hDot i i
    _ = 1 := goemans_williamson_feasible.diag_eq_one hX i

/-- After choosing Gram columns for a feasible matrix, the
Goemans-Williamson objective is the edge sum of the textbook dot-gap terms `(1 - u_i · u_j) / 2`.
-/
private lemma goemansWilliamsonObjective_eq_sum_dotGap
    (w : Sym2 (Fin n) → ℝ)
    {X U : Matrix (Fin n) (Fin n) ℝ}
    (hDot : ∀ i j, dotProduct (fun k ↦ U k i) (fun k ↦ U k j) = X i j) :
    goemans_williamson_objective (⊤ : SimpleGraph (Fin n)) w X =
      Finset.sum (⊤ : SimpleGraph (Fin n)).edgeFinset fun e ↦
        w e *
          Sym2.lift
            ⟨fun i j : Fin n ↦ (1 - dotProduct (fun k ↦ U k i) (fun k ↦ U k j)) / 2, by
              intro i j
              simp [dotProduct_comm]
            ⟩
            e := by
  -- Normalize the complete-graph objective once so the final comparison can be done edgewise.
  classical
  rw [goemans_williamson_objective_eq_sum, classicalCompleteEdgeFinset_eq]
  refine Finset.sum_congr rfl ?_
  intro e _
  refine Sym2.ind ?_ e
  intro i j
  have hSymm : X j i = X i j := by
    calc
      X j i = dotProduct (fun k ↦ U k j) (fun k ↦ U k i) := by symm; exact hDot j i
      _ = dotProduct (fun k ↦ U k i) (fun k ↦ U k j) := by rw [dotProduct_comm]
      _ = X i j := hDot i j
  -- On each unordered edge, the symmetric matrix term collapses to a single dot product.
  change
    w s(i, j) * (((2 : ℝ) - X i j - X j i) / 4) =
      w s(i, j) * ((1 - dotProduct (fun k ↦ U k i) (fun k ↦ U k j)) / 2)
  rw [hSymm, hDot i j]
  ring

/-- The Gram dot products attached to a feasible witness lie in `[-1, 1]`.
-/
private lemma goemansWilliamsonDot_mem_Icc_of_unitColumnFamily
    {X U : Matrix (Fin n) (Fin n) ℝ}
    (hX : goemans_williamson_feasible X)
    (hDot : ∀ i j, dotProduct (fun k ↦ U k i) (fun k ↦ U k j) = X i j)
    (i j : Fin n) :
    dotProduct (fun k ↦ U k i) (fun k ↦ U k j) ∈ Set.Icc (-1 : ℝ) 1 := by
  -- Transport the feasible edge-term bounds to the corresponding Gram entry.
  have hSymm : X j i = X i j := by
    calc
      X j i = dotProduct (fun k ↦ U k j) (fun k ↦ U k i) := by symm; exact hDot j i
      _ = dotProduct (fun k ↦ U k i) (fun k ↦ U k j) := by rw [dotProduct_comm]
      _ = X i j := hDot i j
  have hEdge := goemansWilliamsonEdgeTerm_mem_Icc_zero_one (hX := hX) i j
  have hLower : 0 ≤ (1 - dotProduct (fun k ↦ U k i) (fun k ↦ U k j)) / 2 := by
    have hLower' : 0 ≤ (2 - X i j - X i j) / 4 := by
      simpa [hSymm] using hEdge.1
    have hRewrite :
        (1 - dotProduct (fun k ↦ U k i) (fun k ↦ U k j)) / 2 =
          (2 - X i j - X i j) / 4 := by
      rw [hDot i j]
      ring
    calc
      0 ≤ (2 - X i j - X i j) / 4 := hLower'
      _ = (1 - dotProduct (fun k ↦ U k i) (fun k ↦ U k j)) / 2 := by
        symm
        exact hRewrite
  have hUpper : (1 - dotProduct (fun k ↦ U k i) (fun k ↦ U k j)) / 2 ≤ 1 := by
    have hUpper' : (2 - X i j - X i j) / 4 ≤ 1 := by
      simpa [hSymm] using hEdge.2
    have hRewrite :
        (1 - dotProduct (fun k ↦ U k i) (fun k ↦ U k j)) / 2 =
          (2 - X i j - X i j) / 4 := by
      rw [hDot i j]
      ring
    calc
      (1 - dotProduct (fun k ↦ U k i) (fun k ↦ U k j)) / 2 =
          (2 - X i j - X i j) / 4 := hRewrite
      _ ≤ 1 := hUpper'
  constructor <;> nlinarith

/-- A Boolean sign pattern contributes `1` exactly on unordered pairs
whose endpoint signs disagree. -/
private lemma boolPattern_maxCutNodeObjective_eq_disagreementSum
    (w : Sym2 (Fin n) → ℝ) (σ : Fin n → Bool) :
    max_cut_node_objective (⊤ : SimpleGraph (Fin n)) w
        (fun i ↦ if σ i then (1 : ℝ) else 0) =
      Finset.sum (⊤ : SimpleGraph (Fin n)).edgeFinset fun e ↦
        w e *
          Sym2.lift
            ⟨fun i j : Fin n ↦ if σ i = σ j then 0 else 1, by
                intro i j
                by_cases hij : σ i = σ j <;> simp [hij, eq_comm]
            ⟩
            e := by
  -- Expand the node objective once and compute the `0/1` edge term by cases on the two signs.
  classical
  rw [max_cut_node_objective_eq_sum, classicalCompleteEdgeFinset_eq]
  refine Finset.sum_congr rfl ?_
  intro e _
  refine Sym2.ind ?_ e
  intro i j
  change
    w s(i, j) *
        ((if σ i then (1 : ℝ) else 0) + (if σ j then 1 else 0) -
          2 * (if σ i then 1 else 0) * (if σ j then 1 else 0)) =
      w s(i, j) * (if σ i = σ j then 0 else 1)
  by_cases hi : σ i
  · by_cases hj : σ j
    · norm_num [hi, hj]
    · norm_num [hi, hj]
  · by_cases hj : σ j
    · norm_num [hi, hj]
    · norm_num [hi, hj]

/-- Every Boolean sign pattern defines a feasible `0/1` max-cut point. -/
private lemma boolPattern_maxCutNodeObjective_mem_values
    (w : Sym2 (Fin n) → ℝ) (σ : Fin n → Bool) :
    max_cut_node_objective (⊤ : SimpleGraph (Fin n)) w
        (fun i ↦ if σ i then (1 : ℝ) else 0) ∈
      max_cut_node_objective_values (⊤ : SimpleGraph (Fin n)) w := by
  -- Register the Boolean indicator assignment as an explicit feasible point of the node model.
  refine ⟨fun i ↦ if σ i then (1 : ℝ) else 0, ?_, rfl⟩
  intro i
  by_cases hi : σ i <;> simp [hi]

/-- On the finite vertex set `Fin n`, the attainable integral max-cut
values form a finite set because every feasible `0/1` assignment comes from a Boolean pattern. -/
private lemma maxCutNodeObjectiveValues_finite
    (w : Sym2 (Fin n) → ℝ) :
    (max_cut_node_objective_values (⊤ : SimpleGraph (Fin n)) w).Finite := by
  classical
  let F : (Fin n → Bool) → ℝ := fun σ ↦
    max_cut_node_objective (⊤ : SimpleGraph (Fin n)) w
      (fun i ↦ if σ i then (1 : ℝ) else 0)
  refine (Set.finite_range F).subset ?_
  intro r hr
  rcases hr with ⟨χ, hχ, rfl⟩
  let σ : Fin n → Bool := fun i ↦ if χ i = 1 then true else false
  refine ⟨σ, ?_⟩
  -- Recover the original feasible assignment by remembering whether each coordinate is `1`.
  have hχ_bool :
      (fun i ↦ if σ i then (1 : ℝ) else 0) = χ := by
    funext i
    rcases hχ i with h0 | h1
    · simp [σ, h0]
    · simp [σ, h1]
  simp [F, hχ_bool]

/-- Averaging Boolean cuts against any probability measure stays below
the integer optimum `z_I`. -/
private lemma averageBooleanCut_le_maxCutIntegerValue
    (w : Sym2 (Fin n) → ℝ) (μ : MeasureTheory.Measure (Fin n → Bool))
    (hμ : μ Set.univ = 1) :
    MeasureTheory.integral μ
        (fun σ ↦ max_cut_node_objective (⊤ : SimpleGraph (Fin n)) w
          (fun i ↦ if σ i then (1 : ℝ) else 0)) ≤
      max_cut_integer_value (⊤ : SimpleGraph (Fin n)) w := by
  classical
  have hfinite : MeasureTheory.IsFiniteMeasure μ := ⟨by simp [hμ]⟩
  let f : (Fin n → Bool) → ℝ := fun σ ↦
    max_cut_node_objective (⊤ : SimpleGraph (Fin n)) w
      (fun i ↦ if σ i then (1 : ℝ) else 0)
  have hf : MeasureTheory.Integrable f μ := by
    -- The Boolean codomain is finite, so every real-valued function on it is integrable.
    exact @MeasureTheory.Integrable.of_finite _ _ _ _ _ _ _ hfinite _
  have hpointwise :
      ∀ σ, f σ ≤ max_cut_integer_value (⊤ : SimpleGraph (Fin n)) w := by
    intro σ
    -- Each Boolean cut value belongs to the finite attainable-value set, so it is below `sSup`.
    rw [max_cut_integer_value_eq_sSup]
    exact le_csSup
      (maxCutNodeObjectiveValues_finite (n := n) w).bddAbove
      (boolPattern_maxCutNodeObjective_mem_values (n := n) w σ)
  calc
    MeasureTheory.integral μ f = (∑ σ, μ.real {σ} • f σ) := by
      rw [MeasureTheory.integral_fintype hf]
    _ = (∑ σ, μ.real {σ} * f σ) := by
      simp [smul_eq_mul]
    _ ≤ (∑ σ, μ.real {σ} * max_cut_integer_value (⊤ : SimpleGraph (Fin n)) w) := by
      refine Finset.sum_le_sum ?_
      intro σ _
      exact mul_le_mul_of_nonneg_left (hpointwise σ) ENNReal.toReal_nonneg
    _ = MeasureTheory.integral μ (fun _ : Fin n → Bool ↦
          max_cut_integer_value (⊤ : SimpleGraph (Fin n)) w) := by
      symm
      rw [MeasureTheory.integral_fintype (MeasureTheory.integrable_const_iff.2 (Or.inr hfinite))]
      simp [smul_eq_mul]
    _ = max_cut_integer_value (⊤ : SimpleGraph (Fin n)) w := by
      rw [MeasureTheory.integral_const]
      have hμ_real : μ.real Set.univ = 1 := by
        simp [MeasureTheory.measureReal_def, hμ]
      rw [hμ_real]
      simp

/-- After pushing the Gaussian through the sign map, the expected cut
value is an edgewise sum of Boolean disagreement probabilities. -/
private lemma gaussianRoundedCutIntegral_eq_weightedDisagreementProbSum
    (w : Sym2 (Fin n) → ℝ)
    (U : Matrix (Fin n) (Fin n) ℝ) :
    let signPattern :
        EuclideanSpace ℝ (Fin n) → Fin n → Bool :=
      fun g v ↦ 0 < dotProduct g (fun k ↦ U k v)
    let μ : MeasureTheory.Measure (Fin n → Bool) :=
      (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n))).map signPattern
    MeasureTheory.integral μ
        (fun σ ↦ max_cut_node_objective (⊤ : SimpleGraph (Fin n)) w
          (fun i ↦ if σ i then (1 : ℝ) else 0)) =
      Finset.sum (⊤ : SimpleGraph (Fin n)).edgeFinset fun e ↦
        w e *
          Sym2.lift
            ⟨fun i j : Fin n ↦
                μ.real {σ | σ i ≠ σ j}, by
                  intro i j
                  change μ.real ({σ : Fin n → Bool | σ i ≠ σ j}) =
                    μ.real {σ : Fin n → Bool | σ j ≠ σ i}
                  congr 1
                  ext σ
                  simp [ne_comm]
            ⟩
            e := by
  classical
  let signPattern :
      EuclideanSpace ℝ (Fin n) → Fin n → Bool :=
    fun g v ↦ 0 < dotProduct g (fun k ↦ U k v)
  let μ : MeasureTheory.Measure (Fin n → Bool) :=
    (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n))).map signPattern
  let disagreementTerm : Sym2 (Fin n) → ℝ :=
    Sym2.lift
      ⟨fun i j : Fin n ↦ μ.real {σ | σ i ≠ σ j}, by
          intro i j
          change μ.real ({σ : Fin n → Bool | σ i ≠ σ j}) =
            μ.real {σ : Fin n → Bool | σ j ≠ σ i}
          congr 1
          ext σ
          simp [ne_comm]
      ⟩
  have hmain :
      MeasureTheory.integral μ
          (fun σ ↦ max_cut_node_objective (⊤ : SimpleGraph (Fin n)) w
            (fun i ↦ if σ i then (1 : ℝ) else 0)) =
        Finset.sum (⊤ : SimpleGraph (Fin n)).edgeFinset fun e ↦
          w e * disagreementTerm e := by
    have hInt :
        MeasureTheory.Integrable
          (fun σ ↦ max_cut_node_objective (⊤ : SimpleGraph (Fin n)) w
            (fun i ↦ if σ i then (1 : ℝ) else 0)) μ := by
      -- The Boolean codomain is finite, so the rounded-cut value is automatically integrable.
      exact MeasureTheory.Integrable.of_finite
    rw [MeasureTheory.integral_fintype hInt]
    simp_rw [boolPattern_maxCutNodeObjective_eq_disagreementSum, smul_eq_mul]
    -- Exchange the finite sum over sign patterns with the finite sum over edges.
    calc
      Finset.sum Finset.univ (fun σ : Fin n → Bool ↦
          μ.real {σ} *
            Finset.sum (⊤ : SimpleGraph (Fin n)).edgeFinset
              (fun e ↦
                w e *
                  Sym2.lift
                    ⟨fun i j : Fin n ↦ if σ i = σ j then 0 else 1, by
                        intro i j
                        by_cases hij : σ i = σ j <;> simp [hij, eq_comm]
                    ⟩
                    e)) =
          Finset.sum Finset.univ (fun σ : Fin n → Bool ↦
            Finset.sum (⊤ : SimpleGraph (Fin n)).edgeFinset (fun e ↦
              μ.real {σ} *
                (w e *
                  Sym2.lift
                    ⟨fun i j : Fin n ↦ if σ i = σ j then 0 else 1, by
                        intro i j
                        by_cases hij : σ i = σ j <;> simp [hij, eq_comm]
                    ⟩
                    e))) := by
        refine Finset.sum_congr rfl ?_
        intro σ _
        rw [Finset.mul_sum]
      _ =
          Finset.sum (⊤ : SimpleGraph (Fin n)).edgeFinset fun e ↦
            Finset.sum Finset.univ (fun σ : Fin n → Bool ↦
              μ.real {σ} *
                (w e *
                  Sym2.lift
                    ⟨fun i j : Fin n ↦ if σ i = σ j then 0 else 1, by
                        intro i j
                        by_cases hij : σ i = σ j <;> simp [hij, eq_comm]
                    ⟩
                    e)) := by
        rw [Finset.sum_comm]
      _ =
          Finset.sum (⊤ : SimpleGraph (Fin n)).edgeFinset fun e ↦
            w e * Finset.sum Finset.univ (fun σ : Fin n → Bool ↦
                μ.real {σ} *
                  Sym2.lift
                    ⟨fun i j : Fin n ↦ if σ i = σ j then 0 else 1, by
                        intro i j
                        by_cases hij : σ i = σ j <;> simp [hij, eq_comm]
                    ⟩
                    e) := by
        refine Finset.sum_congr rfl ?_
        intro e _
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro σ _
        ring
      _ = Finset.sum (⊤ : SimpleGraph (Fin n)).edgeFinset (fun e ↦
            w e * disagreementTerm e) := by
        refine Finset.sum_congr rfl ?_
        intro e _
        refine Sym2.ind ?_ e
        intro i j
        change
          w s(i, j) *
              (∑ σ : Fin n → Bool, μ.real {σ} * (if σ i = σ j then 0 else 1)) =
            w s(i, j) * μ.real {σ : Fin n → Bool | σ i ≠ σ j}
        congr 1
        -- Collapse the finite Boolean sum back to the pushed-forward disagreement measure.
        calc
          ∑ σ : Fin n → Bool, μ.real {σ} * (if σ i = σ j then 0 else 1) =
              ∑ σ : Fin n → Bool,
                {σ : Fin n → Bool | σ i ≠ σ j}.indicator (fun τ ↦ μ.real {τ}) σ := by
            refine Finset.sum_congr rfl ?_
            intro σ _
            by_cases hij : σ i = σ j <;> simp [Set.indicator, hij]
          _ =
              ∑' σ : Fin n → Bool,
                {σ : Fin n → Bool | σ i ≠ σ j}.indicator (fun τ ↦ μ.real {τ}) σ := by
            rw [tsum_fintype]
          _ = μ.real {σ : Fin n → Bool | σ i ≠ σ j} := by
            have hindicator :
                (∑ σ : Fin n → Bool,
                    {σ : Fin n → Bool | σ i ≠ σ j}.indicator (fun τ ↦ μ.real {τ}) σ) =
                  Finset.sum (Finset.univ.filter fun σ : Fin n → Bool ↦ σ i ≠ σ j)
                    (fun σ ↦ μ.real {σ}) := by
              symm
              rw [Finset.sum_filter]
              refine Finset.sum_congr rfl ?_
              intro σ _
              by_cases hij : σ i ≠ σ j <;> simp [Set.indicator, hij]
            have hdisagreement_measurable :
                MeasurableSet {σ : Fin n → Bool | σ i ≠ σ j} := by
              exact (Set.toFinite {σ : Fin n → Bool | σ i ≠ σ j}).measurableSet
            calc
              ∑' σ : Fin n → Bool,
                  {σ : Fin n → Bool | σ i ≠ σ j}.indicator (fun τ ↦ μ.real {τ}) σ =
                  Finset.sum (Finset.univ.filter fun σ : Fin n → Bool ↦ σ i ≠ σ j)
                    (fun σ ↦ μ.real {σ}) := by
                rw [tsum_fintype]
                exact hindicator
              _ = μ.real ((Finset.univ.filter fun σ : Fin n → Bool ↦ σ i ≠ σ j) :
                    Set (Fin n → Bool)) := by
                exact MeasureTheory.sum_measureReal_singleton (μ := μ) _
              _ = μ.real {σ : Fin n → Bool | σ i ≠ σ j} := by
                congr 1
                ext σ
                simp
  change MeasureTheory.integral μ
      (fun σ ↦ max_cut_node_objective (⊤ : SimpleGraph (Fin n)) w
        (fun i ↦ if σ i then (1 : ℝ) else 0)) =
    Finset.sum (⊤ : SimpleGraph (Fin n)).edgeFinset fun e ↦
      w e *
        Sym2.lift
          ⟨fun i j : Fin n ↦ μ.real {σ | σ i ≠ σ j}, by
              intro i j
              change μ.real ({σ : Fin n → Bool | σ i ≠ σ j}) =
                μ.real {σ : Fin n → Bool | σ j ≠ σ i}
              congr 1
              ext σ
              simp [ne_comm]
          ⟩
          e
  simpa [disagreementTerm] using hmain

/-- The expected cut value from Gaussian sign rounding is the weighted `arccos / π` edge sum. -/
lemma gaussianRoundedCutIntegral_eq_weightedArccosSum
    (w : Sym2 (Fin n) → ℝ)
    (U : Matrix (Fin n) (Fin n) ℝ)
    (hUnit : ∀ i, dotProduct (fun k ↦ U k i) (fun k ↦ U k i) = 1) :
    let signPattern :
        EuclideanSpace ℝ (Fin n) → Fin n → Bool :=
      fun g v ↦ 0 < dotProduct g (fun k ↦ U k v)
    let μ : MeasureTheory.Measure (Fin n → Bool) :=
      (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n))).map signPattern
    MeasureTheory.integral μ
        (fun σ ↦ max_cut_node_objective (⊤ : SimpleGraph (Fin n)) w
          (fun i ↦ if σ i then (1 : ℝ) else 0)) =
      Finset.sum (⊤ : SimpleGraph (Fin n)).edgeFinset fun e ↦
        w e *
          Sym2.lift
            ⟨fun i j : Fin n ↦
                Real.arccos (dotProduct (fun k ↦ U k i) (fun k ↦ U k j)) / Real.pi, by
                  intro i j
                  simp [dotProduct_comm]
            ⟩
            e := by
  classical
  let signPattern :
      EuclideanSpace ℝ (Fin n) → Fin n → Bool :=
    fun g v ↦ 0 < dotProduct g (fun k ↦ U k v)
  let μ : MeasureTheory.Measure (Fin n → Bool) :=
    (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n))).map signPattern
  have hsignPattern_measurable : Measurable signPattern := by
    -- Each Boolean coordinate is the indicator of a measurable half-space.
    refine Measurable.of_eval ?_
    intro v
    refine measurable_to_bool ?_
    have hdot_continuous :
        Continuous (fun g : EuclideanSpace ℝ (Fin n) ↦
          dotProduct g (fun k ↦ U k v)) := by
      fun_prop
    simpa [signPattern, Set.preimage] using
      (isOpen_lt continuous_const hdot_continuous).measurableSet
  have hmain :
      MeasureTheory.integral μ
          (fun σ ↦ max_cut_node_objective (⊤ : SimpleGraph (Fin n)) w
            (fun i ↦ if σ i then (1 : ℝ) else 0)) =
        Finset.sum (⊤ : SimpleGraph (Fin n)).edgeFinset fun e ↦
          w e *
            Sym2.lift
              ⟨fun i j : Fin n ↦
                  Real.arccos (dotProduct (fun k ↦ U k i) (fun k ↦ U k j)) / Real.pi, by
                    intro i j
                    simp [dotProduct_comm]
              ⟩
              e := by
    calc
      MeasureTheory.integral μ
          (fun σ ↦ max_cut_node_objective (⊤ : SimpleGraph (Fin n)) w
            (fun i ↦ if σ i then (1 : ℝ) else 0)) =
          Finset.sum (⊤ : SimpleGraph (Fin n)).edgeFinset fun e ↦
            w e *
              Sym2.lift
                ⟨fun i j : Fin n ↦
                    μ.real {σ | σ i ≠ σ j}, by
                      intro i j
                      change μ.real ({σ : Fin n → Bool | σ i ≠ σ j}) =
                        μ.real {σ : Fin n → Bool | σ j ≠ σ i}
                      congr 1
                      ext σ
                      simp [ne_comm]
                ⟩
                e := by
        exact gaussianRoundedCutIntegral_eq_weightedDisagreementProbSum (n := n) w U
      _ =
          Finset.sum (⊤ : SimpleGraph (Fin n)).edgeFinset fun e ↦
            w e *
              Sym2.lift
                ⟨fun i j : Fin n ↦
                    Real.arccos (dotProduct (fun k ↦ U k i) (fun k ↦ U k j)) / Real.pi, by
                      intro i j
                      simp [dotProduct_comm]
                ⟩
                e := by
        refine Finset.sum_congr rfl ?_
        intro e _
        refine Sym2.ind ?_ e
        intro i j
        change
          w s(i, j) * μ.real {σ : Fin n → Bool | σ i ≠ σ j} =
            w s(i, j) *
              (Real.arccos (dotProduct (fun k ↦ U k i) (fun k ↦ U k j)) / Real.pi)
        congr 1
        let uCol : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun k ↦ U k i)
        let vCol : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun k ↦ U k j)
        have hdisagreement_measurable :
            MeasurableSet {σ : Fin n → Bool | σ i ≠ σ j} := by
          exact (Set.toFinite {σ : Fin n → Bool | σ i ≠ σ j}).measurableSet
        have huCol : dotProduct uCol uCol = 1 := by
          simpa [uCol] using hUnit i
        have hvCol : dotProduct vCol vCol = 1 := by
          simpa [vCol] using hUnit j
        have hpreimage :
            signPattern ⁻¹' {σ : Fin n → Bool | σ i ≠ σ j} =
              {g : EuclideanSpace ℝ (Fin n) |
                (0 < dotProduct g (fun k ↦ U k i)) ≠
                  (0 < dotProduct g (fun k ↦ U k j))} := by
          ext g
          simp [signPattern]
        -- Push the disagreement event back through the sign map and invoke the pairwise lemma.
        calc
          μ.real {σ : Fin n → Bool | σ i ≠ σ j} =
              (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n))).real
                (signPattern ⁻¹' {σ : Fin n → Bool | σ i ≠ σ j}) := by
            simpa [μ] using
              (MeasureTheory.map_measureReal_apply
                (μ := ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n)))
                hsignPattern_measurable
                (s := {σ : Fin n → Bool | σ i ≠ σ j}) hdisagreement_measurable)
          _ =
              (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n))).real
                {g : EuclideanSpace ℝ (Fin n) |
                  (0 < dotProduct g (fun k ↦ U k i)) ≠
                    (0 < dotProduct g (fun k ↦ U k j))} := by
            rw [hpreimage]
          _ =
              Real.arccos (dotProduct (fun k ↦ U k i) (fun k ↦ U k j)) / Real.pi := by
            simpa [uCol, vCol] using
              (ProbabilityTheory.stdGaussian_signDisagreement_eq_arccos_div_pi
                (n := n) uCol vCol huCol hvCol)
  change MeasureTheory.integral μ
      (fun σ ↦ max_cut_node_objective (⊤ : SimpleGraph (Fin n)) w
        (fun i ↦ if σ i then (1 : ℝ) else 0)) =
    Finset.sum (⊤ : SimpleGraph (Fin n)).edgeFinset fun e ↦
      w e *
        Sym2.lift
          ⟨fun i j : Fin n ↦
              Real.arccos (dotProduct (fun k ↦ U k i) (fun k ↦ U k j)) / Real.pi, by
                intro i j
                simp [dotProduct_comm]
          ⟩
          e
  exact hmain

/-- The weighted `arccos / π` sum for unit columns is bounded by the maximum cut value. -/
lemma weightedArccosSum_le_maxCutIntegerValue_of_unitColumnFamily
    (w : Sym2 (Fin n) → ℝ) (U : Matrix (Fin n) (Fin n) ℝ)
    (hUnit : ∀ i, dotProduct (fun k ↦ U k i) (fun k ↦ U k i) = 1) :
    (Finset.sum (⊤ : SimpleGraph (Fin n)).edgeFinset fun e ↦
      w e *
        Sym2.lift
          ⟨fun i j : Fin n ↦
              Real.arccos (dotProduct (fun k ↦ U k i) (fun k ↦ U k j)) / Real.pi, by
                intro i j
                simp [dotProduct_comm]
          ⟩
          e) ≤
      max_cut_integer_value (⊤ : SimpleGraph (Fin n)) w := by
  -- Package the Gaussian sign rounding into a probability measure on Boolean cuts.
  let signPattern :
      EuclideanSpace ℝ (Fin n) → Fin n → Bool :=
    fun g v ↦ 0 < dotProduct g (fun k ↦ U k v)
  let μ : MeasureTheory.Measure (Fin n → Bool) :=
    (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n))).map signPattern
  have hsignPattern_measurable : Measurable signPattern := by
    refine Measurable.of_eval ?_
    intro v
    refine measurable_to_bool ?_
    have hdot_continuous :
        Continuous (fun g : EuclideanSpace ℝ (Fin n) ↦
          dotProduct g (fun k ↦ U k v)) := by
      fun_prop
    simpa [signPattern, Set.preimage] using
      (isOpen_lt continuous_const hdot_continuous).measurableSet
  have hμ : μ Set.univ = 1 := by
    -- The pushforward of the standard Gaussian is still a probability measure.
    dsimp [μ]
    rw [MeasureTheory.Measure.map_apply hsignPattern_measurable MeasurableSet.univ]
    simp
  have hAverage :
      MeasureTheory.integral μ
          (fun σ ↦ max_cut_node_objective (⊤ : SimpleGraph (Fin n)) w
            (fun i ↦ if σ i then (1 : ℝ) else 0)) ≤
        max_cut_integer_value (⊤ : SimpleGraph (Fin n)) w :=
    averageBooleanCut_le_maxCutIntegerValue (n := n) w μ hμ
  -- Rewrite the rounded-cut expectation as the weighted `arccos / π` sum.
  simpa [μ, signPattern] using
    (gaussianRoundedCutIntegral_eq_weightedArccosSum (n := n) w U hUnit).symm.le.trans hAverage

/-- For nonnegative weights on the complete graph, a single factor strictly larger than
`0.87856` scales every feasible Goemans–Williamson objective to at most the integer max-cut
optimum. -/
lemma exists_strict_approximation_factor
    (w : Sym2 (Fin n) → ℝ)
    (h_nonneg : ∀ e, 0 ≤ w e) :
    ∃ β : ℝ,
      (87856 : ℝ) / 100000 < β ∧
        ∀ {X : Matrix (Fin n) (Fin n) ℝ}, goemans_williamson_feasible X →
          β * goemans_williamson_objective (⊤ : SimpleGraph (Fin n)) w X ≤
            max_cut_integer_value (⊤ : SimpleGraph (Fin n)) w := by
  -- Route correction: the averaging layer is now separated from the geometric and scalar frontiers.
  -- This proof only assembles the already established Gram bridge and objective normalization with
  -- the two remaining source-facing ingredients `weightedArccosSum_le_maxCutIntegerValue...` and
  -- `Real.exists_pos_arccos_margin`.
  rcases Real.exists_pos_arccos_margin with ⟨ε, hε_pos, hGap⟩
  let β : ℝ := (87856 : ℝ) / 100000 + ε
  refine ⟨β, ?_, ?_⟩
  · -- The positive gap makes the coefficient strictly larger than `0.87856`.
    dsimp [β]
    linarith
  · intro X hX
    rcases existsUnitVectorFamilyOfGoemansWilliamsonFeasible (n := n) hX with ⟨U, hDot, hUnit⟩
    let gapTerm : Sym2 (Fin n) → ℝ :=
      Sym2.lift
        ⟨fun i j : Fin n ↦ (1 - dotProduct (fun k ↦ U k i) (fun k ↦ U k j)) / 2, by
            intro i j
            simp [dotProduct_comm]
        ⟩
    let arccosTerm : Sym2 (Fin n) → ℝ :=
      Sym2.lift
        ⟨fun i j : Fin n ↦
            Real.arccos (dotProduct (fun k ↦ U k i) (fun k ↦ U k j)) / Real.pi, by
              intro i j
              simp [dotProduct_comm]
        ⟩
    have hObj :
        goemans_williamson_objective (⊤ : SimpleGraph (Fin n)) w X =
          Finset.sum (⊤ : SimpleGraph (Fin n)).edgeFinset fun e ↦
            w e * gapTerm e := by
      -- Re-express the SDP objective using the Gram columns of the feasible witness.
      simpa [gapTerm] using goemansWilliamsonObjective_eq_sum_dotGap (n := n) w hDot
    have hArccos :
        (Finset.sum (⊤ : SimpleGraph (Fin n)).edgeFinset fun e ↦
            w e * arccosTerm e) ≤
          max_cut_integer_value (⊤ : SimpleGraph (Fin n)) w := by
      -- Gaussian rounding bounds the weighted arccosine sum by the integer optimum.
      simpa [arccosTerm] using
        weightedArccosSum_le_maxCutIntegerValue_of_unitColumnFamily (n := n) w U hUnit
    have hCompare :
        β * goemans_williamson_objective (⊤ : SimpleGraph (Fin n)) w X ≤
          Finset.sum (⊤ : SimpleGraph (Fin n)).edgeFinset fun e ↦
            w e * arccosTerm e := by
      -- Apply the scalar gap edgewise and sum against the nonnegative weights.
      rw [hObj]
      calc
        β * Finset.sum (⊤ : SimpleGraph (Fin n)).edgeFinset (fun e ↦ w e * gapTerm e) =
            Finset.sum (⊤ : SimpleGraph (Fin n)).edgeFinset fun e ↦ β * (w e * gapTerm e) := by
              rw [Finset.mul_sum]
        _ = Finset.sum (⊤ : SimpleGraph (Fin n)).edgeFinset fun e ↦ w e * (β * gapTerm e) := by
              refine Finset.sum_congr rfl ?_
              intro e _
              ring
        _ ≤ Finset.sum (⊤ : SimpleGraph (Fin n)).edgeFinset fun e ↦ w e * arccosTerm e := by
              refine Finset.sum_le_sum ?_
              intro e _
              refine Sym2.ind ?_ e
              intro i j
              have hDotMem :
                  dotProduct (fun k ↦ U k i) (fun k ↦ U k j) ∈ Set.Icc (-1 : ℝ) 1 :=
                goemansWilliamsonDot_mem_Icc_of_unitColumnFamily (n := n) hX hDot i j
              have hScalar :
                  β * ((1 - dotProduct (fun k ↦ U k i) (fun k ↦ U k j)) / 2) ≤
                    Real.arccos (dotProduct (fun k ↦ U k i) (fun k ↦ U k j)) / Real.pi := by
                simpa [β] using hGap
                  (dotProduct (fun k ↦ U k i) (fun k ↦ U k j)) hDotMem
              have hw : 0 ≤ w s(i, j) := h_nonneg _
              -- Push the scalar comparison through the edge weight.
              simpa [gapTerm, arccosTerm, β, mul_assoc, mul_left_comm, mul_comm] using
                mul_le_mul_of_nonneg_left hScalar hw
    exact hCompare.trans hArccos

/-- For nonnegative unordered-pair weights on the complete graph, the ratio of the integer
max-cut optimum to the positive Goemans–Williamson semidefinite optimum exceeds `0.87856`. -/
theorem maxCut_ratio_gt_of_nonneg
    (w : Sym2 (Fin n) → ℝ)
    (h_nonneg : ∀ e, 0 ≤ w e)
    (hsdp_pos : 0 < goemans_williamson_value (⊤ : SimpleGraph (Fin n)) w) :
    max_cut_integer_value (⊤ : SimpleGraph (Fin n)) w /
        goemans_williamson_value (⊤ : SimpleGraph (Fin n)) w >
      (87856 : ℝ) / 100000 := by
  -- Apply the uniform bound on feasible objectives to the positive SDP optimum.
  rcases exists_strict_approximation_factor
      (n := n) w h_nonneg with ⟨β, hβ, hScaled⟩
  exact goemansWilliamsonRatioLowerBound_of_pointwiseApprox
    (n := n) w hβ (fun {X} hX ↦ hScaled hX) hsdp_pos

/-- For a symmetric entrywise nonnegative complete-graph weight matrix with positive
Goemans–Williamson semidefinite optimum, the ratio of the integer optimum to the semidefinite
optimum exceeds `0.87856`. Both optima use the induced unordered-pair weight, which agrees with
the original entries on graph edges. -/
theorem maxCut_ratio_gt_of_matrix
    (w : Matrix (Fin n) (Fin n) ℝ)
    (h_symm : w.IsSymm)
    (h_nonneg : ∀ i j, 0 ≤ w i j)
    (hsdp_pos :
      0 < goemans_williamson_value (⊤ : SimpleGraph (Fin n)) (Matrix.toSym2Weight w)) :
    max_cut_integer_value (⊤ : SimpleGraph (Fin n)) (Matrix.toSym2Weight w) /
        goemans_williamson_value (⊤ : SimpleGraph (Fin n)) (Matrix.toSym2Weight w) >
      (87856 : ℝ) / 100000 := by
  exact maxCut_ratio_gt_of_nonneg
    (Matrix.toSym2Weight w) (Matrix.toSym2Weight_nonneg_of_isSymm w h_symm h_nonneg) hsdp_pos

end SimpleGraph.GoemansWilliamson
