import FirstOrderMethodsOptimization_Beck_2017.Chap05.Lemma_5_7
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Definition_6_10
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Theorem_6_3
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Theorem_6_6
import FirstOrderMethodsOptimization_Beck_2017.Chap14.Algorithm_14_3
import FirstOrderMethodsOptimization_Beck_2017.Chap14.Lemma_14_3
import FirstOrderMethodsOptimization_Beck_2017.MergeRecovery.Chap06.Theorem_6_30
import FirstOrderMethodsOptimization_Beck_2017.MergeRecovery.Chap11.Definition_11_4
import FirstOrderMethodsOptimization_Beck_2017.MergeRecovery.Chap11.Lemma_11_3
import ReasLib.MergeRecovery.PrivateAccess

noncomputable section

universe v

open scoped Gradient

section

variable {Ei : Fin 2 → Type v}

/- `Lemma 14.3` is `source-facing`: its public step data are the exact alternating-minimization
half-step `x^{k+1/2}` and next iterate `x^{k+1}` from the Chapter 14 Gauss-Seidel minimization
rule, not a Chapter 11 prox-gradient update map.

This file now reuses the canonical Chapter 11/14 owners from `Chap11.Definition_11_4` and
`Chap14.Algorithm_14_3` directly. Its local API is therefore limited to the genuinely
Lemma 14.3-specific two-block bridges needed to compare each exact alternating-minimization
subproblem with the corresponding one-block prox-gradient candidate. -/

section LocalSupport

variable [∀ i, NormedAddCommGroup (Ei i)]

/- Helper for Lemma 14.3: a zero block displacement leaves the ambient point unchanged. -/
end LocalSupport

section Comparison

variable {f : ((i : Fin 2) → Ei i) → EReal} {g : (i : Fin 2) → Ei i → EReal}
variable {block_gradient : (i : Fin 2) → ((j : Fin 2) → Ei j) → Ei i}
variable {XStar : Set ((i : Fin 2) → Ei i)} {FOpt : ℝ}
variable {Li : (i : Fin 2) → PosReal}

local notation "F" => composite_model_objective f (separableSum g)

variable {xk : effective_domain (separableSum g)} {xNext : (i : Fin 2) → Ei i}

local notation "xHalf" => alternating_minimization_partial_state xk xNext 0 (xNext 0)

/- Helper for Lemma 14.3: in the first subproblem of a two-block cycle, the Chapter 14 mixed
state is just the direct update of the first coordinate. -/
section UpdateSupport

variable [∀ i, NormedAddCommGroup (Ei i)]

/- Helper for Lemma 14.3: two successive updates of the same block add their displacements. -/
end UpdateSupport

section AlternatingStep

variable [∀ i, NormedAddCommGroup (Ei i)] [∀ i, NormedSpace ℝ (Ei i)]
variable (hstep : IsAlternatingMinimizationCompositeStep f g xk xNext)

/- Helper for Lemma 14.3: the exact first-block minimizer beats every first-block competitor in
the full composite objective. -/
end AlternatingStep

section SufficientDecrease

variable [∀ i, NormedAddCommGroup (Ei i)] [∀ i, InnerProductSpace ℝ (Ei i)]

-- Proof sketch: since `xNext 0` is an exact minimizer of the first frozen-block subproblem,
-- `F xHalf` is at most the value at any competitor, in particular the first-block prox-gradient
-- candidate from Lemma 11.3. Applying
-- `block_partial_gradient_sufficient_decrease_of_block_lipschitz` to the current iterate `xk`
-- and block `0` then yields the displayed lower bound.
/- First sufficient-decrease estimate for Lemma 14.3: if
`hcore : IsBlockProximalGradientProblem f g block_gradient XStar FOpt Li`
supplies the Chapter 11 blockwise derivative and Lipschitz clauses extracted from the two-block
Assumption 14.12 setting, then the decrease from `x^k` to the exact half-step `x^{k+1/2}` is
bounded below by the squared first-block gradient mapping. -/
theorem source0_alternating_minimization_two_block_half_step_sufficient_decrease
    [ProperSpace (Ei 0)]
    (hstep : IsAlternatingMinimizationCompositeStep f g xk xNext)
    (hcore : IsBlockProximalGradientProblem f g block_gradient XStar FOpt Li) :
    F xk - F xHalf ≥
      ((((1 : ℝ) / (2 * (Li 0 : ℝ))) *
          ‖G[Li 0; hcore] xk 0‖ ^ (2 : ℕ) : ℝ) : EReal) := by
  let xPg : (j : Fin 2) → Ei j :=
    block_coordinate_update
      (xk : (j : Fin 2) → Ei j)
      0
      (T[Li 0; hcore] (xk : (j : Fin 2) → Ei j) 0 - (xk : (j : Fin 2) → Ei j) 0)
  let c : EReal :=
    ((((1 : ℝ) / (2 * (Li 0 : ℝ))) *
        ‖G[Li 0; hcore] (xk : (j : Fin 2) → Ei j) 0‖ ^ (2 : ℕ) : ℝ) : EReal)
  have hconvex : Convex ℝ (effective_domain f) := by
    intro x hx y hy a b ha hb hab
    simpa using
      hstep.toIsAlternatingMinimizationCompositeModel.f_effective_domain_convex
        hx hy ha hb hab
  -- First compare the exact half-step with the Chapter 11 prox-gradient candidate at block `0`.
  have hcandidate : F xHalf ≤ F xPg := by
    calc
      F xHalf ≤
          F (Function.update (xk : (j : Fin 2) → Ei j) 0
            (T[Li 0; hcore] (xk : (j : Fin 2) → Ei j) 0)) :=
        first_block_exact_step_le_candidate hstep (T[Li 0; hcore] (xk : (j : Fin 2) → Ei j) 0)
      _ = F xPg := by
        simp [xPg, block_coordinate_update_eq_update_target]
  -- Then import the one-block sufficient-decrease bound for the prox-gradient candidate.
  have hprox : F xk - F xPg ≥ c := by
    simpa [xPg, c] using!
      IsBlockProximalGradientProblem.source0_block_partial_gradient_sufficient_decrease_of_block_lipschitz
        (hproblem := hcore)
        (hf_effective_domain_convex := hconvex)
        (i := (0 : Fin 2))
        (M := Li 0)
        (h_block_gradient_lipschitz := fun x d hx hxd ↦ by
          simpa using hcore.block_partial_gradient_lipschitz 0 hx hxd)
        xk
  have hxHalf_eff : xHalf ∈ effective_domain (separableSum g) :=
    half_step_mem_effective_domain hstep
  have hxHalf_int : xHalf ∈ interior (effective_domain f) :=
    hcore.mem_interior_effective_domain_of_mem_g_effective_domain hxHalf_eff
  have hF_xHalf_ne_bot : F xHalf ≠ ⊥ := by
    rw [composite_model_objective_apply, EReal.add_ne_bot_iff]
    exact ⟨hcore.f_ne_bot xHalf, (separableSum_proper g hcore.block_g_proper).ne_bot xHalf⟩
  have hF_xHalf_ne_top : F xHalf ≠ ⊤ := by
    rw [composite_model_objective_apply]
    exact
      EReal.add_ne_top
        (mem_effective_domain.mp (interior_subset hxHalf_int)).ne
        (mem_effective_domain.mp hxHalf_eff).ne
  -- Replace the prox-gradient comparison point by the exact half-step in the additive form.
  have hadd : c + F xHalf ≤ F xk := by
    calc
      c + F xHalf ≤ c + F xPg := by
        simpa [add_assoc, add_left_comm, add_comm] using add_le_add_right hcandidate c
      _ ≤ F xk := EReal.add_le_of_le_sub hprox
  have hresult : c ≤ F xk - F xHalf :=
    (EReal.le_sub_iff_add_le (Or.inl hF_xHalf_ne_bot) (Or.inl hF_xHalf_ne_top)).2 hadd
  simpa [c]
    using hresult

-- Proof sketch: now compare the exact second-block minimizer `xNext 1` against the second-block
-- prox-gradient candidate starting from the exact half-step `xHalf`. Since `xNext 1` minimizes
-- the second frozen-block objective, `F xNext` is no larger than the prox-gradient comparison
-- value. Apply the Chapter 11 one-block sufficient-decrease estimate at `xHalf` and block `1`.
/- Second sufficient-decrease estimate for Lemma 14.3: under the same canonical
block-proximal-gradient owner `hcore`, the decrease from the exact half-step `x^{k+1/2}` to the
exact next iterate `x^{k+1}` is bounded below by the squared second-block gradient mapping. -/
theorem source0_alternating_minimization_two_block_next_step_sufficient_decrease
    [ProperSpace (Ei 1)]
    (hstep : IsAlternatingMinimizationCompositeStep f g xk xNext)
    (hcore : IsBlockProximalGradientProblem f g block_gradient XStar FOpt Li) :
    F xHalf - F xNext ≥
      ((((1 : ℝ) / (2 * (Li 1 : ℝ))) *
          ‖G[Li 1; hcore] xHalf 1‖ ^ (2 : ℕ) : ℝ) : EReal) := by
  let xPg : (j : Fin 2) → Ei j :=
    block_coordinate_update xHalf 1 (T[Li 1; hcore] xHalf 1 - xHalf 1)
  let c : EReal :=
    ((((1 : ℝ) / (2 * (Li 1 : ℝ))) *
        ‖G[Li 1; hcore] xHalf 1‖ ^ (2 : ℕ) : ℝ) : EReal)
  have hconvex : Convex ℝ (effective_domain f) := by
    intro x hx y hy a b ha hb hab
    simpa using
      hstep.toIsAlternatingMinimizationCompositeModel.f_effective_domain_convex
        hx hy ha hb hab
  have hxHalf_eff : xHalf ∈ effective_domain (separableSum g) :=
    half_step_mem_effective_domain hstep
  -- Compare the exact second-block step with the Chapter 11 prox-gradient candidate at `xHalf`.
  have hcandidate : F xNext ≤ F xPg := by
    calc
      F xNext ≤ F (Function.update xHalf 1 (T[Li 1; hcore] xHalf 1)) :=
        second_block_exact_step_le_candidate hstep (T[Li 1; hcore] xHalf 1)
      _ = F xPg := by
        simp [xPg, block_coordinate_update_eq_update_target]
  have hprox : F xHalf - F xPg ≥ c := by
    simpa [xPg, c] using!
      IsBlockProximalGradientProblem.source0_block_partial_gradient_sufficient_decrease_of_block_lipschitz
        (hproblem := hcore)
        (hf_effective_domain_convex := hconvex)
        (i := (1 : Fin 2))
        (M := Li 1)
        (h_block_gradient_lipschitz := fun x d hx hxd ↦ by
          simpa using hcore.block_partial_gradient_lipschitz 1 hx hxd)
        ⟨xHalf, hxHalf_eff⟩
  have hxHalf_int : xHalf ∈ interior (effective_domain f) :=
    hcore.mem_interior_effective_domain_of_mem_g_effective_domain hxHalf_eff
  have hF_xNext_ne_bot : F xNext ≠ ⊥ := by
    rw [composite_model_objective_apply, EReal.add_ne_bot_iff]
    exact ⟨hcore.f_ne_bot xNext, (separableSum_proper g hcore.block_g_proper).ne_bot xNext⟩
  have hF_xHalf_ne_top : F xHalf ≠ ⊤ := by
    rw [composite_model_objective_apply]
    exact
      EReal.add_ne_top
        (mem_effective_domain.mp (interior_subset hxHalf_int)).ne
        (mem_effective_domain.mp hxHalf_eff).ne
  have hF_xNext_ne_top : F xNext ≠ ⊤ := by
    exact ne_of_lt (lt_of_le_of_lt (second_block_exact_step_le_candidate hstep (xHalf 1))
      (by simpa using (lt_top_iff_ne_top.mpr hF_xHalf_ne_top)))
  -- Convert the prox-gradient decrease into the exact-step decrease in additive form.
  have hadd : c + F xNext ≤ F xHalf := by
    calc
      c + F xNext ≤ c + F xPg := by
        simpa [add_assoc, add_left_comm, add_comm] using add_le_add_right hcandidate c
      _ ≤ F xHalf := EReal.add_le_of_le_sub hprox
  have hresult : c ≤ F xHalf - F xNext :=
    (EReal.le_sub_iff_add_le (Or.inl hF_xNext_ne_bot) (Or.inl hF_xNext_ne_top)).2 hadd
  simpa [c]
    using hresult

-- Proof sketch: package the two source inequalities into the single textbook statement.
/- Lemma 14.3: under Assumption 14.12 in its canonical Chapter 11/14 owner form, each half-step
of the two-block alternating minimization method satisfies the corresponding sufficient-decrease
estimate for the active block. -/
theorem source0_alternating_minimization_two_block_sufficient_decrease
    [ProperSpace (Ei 0)] [ProperSpace (Ei 1)]
    (hstep : IsAlternatingMinimizationCompositeStep f g xk xNext)
    (hcore : IsBlockProximalGradientProblem f g block_gradient XStar FOpt Li) :
    F xk - F xHalf ≥
        ((((1 : ℝ) / (2 * (Li 0 : ℝ))) *
            ‖G[Li 0; hcore] xk 0‖ ^ (2 : ℕ) : ℝ) : EReal) ∧
      F xHalf - F xNext ≥
        ((((1 : ℝ) / (2 * (Li 1 : ℝ))) *
            ‖G[Li 1; hcore] xHalf 1‖ ^ (2 : ℕ) : ℝ) : EReal) := by
  constructor
  · exact source0_alternating_minimization_two_block_half_step_sufficient_decrease hstep hcore
  · exact source0_alternating_minimization_two_block_next_step_sufficient_decrease hstep hcore

end SufficientDecrease

end Comparison

end
