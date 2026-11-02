import FirstOrderMethodsOptimization_Beck_2017.MergeRecovery.Chap12.Proposition_12_8.Duplication
import FirstOrderMethodsOptimization_Beck_2017.Chap01.Definition_1_37
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Definition_3_10
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Theorem_3_19
import FirstOrderMethodsOptimization_Beck_2017.Chap04.Theorem_4_12
import FirstOrderMethodsOptimization_Beck_2017.Chap04.Theorem_4_15
import FirstOrderMethodsOptimization_Beck_2017.Chap11.Definition_11_13
import FirstOrderMethodsOptimization_Beck_2017.Chap12.Algorithm_12_14
import FirstOrderMethodsOptimization_Beck_2017.Chap12.Algorithm_12_15
import FirstOrderMethodsOptimization_Beck_2017.Chap12.Definition_12_14
import FirstOrderMethodsOptimization_Beck_2017.Chap12.Definition_12_1_1
import FirstOrderMethodsOptimization_Beck_2017.Chap12.DualBlockMinimizationView
import FirstOrderMethodsOptimization_Beck_2017.Chap12.Lemma_12_15
import FirstOrderMethodsOptimization_Beck_2017.Chap12.Lemma_12_7
import FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_14
import FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_4
import FirstOrderMethodsOptimization_Beck_2017.MergeRecovery.Chap03.Theorem_3_13
import FirstOrderMethodsOptimization_Beck_2017.MergeRecovery.Chap05.Theorem_5_26
import FirstOrderMethodsOptimization_Beck_2017.MergeRecovery.Chap11.Theorem_11_11
import FirstOrderMethodsOptimization_Beck_2017.MergeRecovery.Chap12.Algorithm_12_13.Comparison
import FirstOrderMethodsOptimization_Beck_2017.MergeRecovery.Chap12.Definition_12_15
import FirstOrderMethodsOptimization_Beck_2017.MergeRecovery.Chap12.Definition_12_17
import FirstOrderMethodsOptimization_Beck_2017.MergeRecovery.Chap12.Lemma_12_3
import Mathlib
import ReasLib.MergeRecovery.PrivateAccess

noncomputable section

universe u v

open MeasureTheory ProbabilityTheory
open scoped BigOperators ProbabilityTheory ENNReal Gradient

section

variable {Ω : Type v} {E : Type u} {p : ℕ}
variable [NeZero p]
variable [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/- Theorem 12.14 is `source-facing`: it is the randomized-order `O(1 / k)` rate statement for
the Chapter 12 dual block proximal-gradient method.

Domain sampling against the surrounding project APIs identifies the relevant owners:
- `IsDualBlockProximalGradientProblem` for Assumption 12.14;
- `is_dual_block_proximal_gradient_primal_trajectory` from Algorithm 12.15 as the pathwise owner
  of the realized primal/dual iterates driven by a realized block-choice rule;
- `dual_block_proximal_gradient_dual_objective` and
  `dual_block_proximal_gradient_dual_optimal_set` for the canonical block dual objective `q` and
  its optimal set `Λ*`; and
- `μ[...]` from the probability API, with theorem-level `Integrable` hypotheses exactly as in the
  randomized block proximal-gradient results of Chapter 11 and the realized-process style used by
  later randomized block methods in the project.

Primitive stochastic data are therefore the sampled blocks together with the realized iterate
processes `x : ℕ → Ω → E` and `y : ℕ → Ω → Fin p → E`. History-adapted realization is kept only
through the pathwise hypothesis
`∀ ω, is_dual_block_proximal_gradient_primal_trajectory ... (fun k ↦ x k ω) (fun k ↦ y k ω)`,
which is the canonical bridge from the probabilistic layer to the Chapter 12 pathwise algorithmic
owner. No measurable structure on `E` is primitive here: the theorem integrates only the
real-valued observables `(q (y (k + 1) ω)).toReal` and `‖x (k + 1) ω - x*‖²` on the probability
space `Ω`.

The source contains two independent quantitative conclusions, so the item is split into two atomic
theorem statements: the expected dual-gap estimate and the expected primal squared-distance
estimate. -/

section

variable (σ : PosReal) (f : E → EReal) (g : Fin p → E → EReal)
variable (y0 : Fin p → E)
variable (sampled_block : ℕ → Ω → Fin p)
variable (x : ℕ → Ω → E)
variable (y : ℕ → Ω → Fin p → E)

local notation "F" => composite_model_objective f (finite_sum_objective g)

variable
  (h_problem : IsDualBlockProximalGradientProblem f g σ)
  (h_traj :
    ∀ ω,
      is_dual_block_proximal_gradient_primal_trajectory
        f g σ (fun n ↦ sampled_block n ω) y0
        (fun n ↦ x n ω)
        (fun n ↦ y n ω))
  (h_sampled_block_meas : ∀ k, Measurable (sampled_block k))
  (h_sampled_block_indep : iIndepFun sampled_block μ)
  (h_sampled_block_uniform :
    ∀ k (i : Fin p), μ ((sampled_block k) ⁻¹' {i}) = 1 / (p : ℝ≥0∞))
  (yStar : Fin p → E)
  (hyStar : yStar ∈ Λ*(f, g))
  (hy0_finite : y0 ∈ finite_domain (q(f, g)))
  (hyStar_finite : yStar ∈ finite_domain (q(f, g)))

/- Helper for Theorem 12.14: the Chapter 11 constant-weight initial norm term rewrites to the
explicit Lyapunov coefficient on the canonical block `L²` owner `WithLp.toLp 2 (y0 - yStar)`. -/
lemma source0_constant_block_mem_effective_domain_piLp_separableSum
    (hg_proper : ∀ i : Fin p, IsProperExtendedRealFunction (g i))
    {xHat : E}
    (hxHat_g : ∀ i : Fin p, xHat ∈ effective_domain (g i)) :
    (source0_dual_block_duplication E p).toLinearMap xHat ∈ effective_domain (PiLp.separableSum g) := by
  -- The duplicated block vector has every coordinate equal to `xHat`, so the coordinatewise
  -- effective-domain criterion closes immediately.
  rw [mem_effective_domain_piLp_separableSum_iff g hg_proper]
  simpa [source0_dual_block_duplication_apply] using hxHat_g

/- Helper for Theorem 12.14: the coordinatewise relative-interior witness from Assumption 12.14
already implies that the duplicated block vector lies in the effective domain of the `PiLp`
separable sum. -/
lemma source0_constant_block_mem_effective_domain_piLp_separableSum_of_intrinsicInterior
    (hg_proper : ∀ i : Fin p, IsProperExtendedRealFunction (g i))
    {xHat : E}
    (hxHat_g : ∀ i : Fin p, xHat ∈ intrinsicInterior ℝ (effective_domain (g i))) :
    (source0_dual_block_duplication E p).toLinearMap xHat ∈ effective_domain (PiLp.separableSum g) := by
  -- Strip only the set-membership content from the coordinatewise relative-interior witnesses.
  have hxHat_dom : ∀ i : Fin p, xHat ∈ effective_domain (g i) := by
    intro i
    exact intrinsicInterior_subset (hxHat_g i)
  exact source0_constant_block_mem_effective_domain_piLp_separableSum g hg_proper hxHat_dom

/- Helper for Theorem 12.14: the relative interiors of two sets combine to the relative interior
of their Cartesian product. This is the finite-product bridge needed before transporting the
coordinatewise qualification witness to the duplicated block owner. -/
lemma source0_constant_block_mem_intrinsicInterior_piLp_separableSum_of_intrinsicInterior
    (hg_proper : ∀ i : Fin p, IsProperExtendedRealFunction (g i))
    {xHat : E}
    (hxHat_g : ∀ i : Fin p, xHat ∈ intrinsicInterior ℝ (effective_domain (g i))) :
    (source0_dual_block_duplication E p).toLinearMap xHat ∈
      intrinsicInterior ℝ (effective_domain (PiLp.separableSum g)) := by
  let e := PiLp.continuousLinearEquiv (2 : ENNReal) ℝ (fun _ : Fin p ↦ E)
  have hraw :
      e ((source0_dual_block_duplication E p).toLinearMap xHat) ∈
        intrinsicInterior ℝ (Set.pi Set.univ (fun i ↦ effective_domain (g i))) := by
    -- First build the raw product intrinsic-interior witness from the coordinatewise data.
    simpa [e, source0_dual_block_duplication_apply] using!
      (mem_intrinsicInterior_univ_pi_of_forall hxHat_g)
  -- Then transport that raw witness back to the `PiLp` owner through the coordinate equivalence.
  rw [effective_domain_piLp_separableSum_eq_preimage_raw_product g hg_proper]
  exact mem_intrinsicInterior_preimage_of_continuousLinearEquiv e hraw

/- Helper for Theorem 12.14: Assumption 12.14 on the block problem should induce the Chapter
12.1 owner for the duplicated block-space model. -/
lemma source0_dual_block_problem_to_dual_based_problem :
    IsDualBlockProximalGradientProblem f g σ →
    IsDualBasedProximalGradientProblem
      f
      (PiLp.separableSum g)
      (source0_dual_block_duplication E p).toLinearMap
      σ := by
  intro h_problem
  -- Populate the Chapter 12.1 owner directly from the block assumptions; the only nontrivial
  -- source-faithful step is transporting the qualification witness to the duplicated `PiLp`
  -- block domain.
  let e := PiLp.continuousLinearEquiv (2 : ENNReal) ℝ (fun _ : Fin p ↦ E)
  have hsum_proper :
      IsProperExtendedRealFunction (separableSum g) :=
    separableSum_proper g h_problem.g_proper
  have hsum_closed :
      LowerSemicontinuous (separableSum g) :=
    separableSum_closed g h_problem.g_closed
  have hsum_convex :
      is_convex_function (separableSum g) :=
    separableSum_convex g h_problem.g_proper h_problem.g_convex
  refine
    { toIsProperExtendedRealFunction := h_problem.toIsProperExtendedRealFunction
      f_closed := h_problem.f_closed
      f_strongly_convex := h_problem.f_strongly_convex
      g_proper := by
        refine
          { ne_bot := ?_
            effective_domain_nonempty := ?_ }
        · intro z
          simpa [PiLp.separableSum, e] using hsum_proper.ne_bot (e z)
        · rcases hsum_proper.effective_domain_nonempty with ⟨z, hz⟩
          refine ⟨e.symm z, ?_⟩
          simpa [PiLp.separableSum, e, mem_effective_domain] using hz
      g_closed := by
        -- Lower semicontinuity transports along the coordinate equivalence to the `PiLp` owner.
        simpa [Function.comp, PiLp.separableSum, e] using! hsum_closed.comp e.continuous
      g_convex := by
        -- Convexity is invariant under precomposition with the coordinate linear equivalence.
        simpa [PiLp.separableSum, e] using
          is_convex_function_precompose_linearMap_add hsum_convex e.toLinearMap 0
      qualification := ?_ }
  rcases IsDualBlockProximalGradientProblem.exists_mem_intrinsicInterior h_problem with
    ⟨xHat, hxHat_f, hxHat_g⟩
  refine ⟨xHat, hxHat_f, ?_⟩
  -- TODO: the remaining source-faithful bridge is exactly that the constant block vector
  -- `WithLp.toLp 2 (fun _ ↦ xHat)` lies in
  -- `intrinsicInterior ℝ (effective_domain (PiLp.separableSum g))` whenever
  -- `xHat ∈ intrinsicInterior ℝ (effective_domain (g i))` for every block `i`.
  have hdup_mem_dom :
      (source0_dual_block_duplication E p).toLinearMap xHat ∈
        effective_domain (PiLp.separableSum g) := by
    -- First reduce the duplicated `PiLp` witness to plain coordinatewise domain membership.
    exact
      source0_constant_block_mem_effective_domain_piLp_separableSum_of_intrinsicInterior
        g h_problem.g_proper hxHat_g
  have hdup_mem_span :
      (source0_dual_block_duplication E p).toLinearMap xHat ∈
        affineSpan ℝ (effective_domain (PiLp.separableSum g)) := by
    -- The domain-membership part of the witness already places the duplicated point in the affine
    -- hull of the duplicated feasible core.
    exact subset_affineSpan ℝ (effective_domain (PiLp.separableSum g)) hdup_mem_dom
  have hdup_mem_ri :
      (source0_dual_block_duplication E p).toLinearMap xHat ∈
        intrinsicInterior ℝ (effective_domain (PiLp.separableSum g)) := by
    -- Combine the coordinatewise witnesses on the raw block owner and then transport them back to
    -- the duplicated `PiLp` owner through the canonical coordinate equivalence.
    exact
      source0_constant_block_mem_intrinsicInterior_piLp_separableSum_of_intrinsicInterior
        g h_problem.g_proper hxHat_g
  simpa [source0_dual_block_duplication_apply] using hdup_mem_ri

/- Helper for Theorem 12.14: the duplicated `PiLp` dual problem value agrees with the
source-facing block dual optimum `q_opt`. -/
lemma source0_dual_block_problem_value_eq_duplicated_dual_problem_value
    (h_problem : IsDualBlockProximalGradientProblem f g σ) :
    dual_based_proximal_gradient_lagrange_dual_problem_value
        f
        (PiLp.separableSum g)
        (source0_dual_block_duplication E p) =
      q_opt(f, g) := by
  let Y := PiLp (2 : ENNReal) (fun _ : Fin p ↦ E)
  -- Compare the two optimal values as suprema of the same pointwise objective, viewed once on the
  -- duplicated-owner dual space and once on the source block-dual owner.
  rw [dual_based_proximal_gradient_lagrange_dual_problem_value,
    dual_block_proximal_gradient_dual_problem_value_eq_sSup]
  apply le_antisymm
  · refine sSup_le ?_
    rintro z ⟨φ, rfl⟩
    let φc : StrongDual ℝ Y := LinearMap.toContinuousLinearMap φ
    rcases (InnerProductSpace.toDual ℝ Y).surjective φc with ⟨v, hv⟩
    have hφ : φ = InnerProductSpace.toDualMap ℝ Y v := by
      ext w
      have hw := congrArg (fun ψ : StrongDual ℝ Y ↦ ψ w) hv.symm
      simpa [φc, Y, InnerProductSpace.toDual_apply_eq_toDualMap_apply] using hw
    rw [hφ]
    have hobj :
        dual_based_proximal_gradient_lagrange_dual_objective
            f
            (PiLp.separableSum g)
            (source0_dual_block_duplication E p)
            (InnerProductSpace.toDualMap ℝ Y v) =
          q(f, g) v := by
      calc
        dual_based_proximal_gradient_lagrange_dual_objective
            f
            (PiLp.separableSum g)
            (source0_dual_block_duplication E p)
            (InnerProductSpace.toDualMap ℝ Y v) =
          dual_based_proximal_gradient_lagrange_dual_objective_primal
            f
            (PiLp.separableSum g)
            (source0_dual_block_duplication E p)
            v := by
              simpa [Y] using
                (primalDualObjective_eq_dualOwner
                  (f := f)
                  (g := PiLp.separableSum g)
                  (A := source0_dual_block_duplication E p)
                  (y := v)).symm
        _ = q(f, g) v := by
              simpa [Y] using
                (dual_block_proximal_gradient_lagrange_dual_objective_primal_eq_dual_objective
                  (f := f)
                  (g := g)
                  (hg_proper := h_problem.g_proper)
                  v)
    have hs :
        q(f, g) v ≤ sSup (Set.range (q(f, g))) :=
      le_sSup ⟨v, rfl⟩
    exact hobj.le.trans hs
  · refine sSup_le ?_
    rintro z ⟨v, rfl⟩
    have hobj :
        dual_based_proximal_gradient_lagrange_dual_objective
            f
            (PiLp.separableSum g)
            (source0_dual_block_duplication E p)
            (InnerProductSpace.toDualMap ℝ Y (WithLp.toLp 2 v)) =
          q(f, g) v := by
      calc
        dual_based_proximal_gradient_lagrange_dual_objective
            f
            (PiLp.separableSum g)
            (source0_dual_block_duplication E p)
            (InnerProductSpace.toDualMap ℝ Y (WithLp.toLp 2 v)) =
          dual_based_proximal_gradient_lagrange_dual_objective_primal
            f
            (PiLp.separableSum g)
            (source0_dual_block_duplication E p)
            (WithLp.toLp 2 v) := by
              simpa [Y] using
                (primalDualObjective_eq_dualOwner
                  (f := f)
                  (g := PiLp.separableSum g)
                  (A := source0_dual_block_duplication E p)
                  (y := WithLp.toLp 2 v)).symm
        _ = q(f, g) v := by
              simpa [PiLp.toLp_apply] using
                (dual_block_proximal_gradient_lagrange_dual_objective_primal_eq_dual_objective
                  (f := f)
                  (g := g)
                  (hg_proper := h_problem.g_proper)
                  (WithLp.toLp 2 v))
    have hs :
        q(f, g) v ≤
          sSup
            (Set.range
              (dual_based_proximal_gradient_lagrange_dual_objective
                f
                (PiLp.separableSum g)
                (source0_dual_block_duplication E p))) := by
      calc
        q(f, g) v =
            dual_based_proximal_gradient_lagrange_dual_objective
              f
              (PiLp.separableSum g)
              (source0_dual_block_duplication E p)
              (InnerProductSpace.toDualMap ℝ Y (WithLp.toLp 2 v)) := hobj.symm
        _ ≤
            sSup
              (Set.range
                (dual_based_proximal_gradient_lagrange_dual_objective
                  f
                  (PiLp.separableSum g)
                  (source0_dual_block_duplication E p))) := by
              exact le_sSup ⟨InnerProductSpace.toDualMap ℝ Y (WithLp.toLp 2 v), rfl⟩
    exact hs

/- Helper for Theorem 12.14: iterating the textbook one-step factor
`(p + n) / (p + n + 1)` yields the closed-form coefficient `p / (p + k + 1)`. -/
lemma source0_randomized_dbpg_realized_minimization_view_method_eq
    (h_problem : IsDualBlockProximalGradientProblem f g σ)
    (h_traj :
      ∀ ω,
        is_dual_block_proximal_gradient_primal_trajectory
          f g σ (fun n ↦ sampled_block n ω) y0
          (fun n ↦ x n ω)
          (fun n ↦ y n ω))
    (hRBPG :
      RandomizedBlockProximalGradientAssumptions
        (DualBlockMinimizationView.smoothTerm f)
        (fun i z ↦ ((g i)∗) (-z))
        (fun _ : Fin p ↦ fun w : Fin p → E ↦
          (∇ fun z : E ↦ (((f∗) z).toReal)) (∑ j : Fin p, w j))
        (unconstrained_problem_solutions (DualBlockMinimizationView.objective f g))
        (-EReal.toReal (q_opt(f, g)))
        (fun _ : Fin p ↦ σ⁻¹))
    (hy0_eff :
      y0 ∈ effective_domain (DualBlockMinimizationView.regularizer g)) :
    ∀ ω n,
      y n ω =
        source0_randomized_block_proximal_gradient_method
          hRBPG.toIsBlockProximalGradientProblem
          (hRBPG.interior_effective_domain_point ⟨y0, hy0_eff⟩)
          (fun m ↦ sampled_block m ω)
          n := by
  intro ω n
  induction n with
  | zero =>
      -- The realized DBPG path and the Chapter 11 RBPG path start from the same initial point.
      simpa [source0_randomized_block_proximal_gradient_method_zero,
        is_dual_block_proximal_gradient_primal_trajectory_zero (h_traj ω)] using
        (hRBPG.toIsBlockProximalGradientProblem.interior_effective_domain_point_coe
          ⟨y0, hy0_eff⟩).symm
  | succ n ihn =>
      let hcore := hRBPG.toIsBlockProximalGradientProblem
      let yRBPG :=
        source0_randomized_block_proximal_gradient_method
          hcore
          (hRBPG.interior_effective_domain_point ⟨y0, hy0_eff⟩)
          (fun m ↦ sampled_block m ω)
          n
      have hσ0 : (σ : ℝ) ≠ 0 := ne_of_gt σ.2
      have hσ : (1 / (σ⁻¹ : PosReal) : ℝ) = (σ : ℝ) := by
        change (1 : ℝ) / ((σ : ℝ)⁻¹) = (σ : ℝ)
        field_simp [hσ0]
      have hstep :
          y (n + 1) ω ∈
            dual_block_proximal_gradient_dual_step
              (fun i z ↦ ((g i)∗) (-z))
              (∇ fun z : E ↦ (((f∗) z).toReal))
              σ
              (sampled_block n ω)
              yRBPG := by
        have hx_argmax :
            x n ω ∈ dual_proximal_gradient_primal_x_argmax
              f
              LinearMap.id
              (∑ j : Fin p, y n ω j) := by
          exact (is_dual_block_proximal_gradient_primal_trajectory_step (h_traj ω) n).1
        have hx_eq :
            x n ω = ∇ (fun z : E ↦ ((f∗) z).toReal) (∑ j : Fin p, y n ω j) := by
          exact
            dual_primal_argmax_eq_conjugate_gradient
              (f := f)
              (g := g)
              (σ := σ)
              h_problem
              hx_argmax
        have hprimal_step :
            y (n + 1) ω ∈
              dual_block_proximal_gradient_primal_y_step
                g
                σ
                ((∇ fun z : E ↦ (((f∗) z).toReal)) (∑ j : Fin p, y n ω j))
                (y n ω)
                (sampled_block n ω) := by
          simpa [hx_eq] using (is_dual_block_proximal_gradient_primal_trajectory_step (h_traj ω) n).2
        -- Rewrite the realized Chapter 12 step onto the already-identified Chapter 11 current
        -- iterate.
        simpa [yRBPG, ihn] using
          (dual_block_proximal_gradient_dual_step_iff_mem_dual_block_proximal_gradient_primal_y_step
            (f := f)
            (g := g)
            (σ := σ)
            h_problem.toIsProperExtendedRealFunction
            h_problem.f_closed
            h_problem.f_strongly_convex
            h_problem.g_proper
            h_problem.g_closed
            h_problem.g_convex
            (sampled_block n ω)
            (y (n + 1) ω)
            (y n ω)).2 hprimal_step
      rw [source0_randomized_block_proximal_gradient_method_succ]
      rw [mem_dual_block_proximal_gradient_dual_step_iff] at hstep
      rcases hstep with ⟨hactive, hrest⟩
      have hprox :
          prox[(((σ : ℝ) : EReal) • (fun z : E ↦ ((g (sampled_block n ω))∗) (-z)))]
              (yRBPG (sampled_block n ω) -
                (σ : ℝ) •
                  ((∇ fun z : E ↦ (((f∗) z).toReal)) (∑ j : Fin p, yRBPG j))) =
            {hcore.prox_point (σ⁻¹) (sampled_block n ω) yRBPG} := by
        -- The owner-level prox point is the unique active-block proximal point of the
        -- minimization-view Chapter 11 problem.
        simpa [IsBlockProximalGradientProblem.source0_prox_point, hσ] using!
          source0_block_partial_prox_grad_point_eq_singleton
            (fun i z ↦ ((g i)∗) (-z))
            (fun _ : Fin p ↦ fun w : Fin p → E ↦
              (∇ fun z : E ↦ (((f∗) z).toReal)) (∑ j : Fin p, w j))
            hcore.block_g_proper
            hcore.block_g_closed
            hcore.block_g_convex
            (σ⁻¹)
            (sampled_block n ω)
            yRBPG
      have hactive_eq :
          y (n + 1) ω (sampled_block n ω) =
            hcore.prox_point (σ⁻¹) (sampled_block n ω) yRBPG := by
        -- The active block belongs to a singleton proximal set, so its value is the owner-level
        -- prox point.
        rw [hprox] at hactive
        simpa using hactive
      -- Compare the updated block and all untouched blocks separately.
      ext j
      by_cases hj : j = sampled_block n ω
      · subst hj
        simpa [yRBPG, block_coordinate_update] using! hactive_eq
      · simpa [yRBPG, block_coordinate_update_apply_ne, hj] using hrest j hj

/- Helper for Theorem 12.14: the sampled dual objective at time `k + 1` should be integrable
because the realized DBPG iterate depends only on finitely many uniformly sampled blocks. -/
local instance source0_block_l2_normedAddCommGroup : NormedAddCommGroup (Fin p → E) :=
  PiLp.normedAddCommGroupToPi 2 (fun _ : Fin p ↦ E)

section

include sampled_block x h_problem h_traj h_sampled_block_meas h_sampled_block_indep
  h_sampled_block_uniform hyStar hy0_finite hyStar_finite

/- Theorem 12.14 (1): for primal and dual sequences generated by the dual block proximal-gradient
method with randomized uniformly sampled block order, if the sampled dual objective value is
integrable and the relevant dual points lie in the finite domain of `q`, then the expected dual
objective gap satisfies the sublinear estimate
`q_opt - E[q(y^{k+1})] ≤ (p / (p + k + 1)) ((1 / (2σ)) ‖y^0 - y*‖² + q_opt - q(y^0))`. -/
end

include sampled_block y h_problem h_traj h_sampled_block_meas h_sampled_block_indep
  h_sampled_block_uniform hyStar hy0_finite hyStar_finite

/- Helper for Theorem 12.14: the public part-(2) theorem is exactly the explicit-assumptions
wrapper once the ambient randomized DBPG trajectory data are re-exposed at the theorem boundary. -/
end
