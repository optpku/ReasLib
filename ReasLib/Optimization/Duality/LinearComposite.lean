/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Algorithms.ProximalGradient.Dual
public import ReasLib.Optimization.Problems.DualProximalGradient
import ReasLib.Analysis.Convex.Conjugate.FenchelYoung
import ReasLib.Data.EReal.Operations
public import ReasLib.Optimization.Duality.ADMMStrongDuality
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import ReasLib.Optimization.Duality.FenchelRockafellar
import ReasLib.Optimization.Problems.ADMM.LinearComposite

/-!
# Duality for linear-composite objectives

The objective `f x + g (A x)` is split into a separable objective and the
indicator of the graph of `A`. The graph's support function restricts the
Fenchel dual to the functionals that annihilate the graph.

Under the dual-based proximal-gradient hypotheses, this formulation gives
equality of the primal infimum and the Lagrange dual supremum, and the dual
maximum is attained. Strong convexity of `f` makes the dual gap bound
`σ / 2` times the squared distance from a primal point recovered by conjugate
maximization to a primal minimizer.
-/

public section

universe u v

noncomputable section

open Set
open InnerProductSpace (toDual toDualMap)
open ReasLib.Optimization.Duality.ADMMStrongDuality

namespace DualBasedProximalGradient

variable {E : Type u} {V : Type v}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The set-theoretic graph agrees with the carrier of the linear-map
graph submodule. -/
theorem graphOn_eq_linearMap_graph
    (A : E →ₗ[ℝ] V) :
    Set.univ.graphOn A = (LinearMap.graph A : Set (E × V)) := by
  ext xz
  rcases xz with ⟨x, z⟩
  -- Compare the two graph presentations pointwise.
  simp [Set.mem_graphOn, LinearMap.mem_graph_iff, eq_comm]

/-- The graph of a linear map is convex in the product space. -/
theorem graphOn_convex
    (A : E →ₗ[ℝ] V) :
    Convex ℝ (Set.univ.graphOn A) := by
  rw [graphOn_eq_linearMap_graph]
  exact (LinearMap.graph A).convex

/-- The origin lies in the graph of `A`. -/
private theorem zero_mem_graphOn
    (A : E →ₗ[ℝ] V) :
    (0 : E × V) ∈ Set.univ.graphOn A := by
  simp [Set.mem_graphOn]

/-- The indicator of the graph constraint is proper. -/
theorem graphIndicator_proper
    (A : E →ₗ[ℝ] V) :
    IsProperExtendedRealFunction (extendedIndicator (Set.univ.graphOn A)) := by
  refine
    { ne_bot := ?_
      effective_domain_nonempty := ?_ }
  · intro xz
    by_cases hxz : xz ∈ Set.univ.graphOn A
    · simp [extendedIndicator, hxz]
    · simp [extendedIndicator, hxz]
  · exact ⟨0, by simpa [effective_domain_extendedIndicator] using zero_mem_graphOn A⟩

/-- The graph indicator is convex because the graph of `A` is convex. -/
theorem graphIndicator_convex
    (A : E →ₗ[ℝ] V) :
    is_convex_function (extendedIndicator (Set.univ.graphOn A)) := by
  have h_zero_convex : is_convex_function (0 : E × V → EReal) := by
    refine (is_convex_function_iff_convexOn_toReal ?_).2 ?_
    · intro x hx
      simp
    · simpa [effective_domain] using
        (convexOn_const (0 : ℝ) (convex_univ : Convex ℝ (Set.univ : Set (E × V))))
  have h_constrained_convex :
      is_convex_function
        (constrained_problem_objective (0 : E × V → EReal) (Set.univ.graphOn A)) := by
    exact is_convex_function_constrained_problem_objective h_zero_convex (graphOn_convex A)
  have hzero_ne_bot :
      ∀ xz ∉ Set.univ.graphOn A, (0 : EReal) ≠ ⊥ := by
    intro xz hxz
    simp
  -- Rewrite the constrained zero objective as `0 + δ_graph`, then cancel the zero summand.
  rw [constrained_problem_objective_eq_add_extendedIndicator
    (0 : E × V → EReal) (Set.univ.graphOn A) hzero_ne_bot] at h_constrained_convex
  simpa [Pi.add_apply] using h_constrained_convex

/-- The graph of a linear map is a cone. -/
theorem graphOn_isCone
    (A : E →ₗ[ℝ] V) :
    IsCone (Set.univ.graphOn A) := by
  rw [isCone_iff_smul_mem]
  intro a ha x hx
  rcases x with ⟨x, z⟩
  have hz : A x = z := by
    simpa using hx
  -- Scaling a graph point preserves the relation `z = A x`.
  simp [Set.mem_graphOn, hz, map_smul]

/-- Every graph-feasible pair lies in the intrinsic interior of the
graph constraint set. -/
theorem memIntrinsicInterior_graphOn
    (A : E →ₗ[ℝ] V) {xz : E × V} (hxz : xz ∈ Set.univ.graphOn A) :
    xz ∈ intrinsicInterior ℝ (Set.univ.graphOn A) := by
  have hgraph_set :
      (LinearMap.graph A : Set (E × V)) =
        (((LinearMap.graph A).toAffineSubspace : AffineSubspace ℝ (E × V)) : Set (E × V)) := by
    -- The linear graph submodule and its associated affine subspace have the same carrier set.
    ext yz
    simp
  have hmem :
      xz ∈ (((LinearMap.graph A).toAffineSubspace : AffineSubspace ℝ (E × V)) : Set (E × V)) := by
    -- Rewrite the set-theoretic graph as the carrier of the linear graph submodule.
    rw [graphOn_eq_linearMap_graph A, hgraph_set] at hxz
    exact hxz
  -- Rewrite the target set to the affine-subspace carrier and then apply the affine-subspace API.
  rw [graphOn_eq_linearMap_graph A, hgraph_set]
  exact mem_intrinsicInterior_affineSubspace ((LinearMap.graph A).toAffineSubspace) hmem

/-- The relative-interior qualification gives a graph-feasible pair in the relative
interiors of the two effective domains. -/
theorem splitGraphQualificationWitness
    (f : E → EReal) (g : V → EReal) (A : E →ₗ[ℝ] V) {σ : PosReal}
    (h_problem : IsDualBasedProximalGradientProblem f g A σ) :
    ∃ xHat zHat,
      xHat ∈ intrinsicInterior ℝ (effective_domain f) ∧
        zHat ∈ intrinsicInterior ℝ (effective_domain g) ∧
          (xHat, zHat) ∈ Set.univ.graphOn A := by
  -- Repackage the relative-interior qualification witness as a point on the graph of `A`.
  rcases h_problem.exists_mem_intrinsicInterior_map_eq with
    ⟨xHat, hxHat, zHat, hzHat, hAz⟩
  refine ⟨xHat, zHat, hxHat, hzHat, ?_⟩
  simp [hAz]

/-- The block objective and graph indicator have intersecting relative interiors of
their effective domains under the linear-composite qualification. -/
theorem splitGraphFenchelQualification_nonempty
    (f : E → EReal) (g : V → EReal) (A : E →ₗ[ℝ] V) {σ : PosReal}
    (h_problem : IsDualBasedProximalGradientProblem f g A σ) :
    (intrinsicInterior ℝ
        (effective_domain (admm_objective f g)) ∩
      intrinsicInterior ℝ
        (effective_domain (extendedIndicator (Set.univ.graphOn A)))).Nonempty := by
  rcases splitGraphQualificationWitness f g A h_problem with
    ⟨xHat, zHat, hxHat, hzHat, hgraph⟩
  refine ⟨(xHat, zHat), ?_⟩
  constructor
  · -- Place the witness in the product relative interior of the split effective domain.
    rw [effective_domain_admm_objective h_problem.toIsProperExtendedRealFunction h_problem.g_proper]
    exact mem_intrinsicInterior_prod hxHat hzHat
  · -- Rewrite the graph indicator domain to the graph itself and use the affine owner lemma.
    simpa [effective_domain_extendedIndicator] using
      memIntrinsicInterior_graphOn A hgraph

/-- The Fenchel perturbation value of the block objective and the linear graph indicator. -/
private def splitZeroCaseValue
    (f : E → EReal) (g : V → EReal) (A : E →ₗ[ℝ] V) : E × V → EReal :=
  fenchelPerturbationValue
    (admm_objective f g)
    (extendedIndicator (Set.univ.graphOn A))

/-- The split perturbation value at zero is the infimum of the block objective
plus the graph indicator. -/
private theorem splitZeroCaseValue_zero_eqSplitFenchelPrimalInfimum
    (f : E → EReal) (g : V → EReal) (A : E →ₗ[ℝ] V) :
    splitZeroCaseValue f g A (0 : E × V) =
      sInf (Set.range (admm_objective f g + extendedIndicator (Set.univ.graphOn A))) := by
  exact fenchelPerturbationValue_zero_eq_primalValue _ _

/-- The linear-composite qualification puts zero in the relative interior
of the effective domain of the split perturbation value. -/
private theorem splitZeroCaseOrigin_memIntrinsicInterior
    (f : E → EReal) (g : V → EReal) (A : E →ₗ[ℝ] V) {σ : PosReal}
    (h_problem : IsDualBasedProximalGradientProblem f g A σ) :
    (0 : E × V) ∈ intrinsicInterior ℝ (effective_domain (splitZeroCaseValue f g A)) := by
  exact zero_mem_intrinsicInterior_effectiveDomain_fenchelPerturbationValue
    (admm_objective f g) (extendedIndicator (Set.univ.graphOn A))
    (admm_objective_ne_bot h_problem.toIsProperExtendedRealFunction h_problem.g_proper)
    (graphIndicator_proper A).ne_bot
    (splitGraphFenchelQualification_nonempty f g A h_problem)

/-- The linear-composite infimum equals the infimum of the separable block objective
plus the indicator of the coupling graph when both summands are proper. -/
theorem splitPrimalValue_eqFenchelPrimalInfimum
    (f : E → EReal) (g : V → EReal) (A : E →ₗ[ℝ] V) {σ : PosReal}
    (h_problem : IsDualBasedProximalGradientProblem f g A σ) :
    sInf (Set.range (f + (g ∘ A))) =
      sInf (Set.range (admm_objective f g + extendedIndicator (Set.univ.graphOn A))) := by
  rw [admm_linear_composite_primal_infimum_eq_admm_problem_value, admm_problem_value_eq_sInf,
    ← graphOn_eq_admm_feasible_set]
  rw [constrained_problem_objective_eq_add_extendedIndicator _ _
    (fun xz _ ↦ admm_objective_ne_bot h_problem.toIsProperExtendedRealFunction h_problem.g_proper xz)]

/-- The graph-compatible dual vector attached to `y` annihilates
graph-feasible pairs `(x, A x)`. -/
@[expose] def graphDual
    (A : E →ₗ[ℝ] V) (y : Module.Dual ℝ V) :
    Module.Dual ℝ (E × V) :=
  (A.dualMap y).comp (LinearMap.fst ℝ E V) -
    y.comp (LinearMap.snd ℝ E V)

/-- Evaluating the graph-compatible dual vector gives
`⟨Aᵀ y, x⟩ - ⟨y, z⟩`. -/
@[simp] theorem graphDual_apply
    (A : E →ₗ[ℝ] V) (y : Module.Dual ℝ V) (xz : E × V) :
    graphDual A y xz = ((A.dualMap y) xz.1 : ℝ) - y xz.2 := by
  -- Expand the product projections once so later graph identities simplify deterministically.
  simp [graphDual, sub_eq_add_neg]

/-- The graph-compatible dual vector vanishes on the graph of `A`. -/
theorem graphDual_graph_eq_zero
    (A : E →ₗ[ℝ] V) (y : Module.Dual ℝ V) (x : E) :
    graphDual A y (x, A x) = 0 := by
  -- On a feasible split pair `(x, A x)`, the two pairing terms cancel exactly.
  simp [graphDual_apply]

/-- The polar cone of the graph consists exactly of graph-compatible
dual vectors. -/
theorem memPolarCone_graphOn_iff_exists_graphDual
    (A : E →ₗ[ℝ] V) (ψ : Module.Dual ℝ (E × V)) :
    ψ ∈ polar_cone (Set.univ.graphOn A) ↔ ∃ y : Module.Dual ℝ V, ψ = graphDual A y := by
  constructor
  · intro hψ
    have hψ_mem : ∀ x ∈ Set.univ.graphOn A, ψ x ≤ 0 :=
      (mem_polar_cone (Set.univ.graphOn A) ψ).1 hψ
    let y : Module.Dual ℝ V := -(ψ.comp (LinearMap.inr ℝ E V))
    refine ⟨y, ?_⟩
    apply LinearMap.ext
    intro xz
    rcases xz with ⟨x, z⟩
    have hgraph_mem : (x, A x) ∈ Set.univ.graphOn A := by
      simp
    have hneg_graph_mem : (-x, A (-x)) ∈ Set.univ.graphOn A := by
      simp
    have hgraph_le : ψ (x, A x) ≤ 0 := by
      exact hψ_mem (x, A x) hgraph_mem
    have hneg_graph : ψ (-x, A (-x)) ≤ 0 := by
      exact hψ_mem (-x, A (-x)) hneg_graph_mem
    have hneg_eval : ψ (-x, A (-x)) = -ψ (x, A x) := by
      calc
        ψ (-x, A (-x)) = ψ (-(x, A x)) := by simp
        _ = -ψ (x, A x) := by rw [map_neg]
    have hgraph_ge : 0 ≤ ψ (x, A x) := by
      have hneg : -(ψ (x, A x)) ≤ 0 := by
        rw [← hneg_eval]
        exact hneg_graph
      exact neg_nonpos.mp hneg
    have hgraph_eq : ψ (x, A x) = 0 := le_antisymm hgraph_le hgraph_ge
    have hsplit : (x, z) = (x, A x) + (0, z - A x) := by
      ext <;> simp
    -- Decompose an arbitrary pair into a graph component plus a vertical correction.
    calc
      ψ (x, z) = ψ (x, A x) + ψ (0, z - A x) := by
        rw [hsplit, map_add]
      _ = ψ (0, z - A x) := by simp [hgraph_eq]
      _ = ψ (0, z) - ψ (0, A x) := by
        simpa using map_sub ψ (0, z) (0, A x)
      _ = ((A.dualMap y) x : ℝ) - y z := by
        change ψ (0, z) - ψ (0, A x) = y (A x) - y z
        simp [y, sub_eq_add_neg, add_comm]
  · rintro ⟨y, rfl⟩
    rw [mem_polar_cone]
    intro x hx
    rcases x with ⟨u, z⟩
    have hz : A u = z := by
      simpa using hx
    -- A graph-compatible dual vector evaluates to zero on every graph-feasible pair.
    simp [graphDual_apply, hz]

/-- Negating the graph-compatible dual vector corresponds to negating the
underlying dual variable. -/
@[simp] theorem graphDual_neg
    (A : E →ₗ[ℝ] V) (y : Module.Dual ℝ V) :
    graphDual A (-y) = -graphDual A y := by
  apply LinearMap.ext
  intro xz
  -- Expand both graph-dual evaluations pointwise and regroup the real terms.
  simp [graphDual_apply, sub_eq_add_neg, add_assoc, add_left_comm, add_comm]

/-- The support function of the graph constraint is exactly the indicator
of the graph-dual range. -/
theorem supportFunction_graphOn_eqIndicator_graphDualRange
    (A : E →ₗ[ℝ] V) :
    SupportFunction.support_function (Set.univ.graphOn A) =
      extendedIndicator (Set.range (graphDual A)) := by
  funext ψ
  have hpolar :
      ψ ∈ polar_cone (Set.univ.graphOn A) ↔ ψ ∈ Set.range (graphDual A) := by
    have hpolar_raw := memPolarCone_graphOn_iff_exists_graphDual A ψ
    constructor
    · intro hmem
      rcases hpolar_raw.mp hmem with ⟨y, hy⟩
      exact ⟨y, hy.symm⟩
    · rintro ⟨y, hy⟩
      exact hpolar_raw.mpr ⟨y, hy.symm⟩
  have hsupport :
      SupportFunction.support_function (Set.univ.graphOn A) ψ =
        extendedIndicator (polar_cone (Set.univ.graphOn A)) ψ := by
    simpa using
      congrArg (fun h : Module.Dual ℝ (E × V) → EReal ↦ h ψ)
        (support_function_eq_indicatorFunction_polarCone
          (Set.univ.graphOn A) (graphOn_isCone A) (zero_mem_graphOn A))
  by_cases hψ : ψ ∈ Set.range (graphDual A)
  · have hpolar_mem : ψ ∈ polar_cone (Set.univ.graphOn A) := hpolar.mpr hψ
    simpa [extendedIndicator, hψ, hpolar_mem] using hsupport
  · have hpolar_not_mem : ψ ∉ polar_cone (Set.univ.graphOn A) := by
      intro hmem
      exact hψ (hpolar.mp hmem)
    simpa [extendedIndicator, hψ, hpolar_not_mem] using hsupport

/-- Membership in the graph-dual range is invariant under negation. -/
theorem neg_mem_graphDualRange_iff
    (A : E →ₗ[ℝ] V) (ψ : Module.Dual ℝ (E × V)) :
    -ψ ∈ Set.range (graphDual A) ↔ ψ ∈ Set.range (graphDual A) := by
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨-y, ?_⟩
    calc
      graphDual A (-y) = -graphDual A y := by simpa using graphDual_neg A y
      _ = ψ := by simpa [hy]
  · rintro ⟨y, hy⟩
    refine ⟨-y, ?_⟩
    calc
      graphDual A (-y) = -graphDual A y := by simpa using graphDual_neg A y
      _ = -ψ := by simpa [hy]

/-- Subtracting the graph functional from the block objective gives the split
Lagrangian at the corresponding multiplier. -/
theorem splitObjective_sub_graphDual_eq_lagrangian
    (f : E → EReal) (g : V → EReal) (A : E →ₗ[ℝ] V) {σ : PosReal}
    (_h_problem : IsDualBasedProximalGradientProblem f g A σ)
    (y : Module.Dual ℝ V) (xz : E × V) :
    admm_objective f g xz -
        ((graphDual A y) xz : EReal) =
      dual_based_proximal_gradient_lagrangian f g A xz.1 xz.2 y := by
  rcases xz with ⟨x, z⟩
  simp [dual_based_proximal_gradient_lagrangian_apply, graphDual_apply, map_sub]

/-- The negative conjugate of the split objective on `graphDual A y`
matches the Lagrange dual objective. -/
theorem negConjugate_splitObjective_graphDual_eqDualObjective
    (f : E → EReal) (g : V → EReal) (A : E →ₗ[ℝ] V) {σ : PosReal}
    (h_problem : IsDualBasedProximalGradientProblem f g A σ)
    (y : Module.Dual ℝ V) :
    -conjugate_function (admm_objective f g) (graphDual A y) =
      dual_based_proximal_gradient_lagrange_dual_objective f g A y := by
  -- Rewrite the conjugate via the affine-perturbation infimum, then identify it with the
  -- infimum of the split Lagrangian.
  calc
    -conjugate_function (admm_objective f g)
        (graphDual A y) =
        sInf (Set.range fun xz : E × V ↦
          admm_objective f g xz -
            ((graphDual A y) xz : EReal)) := by
          symm
          exact
            ereal_sInf_range_sub_pairing_eq_neg_conjugate
              (admm_objective f g)
              (graphDual A y)
    _ =
        sInf (Set.range fun xz : E × V ↦
          dual_based_proximal_gradient_lagrangian f g A xz.1 xz.2 y) := by
          apply congrArg sInf
          ext r
          constructor
          · rintro ⟨xz, rfl⟩
            refine ⟨xz, ?_⟩
            simpa using splitObjective_sub_graphDual_eq_lagrangian f g A h_problem y xz
          · rintro ⟨xz, rfl⟩
            refine ⟨xz, ?_⟩
            simpa using splitObjective_sub_graphDual_eq_lagrangian f g A h_problem y xz
    _ = dual_based_proximal_gradient_lagrange_dual_objective f g A y := by
      symm
      simpa only [dual_based_proximal_gradient_lagrangian_apply] using
        lagrange_dual_objective_eq_sInf_lagrangian
          f g A y h_problem.toIsProperExtendedRealFunction h_problem.g_proper

/-- On the graph-dual range, the unrestricted Fenchel dual objective
agrees with the linear-composite Lagrange dual objective. -/
theorem splitGraphFenchelDualObjective_onGraphDual
    (f : E → EReal) (g : V → EReal) (A : E →ₗ[ℝ] V) {σ : PosReal}
    (h_problem : IsDualBasedProximalGradientProblem f g A σ)
    (y : Module.Dual ℝ V) :
    fenchel_dual_objective
        (admm_objective f g)
        (extendedIndicator (Set.univ.graphOn A))
        (graphDual A y) =
      dual_based_proximal_gradient_lagrange_dual_objective f g A y := by
  -- Combine the split-objective conjugate bridge with the graph-support rewrite.
  rw [fenchel_dual_objective_apply, conjugate_function_extendedIndicator_apply_eq_support_function,
    supportFunction_graphOn_eqIndicator_graphDualRange,
    negConjugate_splitObjective_graphDual_eqDualObjective f g A h_problem]
  have hneg_mem : -graphDual A y ∈ Set.range (graphDual A) := by
    refine ⟨-y, ?_⟩
    simpa using graphDual_neg A y
  simp [extendedIndicator, hneg_mem]

/-- Away from the graph-dual range, the unrestricted Fenchel dual
objective collapses to `-∞`. -/
theorem splitGraphFenchelDualObjective_eqBot_of_notMemGraphDualRange
    (f : E → EReal) (g : V → EReal) (A : E →ₗ[ℝ] V)
    (ψ : Module.Dual ℝ (E × V))
    (hψ : ψ ∉ Set.range (graphDual A)) :
    fenchel_dual_objective
        (admm_objective f g)
        (extendedIndicator (Set.univ.graphOn A))
        ψ = ⊥ := by
  have hneg : -ψ ∉ Set.range (graphDual A) := by
    intro hmem
    exact hψ ((neg_mem_graphDualRange_iff A ψ).mp hmem)
  rw [fenchel_dual_objective_apply, conjugate_function_extendedIndicator_apply_eq_support_function,
    supportFunction_graphOn_eqIndicator_graphDualRange]
  simp [extendedIndicator, hneg]

/-- The unrestricted Fenchel dual value of the split graph formulation
is exactly the linear-composite Lagrange dual supremum. -/
theorem splitGraphFenchelDualProblemValue_eqLagrangeDualProblemValue
    (f : E → EReal) (g : V → EReal) (A : E →ₗ[ℝ] V) {σ : PosReal}
    (h_problem : IsDualBasedProximalGradientProblem f g A σ) :
    fenchel_dual_problem_value
        (admm_objective f g)
        (extendedIndicator (Set.univ.graphOn A)) =
      dual_based_proximal_gradient_lagrange_dual_problem_value f g A := by
  -- Compare the two suprema pointwise using the graph-dual on-range rewrite and the off-range
  -- collapse.
  rw [fenchel_dual_problem_value_eq_sSup, dual_based_proximal_gradient_lagrange_dual_problem_value]
  apply le_antisymm
  · refine sSup_le ?_
    intro r hr
    rcases hr with ⟨ψ, rfl⟩
    by_cases hψ : ψ ∈ Set.range (graphDual A)
    · rcases hψ with ⟨y, rfl⟩
      rw [splitGraphFenchelDualObjective_onGraphDual f g A h_problem y]
      exact le_sSup ⟨y, rfl⟩
    · rw [splitGraphFenchelDualObjective_eqBot_of_notMemGraphDualRange f g A ψ hψ]
      exact bot_le
  · refine sSup_le ?_
    intro r hr
    rcases hr with ⟨y, rfl⟩
    rw [← splitGraphFenchelDualObjective_onGraphDual f g A h_problem y]
    exact le_sSup ⟨graphDual A y, rfl⟩

/-- The primal-space linear-composite Lagrange dual objective agrees with the algebraic-dual objective
evaluated at the Riesz image `toDualMap ℝ V y`. -/
private theorem primalDualObjective_eqDualOwner
    (f : E → EReal) (g : V → EReal) (A : E →ₗ[ℝ] V) (y : V) :
    dual_based_proximal_gradient_lagrange_dual_objective_primal f g A y =
      dual_based_proximal_gradient_lagrange_dual_objective f g A (toDualMap ℝ V y) := by
  -- Rewrite the primal-space formula through the canonical dual-space owner.
  calc
    dual_based_proximal_gradient_lagrange_dual_objective_primal f g A y =
        -dual_based_proximal_gradient_dual_F_term f A (toDualMap ℝ V y) -
          dual_based_proximal_gradient_dual_G_term g (toDualMap ℝ V y) := by
          rw [dual_based_proximal_gradient_lagrange_dual_objective_primal_apply,
            ← dual_based_proximal_gradient_dual_F_primal_apply (f := f) (A := A) (y := y),
            ← dual_based_proximal_gradient_dual_G_primal_apply (g := g) (y := y)]
    _ =
        dual_based_proximal_gradient_lagrange_dual_objective
          f g A (toDualMap ℝ V y) := by
          rw [dual_based_proximal_gradient_lagrange_dual_objective_apply,
            dual_based_proximal_gradient_dual_F_term_apply,
            dual_based_proximal_gradient_dual_G_term_apply]

/-- Every primal-space dual value is bounded above by the linear-composite
dual supremum. -/
private theorem primalDualObjective_leDualProblemValue
    (f : E → EReal) (g : V → EReal) (A : E →ₗ[ℝ] V) (y : V) :
    dual_based_proximal_gradient_lagrange_dual_objective_primal f g A y ≤
      dual_based_proximal_gradient_lagrange_dual_problem_value f g A := by
  -- Compare the primal-space value with the defining supremum of the canonical dual owner.
  rw [dual_based_proximal_gradient_lagrange_dual_problem_value_eq_sSup]
  calc
    dual_based_proximal_gradient_lagrange_dual_objective_primal f g A y =
        dual_based_proximal_gradient_lagrange_dual_objective f g A (toDualMap ℝ V y) :=
      primalDualObjective_eqDualOwner f g A y
    _ ≤ sSup (Set.range (dual_based_proximal_gradient_lagrange_dual_objective f g A)) := by
      exact le_sSup ⟨toDualMap ℝ V y, rfl⟩

/-- Riesz representation transports the canonical dual-space value back
to the primal-space linear-composite Lagrange dual objective. -/
private theorem primalDualObjective_eqDualOwner_ofDual
    (f : E → EReal) (g : V → EReal) (A : E →ₗ[ℝ] V) (yDual : Module.Dual ℝ V) :
    let y : V := (toDual ℝ V).symm (LinearMap.toContinuousLinearMap yDual)
    dual_based_proximal_gradient_lagrange_dual_objective_primal f g A y =
      dual_based_proximal_gradient_lagrange_dual_objective f g A yDual := by
  let y : V := (toDual ℝ V).symm (LinearMap.toContinuousLinearMap yDual)
  have hyDual_cont :
      (toDual ℝ V y : StrongDual ℝ V) = LinearMap.toContinuousLinearMap yDual := by
    exact LinearIsometryEquiv.apply_symm_apply (toDual ℝ V) (LinearMap.toContinuousLinearMap yDual)
  have hyDual :
      ((toDualMap ℝ V y : StrongDual ℝ V) : Module.Dual ℝ V) = yDual := by
    ext v
    change (toDual ℝ V y) v = yDual v
    simpa using congrArg (fun φ : StrongDual ℝ V ↦ φ v) hyDual_cont
  calc
    dual_based_proximal_gradient_lagrange_dual_objective_primal f g A y =
        dual_based_proximal_gradient_lagrange_dual_objective f g A (toDualMap ℝ V y) :=
      primalDualObjective_eqDualOwner f g A y
    _ = dual_based_proximal_gradient_lagrange_dual_objective f g A yDual := by
      rw [hyDual]

/-- Under the dual-based proximal-gradient problem hypotheses, the infimum of
`x ↦ f x + g (A x)` equals the supremum of the Lagrange dual objective
`y ↦ -f*(Aᵀ y) - g*(-y)` on the algebraic dual. -/
theorem _root_.dual_based_proximal_gradient_problem_strong_duality
    (f : E → EReal) (g : V → EReal) (A : E →ₗ[ℝ] V) (σ : PosReal)
    (h_problem : IsDualBasedProximalGradientProblem f g A σ) :
    sInf (Set.range (f + (g ∘ A))) =
      dual_based_proximal_gradient_lagrange_dual_problem_value f g A := by
  have hf_convex : is_convex_function f := by
    rw [is_convex_function_iff_convexOn_toReal (fun x _ ↦ h_problem.ne_bot x)]
    exact (h_problem.f_strongly_convex.strictConvexOn σ.2).convexOn
  have hsplit_convex : is_convex_function (admm_objective f g) :=
    admm_objective_convex h_problem.toIsProperExtendedRealFunction h_problem.g_proper
      hf_convex h_problem.g_convex
  calc
    sInf (Set.range (f + (g ∘ A))) =
        sInf (Set.range (admm_objective f g + extendedIndicator (Set.univ.graphOn A))) :=
      splitPrimalValue_eqFenchelPrimalInfimum f g A h_problem
    _ = fenchel_dual_problem_value (admm_objective f g)
          (extendedIndicator (Set.univ.graphOn A)) :=
      fenchel_duality_value_eq _ _
        (admm_objective_proper h_problem.toIsProperExtendedRealFunction h_problem.g_proper)
        (graphIndicator_proper A) hsplit_convex (graphIndicator_convex A)
        (splitGraphFenchelQualification_nonempty f g A h_problem)
    _ = dual_based_proximal_gradient_lagrange_dual_problem_value f g A :=
      splitGraphFenchelDualProblemValue_eqLagrangeDualProblemValue f g A h_problem

section

variable (f : E → EReal) (g : V → EReal) (A : E →ₗ[ℝ] V)

/-- An argmax point of `x ↦ ⟪x, Aᵀ yBar⟫ - f x` attains the conjugate
value `(f∗) (A.adjoint yBar)`. -/
lemma _root_.conjugate_primal_eq_pairing_sub_of_mem_primal_argmax
    (σ : PosReal)
    (h_problem : IsDualBasedProximalGradientProblem f g A σ)
    (yBar : V)
    (xBar : E)
    (hxBar : xBar ∈ dual_proximal_gradient_primal_x_argmax f A yBar) :
    conjugate_function_primal f (A.adjoint yBar) =
      (((inner ℝ xBar (A.adjoint yBar) : ℝ) : EReal) - f xBar) := by
  -- Reinterpret the primal-space argmax condition as the algebraic-dual attainment statement.
  have hmax :
      IsMaxOn
        (fun x : E ↦
          (((InnerProductSpace.toDualMap ℝ E (A.adjoint yBar)) x : EReal) - f x))
        Set.univ xBar := by
    simpa [mem_dual_proximal_gradient_primal_x_argmax_iff,
      InnerProductSpace.toDualMap_apply_apply, real_inner_comm] using hxBar
  -- The argmax condition gives the exact conjugate equality.
  have hconj :
      conjugate_function_primal f (A.adjoint yBar) =
        ((((InnerProductSpace.toDualMap ℝ E (A.adjoint yBar)) xBar : ℝ) : EReal) - f xBar) := by
    rw [conjugate_function_primal_apply]
    exact
      (conjugate_function_eq_iff_isMaxOn_pairing_sub_function
        f xBar (InnerProductSpace.toDualMap ℝ E (A.adjoint yBar))).2 hmax
  simpa [InnerProductSpace.toDualMap_apply_apply, real_inner_comm] using hconj

/-- A primal argmax point at `yBar` minimizes the shifted objective
`x ↦ f x - ⟪x, Aᵀ yBar⟫` over the whole space. -/
lemma _root_.isMinOn_shifted_objective_of_mem_primal_argmax
    (σ : PosReal)
    (h_problem : IsDualBasedProximalGradientProblem f g A σ)
    (yBar : V)
    (xBar : E)
    (hxBar : xBar ∈ dual_proximal_gradient_primal_x_argmax f A yBar) :
    IsMinOn
      (fun x : E ↦ f x - (((inner ℝ x (A.adjoint yBar) : ℝ) : EReal)))
      Set.univ xBar := by
  -- Rewrite the argmax objective as the negation of the shifted objective.
  have hmax :
      IsMaxOn
        (fun x : E ↦
          -((f x) - (((inner ℝ x (A.adjoint yBar) : ℝ) : EReal))))
        Set.univ xBar := by
    simpa [mem_dual_proximal_gradient_primal_x_argmax_iff, ereal_neg_sub_real] using hxBar
  -- Negating the max inequality turns it into the desired min inequality.
  rw [isMinOn_univ_iff]
  intro x
  have hle :
      -((f x) - (((inner ℝ x (A.adjoint yBar) : ℝ) : EReal))) ≤
        -((f xBar) - (((inner ℝ xBar (A.adjoint yBar) : ℝ) : EReal))) :=
    (isMaxOn_univ_iff.mp hmax) x
  simpa using (EReal.neg_le_neg_iff.mp hle)

/-- Every primal minimizer has finite `f`-value, because the qualification
point provides a finite comparison value for the primal objective. -/
lemma _root_.primal_minimizer_mem_effective_domain
    (σ : PosReal)
    (h_problem : IsDualBasedProximalGradientProblem f g A σ)
    (xStar : E)
    (hxStar : IsMinOn (f + (g ∘ A)) Set.univ xStar) :
    xStar ∈ effective_domain f := by
  obtain ⟨xHat, hxHat, zHat, hzHat, hAz⟩ := h_problem.exists_mem_intrinsicInterior_map_eq
  have hxHat_eff : xHat ∈ effective_domain f := intrinsicInterior_subset hxHat
  have hzHat_eff : zHat ∈ effective_domain g := intrinsicInterior_subset hzHat
  have hle :
      (f + (g ∘ A)) xStar ≤
        (f + (g ∘ A)) xHat :=
    (isMinOn_univ_iff.mp hxStar) xHat
  -- The qualification point yields a finite primal value to compare against the minimizer.
  have hcomp_xHat_ne_top :
      (f + (g ∘ A)) xHat ≠ ⊤ := by
    simpa [Pi.add_apply, Function.comp_apply, hAz] using
      (ne_of_lt (EReal.add_lt_top (ne_of_lt hxHat_eff) (ne_of_lt hzHat_eff)))
  have hcomp_xStar_ne_top :
      (f + (g ∘ A)) xStar ≠ ⊤ := by
    exact ne_of_lt (lt_of_le_of_lt hle (lt_top_iff_ne_top.mpr hcomp_xHat_ne_top))
  -- If `f xStar = ⊤`, then the whole composite objective is `⊤`, contradicting minimality.
  have hfxStar_ne_top : f xStar ≠ ⊤ := by
    intro hfxStar_top
    have hcomp_top :
        (f + (g ∘ A)) xStar = ⊤ := by
      rw [Pi.add_apply, Function.comp_apply, hfxStar_top]
      simp [h_problem.g_proper.ne_bot (A xStar)]
    exact hcomp_xStar_ne_top hcomp_top
  exact mem_effective_domain.mpr (lt_top_iff_ne_top.mpr hfxStar_ne_top)

/-- Subtracting the finite linear term `⟪x, Aᵀ yBar⟫` does not change the
effective domain of `f`. -/
lemma _root_.shifted_objective_effective_domain_eq
    (σ : PosReal)
    (h_problem : IsDualBasedProximalGradientProblem f g A σ)
    (yBar : V) :
    effective_domain
        (fun x : E ↦ f x - (((inner ℝ x (A.adjoint yBar) : ℝ) : EReal))) =
      effective_domain f := by
  ext x
  constructor
  · intro hx
    -- A finite subtraction can only be infinite above when `f x` already is.
    change f x < ⊤
    refine lt_top_iff_ne_top.mpr ?_
    intro hfx_top
    have hshift_top :
        f x - (((inner ℝ x (A.adjoint yBar) : ℝ) : EReal)) = ⊤ := by
      rw [hfx_top]
      simp
    exact (ne_of_lt hx) hshift_top
  · intro hx
    -- Adding a finite affine term preserves finiteness from above.
    simpa [sub_eq_add_neg] using
      (EReal.add_lt_top (ne_of_lt hx) (EReal.coe_ne_top (-inner ℝ x (A.adjoint yBar))))

/-- The shifted objective inherits the strong-convexity gap
`(σ / 2) ‖x - xBar‖² ≤ φ(x) - φ(xBar)` from `f`. -/
lemma _root_.shifted_objective_gap_ge_half_sigma_sqdist_of_mem_primal_argmax
    (σ : PosReal)
    (h_problem : IsDualBasedProximalGradientProblem f g A σ)
    (yBar : V)
    (xBar : E)
    (hxBar : xBar ∈ dual_proximal_gradient_primal_x_argmax f A yBar)
    (x : E)
    (hx : x ∈ effective_domain f) :
    ((((σ : ℝ) / 2) * ‖x - xBar‖ ^ (2 : ℕ) : ℝ) : EReal) ≤
      (f x - (((inner ℝ x (A.adjoint yBar) : ℝ) : EReal))) -
        (f xBar - (((inner ℝ xBar (A.adjoint yBar) : ℝ) : EReal))) := by
  let φ : E → EReal := fun z ↦ f z - (((inner ℝ z (A.adjoint yBar) : ℝ) : EReal))
  -- Transport strong convexity to the shifted objective to obtain quadratic growth.
  have hdomShift : effective_domain φ = effective_domain f := by
    simpa [φ] using shifted_objective_effective_domain_eq
      (f := f) (g := g) (A := A) σ h_problem yBar
  have hne_bot_shift : ∀ z : E, φ z ≠ ⊥ := by
    intro z
    -- The shifted objective is `f z` plus a finite real term, so it still avoids `⊥`.
    simpa [φ, sub_eq_add_neg, EReal.add_ne_bot_iff] using
      (show f z ≠ ⊥ ∧ (((-inner ℝ z (A.adjoint yBar) : ℝ) : EReal) ≠ ⊥) from
        ⟨h_problem.ne_bot z, EReal.coe_ne_bot _⟩)
  have htoRealShift :
      ∀ {z : E}, z ∈ effective_domain φ →
        (φ z).toReal = (f z).toReal - inner ℝ z (A.adjoint yBar) := by
    intro z hz
    have hz_dom : z ∈ effective_domain f := by
      simpa [hdomShift] using hz
    have hz_top : f z ≠ ⊤ := ne_of_lt hz_dom
    have hz_bot : f z ≠ ⊥ := h_problem.ne_bot z
    rw [show φ z = f z + (((-inner ℝ z (A.adjoint yBar) : ℝ) : EReal)) by
      simp [φ, sub_eq_add_neg],
      EReal.toReal_add hz_top hz_bot (EReal.coe_ne_top _) (EReal.coe_ne_bot _)]
    simp [EReal.coe_toReal hz_top hz_bot, sub_eq_add_neg]
  have hstrongShift :
      StrongConvexOn (effective_domain φ) (σ : ℝ) (fun z ↦ (φ z).toReal) := by
    refine ⟨?_, ?_⟩
    · simpa [hdomShift] using h_problem.f_strongly_convex.1
    · intro z hz w hw a b ha hb hab
      have hz_dom : z ∈ effective_domain f := by
        simpa [hdomShift] using hz
      have hw_dom : w ∈ effective_domain f := by
        simpa [hdomShift] using hw
      have hzw_dom : a • z + b • w ∈ effective_domain f :=
        h_problem.f_strongly_convex.1 hz_dom hw_dom ha hb hab
      have hzw_shift : a • z + b • w ∈ effective_domain φ := by
        simpa [hdomShift] using hzw_dom
      have hbase := h_problem.f_strongly_convex.2 hz_dom hw_dom ha hb hab
      have hinner :
          inner ℝ (a • z + b • w) (A.adjoint yBar) =
            a * inner ℝ z (A.adjoint yBar) + b * inner ℝ w (A.adjoint yBar) := by
        rw [inner_add_left, inner_smul_left, inner_smul_left]
        simp
      calc
        (φ (a • z + b • w)).toReal =
            (f (a • z + b • w)).toReal - inner ℝ (a • z + b • w) (A.adjoint yBar) := by
              exact htoRealShift hzw_shift
        _ ≤ a * (f z).toReal + b * (f w).toReal -
            a * b * (((σ : ℝ) / 2) * ‖z - w‖ ^ (2 : ℕ)) -
              inner ℝ (a • z + b • w) (A.adjoint yBar) := by
              exact sub_le_sub_right hbase _
        _ = a * (φ z).toReal + b * (φ w).toReal -
            a * b * (((σ : ℝ) / 2) * ‖z - w‖ ^ (2 : ℕ)) := by
              rw [htoRealShift hz, htoRealShift hw, hinner]
              ring
  have hminShift : IsMinOn φ Set.univ xBar := by
    -- The primal argmax point is exactly the minimizer of the shifted objective.
    simpa [φ] using isMinOn_shifted_objective_of_mem_primal_argmax
      (f := f) (g := g) (A := A) σ h_problem yBar xBar hxBar
  have hxShift : x ∈ effective_domain φ := by
    simpa [hdomShift] using hx
  have hxBarShift : xBar ∈ effective_domain φ := by
    -- Compare against the finite value at `x` to see that the minimizer is finite as well.
    have hle : φ xBar ≤ φ x := (isMinOn_univ_iff.mp hminShift) x
    exact lt_top_iff_ne_top.mpr (lt_top_iff_ne_top.mp (lt_of_le_of_lt hle hxShift))
  let ψ : E → ℝ := fun z ↦ (φ z).toReal
  have hminReal : ∀ {z : E}, z ∈ effective_domain φ → ψ xBar ≤ ψ z := by
    intro z hz
    have hle : φ xBar ≤ φ z := (isMinOn_univ_iff.mp hminShift) z
    exact EReal.toReal_le_toReal hle (hne_bot_shift xBar) (ne_of_lt hz)
  let c : ℝ := ((σ : ℝ) / 2) * ‖x - xBar‖ ^ (2 : ℕ)
  have happrox :
      ∀ n : ℕ, ψ x - ψ xBar ≥ (n : ℝ) / (n + 1 : ℝ) * c := by
    intro n
    let a : ℝ := (n : ℝ) / (n + 1 : ℝ)
    let b : ℝ := 1 / (n + 1 : ℝ)
    have ha : 0 ≤ a := by
      positivity
    have hb : 0 ≤ b := by
      positivity
    have hab : a + b = 1 := by
      dsimp [a, b]
      field_simp
    have hm_dom : a • xBar + b • x ∈ effective_domain φ :=
      hstrongShift.1 hxBarShift hxShift ha hb hab
    have hmin_mid : ψ xBar ≤ ψ (a • xBar + b • x) :=
      hminReal hm_dom
    have hstrong_mid :
        ψ (a • xBar + b • x) ≤
          a * ψ xBar + b * ψ x - a * b * c :=
      by
        simpa [ψ, c, norm_sub_rev] using
          (hstrongShift.2 hxBarShift hxShift ha hb hab)
    have hcombine :
        ψ xBar ≤ a * ψ xBar + b * ψ x - a * b * c :=
      le_trans hmin_mid hstrong_mid
    have hb_pos : 0 < b := by
      positivity
    have hscaled :
        0 ≤ b * (ψ x - ψ xBar - a * c) := by
      have hcombine' : 0 ≤ a * ψ xBar + b * ψ x - a * b * c - ψ xBar := by
        linarith
      have hrewrite :
          a * ψ xBar + b * ψ x - a * b * c - ψ xBar =
            b * (ψ x - ψ xBar - a * c) := by
        have ha' : a = 1 - b := by
          linarith
        rw [ha']
        ring
      simpa [hrewrite] using hcombine'
    have hgoal_nonneg :
        0 ≤ ψ x - ψ xBar - a * c := by
      by_contra hneg
      have hneg' : ψ x - ψ xBar - a * c < 0 := lt_of_not_ge hneg
      have : b * (ψ x - ψ xBar - a * c) < 0 := by
        exact mul_neg_of_pos_of_neg hb_pos hneg'
      linarith
    simpa [a, c] using hgoal_nonneg
  have hquadReal :
      ψ x ≥ ψ xBar + c := by
    by_cases hxxBar : x = xBar
    · subst hxxBar
      simp [c]
    · have hc : 0 < c := by
        have hnorm_pos : 0 < ‖x - xBar‖ ^ (2 : ℕ) := by
          exact pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxxBar)) _
        have hσhalf_pos : 0 < ((σ : ℝ) / 2) := by
          exact div_pos σ.2 (by norm_num)
        exact mul_pos hσhalf_pos hnorm_pos
      by_contra hlt
      have hgap_pos : 0 < (c - (ψ x - ψ xBar)) / c := by
        have : 0 < c - (ψ x - ψ xBar) := by
          linarith
        exact div_pos this hc
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hgap_pos
      have hfrac :
          (ψ x - ψ xBar) / c < (n : ℝ) / (n + 1 : ℝ) := by
        have hleft :
            1 - (1 / (n + 1 : ℝ)) > 1 - ((c - (ψ x - ψ xBar)) / c) := by
          linarith
        have hleft' : (n : ℝ) / (n + 1 : ℝ) = 1 - 1 / (n + 1 : ℝ) := by
          field_simp
          ring
        have hright' : 1 - ((c - (ψ x - ψ xBar)) / c) = (ψ x - ψ xBar) / c := by
          have hc_ne : (c : ℝ) ≠ 0 := ne_of_gt hc
          field_simp [hc_ne]
          ring
        linarith
      have hlt' : ψ x - ψ xBar < (n : ℝ) / (n + 1 : ℝ) * c := by
        have hmul := mul_lt_mul_of_pos_right hfrac hc
        have hc_ne : (c : ℝ) ≠ 0 := ne_of_gt hc
        field_simp [hc_ne] at hmul
        have hn1pos : 0 < (n + 1 : ℝ) := by
          positivity
        have hmul' : (ψ x - ψ xBar) * (n + 1 : ℝ) < (n : ℝ) * c := by
          simpa [mul_comm, mul_left_comm, mul_assoc] using hmul
        have hdiv :
            ψ x - ψ xBar < ((n : ℝ) * c) / (n + 1 : ℝ) := by
          have hmul'' :
              (ψ x - ψ xBar) * (n + 1 : ℝ) <
                (((n : ℝ) * c) / (n + 1 : ℝ)) * (n + 1 : ℝ) := by
            simpa [hn1pos.ne', div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hmul'
          have hdiv' :
              ((ψ x - ψ xBar) * (n + 1 : ℝ)) / (n + 1 : ℝ) <
                ((n : ℝ) * c) / (n + 1 : ℝ) := by
            exact (div_lt_iff₀ hn1pos).2 hmul''
          simpa [hn1pos.ne', div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hdiv'
        simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hdiv
      have hge' := happrox n
      linarith
  have hx_toReal : ((ψ x : ℝ) : EReal) = φ x := by
    exact EReal.coe_toReal (ne_of_lt hxShift) (hne_bot_shift x)
  have hxBar_toReal : ((ψ xBar : ℝ) : EReal) = φ xBar := by
    exact EReal.coe_toReal (ne_of_lt hxBarShift) (hne_bot_shift xBar)
  have hquad :
      φ xBar + (((c : ℝ) : EReal)) ≤ φ x := by
    -- Push the real-valued quadratic gap back to `EReal` using finiteness on both endpoints.
    have hcoe :
        (((ψ xBar + c : ℝ) : EReal) ≤ ((ψ x : ℝ) : EReal)) := by
      exact EReal.coe_le_coe_iff.mpr hquadReal
    simpa [ψ, c, hx_toReal, hxBar_toReal, add_assoc] using hcoe
  -- Convert the additive lower bound into the subtraction form used in the target statement.
  exact
    (EReal.le_sub_iff_add_le
      (.inl (hne_bot_shift xBar))
      (.inr (ne_of_lt hxShift))).2 (by simpa [add_comm] using! hquad)

/-- Under the dual-based proximal-gradient problem hypotheses, any global minimizer
of `x ↦ f x + g (A x)` attains the Lagrange dual supremum as its primal value. -/
lemma _root_.primal_minimizer_value_eq_dual_problem_value
    (σ : PosReal)
    (h_problem : IsDualBasedProximalGradientProblem f g A σ)
    (xStar : E)
    (hxStar : IsMinOn (f + (g ∘ A)) Set.univ xStar) :
    (f + (g ∘ A)) xStar =
      dual_based_proximal_gradient_lagrange_dual_problem_value f g A := by
  have hglb :
      IsGLB
        (Set.range (f + (g ∘ A)))
        ((f + (g ∘ A)) xStar) := by
    simpa using! hxStar.isGLB (by simp : xStar ∈ (Set.univ : Set E))
  calc
    (f + (g ∘ A)) xStar = sInf (Set.range (f + (g ∘ A))) :=
      (hglb.csInf_eq ⟨(f + (g ∘ A)) xStar, ⟨xStar, rfl⟩⟩).symm
    _ = dual_based_proximal_gradient_lagrange_dual_problem_value f g A :=
      dual_based_proximal_gradient_problem_strong_duality f g A σ h_problem

/-- Fenchel's inequality at `(-yBar)` gives
`-(g∗) (-yBar) ≤ g z + ⟪yBar, z⟫`. -/
lemma _root_.fenchel_neg_conjugate_le_primal_plus_pairing
    (σ : PosReal)
    (h_problem : IsDualBasedProximalGradientProblem f g A σ)
    (yBar : V)
    (z : V) :
    -(conjugate_function_primal g (-yBar)) ≤ g z + (((inner ℝ yBar z : ℝ) : EReal)) := by
  have hconj_ne_bot : conjugate_function_primal g (-yBar) ≠ ⊥ := by
    exact
      (dual_based_proximal_gradient_dual_G_primal_proper
        (g := g) h_problem.g_proper h_problem.g_convex).ne_bot yBar
  -- Start from Fenchel's inequality at the dual point `-yBar`.
  have hfenchel :
      (((-inner ℝ yBar z : ℝ) : EReal)) ≤ g z + conjugate_function_primal g (-yBar) := by
    simpa [conjugate_function_primal_apply, InnerProductSpace.toDualMap_apply_apply,
      inner_neg_left, add_comm] using
      (fenchel_inequality g z (InnerProductSpace.toDualMap ℝ V (-yBar)) h_problem.g_proper)
  -- Move the conjugate term left, then move the finite pairing term back to the right.
  have hsub :
      -(conjugate_function_primal g (-yBar)) - (((inner ℝ yBar z : ℝ) : EReal)) ≤ g z := by
    have htmp :
        (((-inner ℝ yBar z : ℝ) : EReal) - conjugate_function_primal g (-yBar)) ≤ g z :=
      (EReal.sub_le_iff_le_add
        (.inl hconj_ne_bot)
        (.inr (h_problem.g_proper.ne_bot z))).2 hfenchel
    simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using htmp
  exact
    (EReal.sub_le_iff_le_add
      (.inl (EReal.coe_ne_bot _))
      (.inr (h_problem.g_proper.ne_bot z))).1 hsub

/-- Under the dual-based proximal-gradient problem hypotheses, the adjoint-based
Lagrange dual objective never takes the value `⊤`. -/
lemma _root_.dual_objective_ne_top
    (σ : PosReal)
    (h_problem : IsDualBasedProximalGradientProblem f g A σ)
    (yBar : V) :
    dual_based_proximal_gradient_lagrange_dual_objective_primal f g A yBar ≠ ⊤ := by
  have hF_finite :=
    dual_based_proximal_gradient_dual_F_primal_finite_valued
      (σ := σ) (f := f) (A := A)
      h_problem.toIsProperExtendedRealFunction h_problem.f_closed h_problem.f_strongly_convex yBar
  have hG_ne_bot : conjugate_function_primal g (-yBar) ≠ ⊥ := by
    exact
      (dual_based_proximal_gradient_dual_G_primal_proper
        (g := g) h_problem.g_proper h_problem.g_convex).ne_bot yBar
  by_cases hG_top : conjugate_function_primal g (-yBar) = ⊤
  · -- If `g*(-yBar) = ⊤`, then the dual objective is `⊥`, hence certainly not `⊤`.
    rw [dual_based_proximal_gradient_lagrange_dual_objective_primal_apply, hG_top]
    simp
  · have hF_val :
        ((((conjugate_function_primal f (A.adjoint yBar)).toReal : ℝ) : EReal)) = conjugate_function_primal f (A.adjoint yBar) := by
        exact EReal.coe_toReal hF_finite.2.ne hF_finite.1
    have hG_val :
        ((((conjugate_function_primal g (-yBar)).toReal : ℝ) : EReal)) = conjugate_function_primal g (-yBar) := by
        exact EReal.coe_toReal hG_top hG_ne_bot
    -- When both conjugate terms are finite, the dual objective is a finite `EReal` value.
    have hfinite_ne_top :
        -((((conjugate_function_primal f (A.adjoint yBar)).toReal : ℝ) : EReal)) -
          ((((conjugate_function_primal g (-yBar)).toReal : ℝ) : EReal)) ≠ ⊤ := by
      rw [sub_eq_add_neg]
      have hcoe :
          -((((conjugate_function_primal f (A.adjoint yBar)).toReal : ℝ) : EReal)) +
            -((((conjugate_function_primal g (-yBar)).toReal : ℝ) : EReal)) =
            (((-(conjugate_function_primal f (A.adjoint yBar)).toReal + -(conjugate_function_primal g (-yBar)).toReal : ℝ)) : EReal) := by
              rw [← EReal.coe_neg, ← EReal.coe_neg, ← EReal.coe_add]
      rw [hcoe]
      exact EReal.coe_ne_top _
    intro htop
    have htop' :
        -((((conjugate_function_primal f (A.adjoint yBar)).toReal : ℝ) : EReal)) -
          ((((conjugate_function_primal g (-yBar)).toReal : ℝ) : EReal)) = ⊤ := by
      -- Rewrite the dual objective back to its real-coercion normal form before
      -- contradicting finiteness above.
      calc
        -((((conjugate_function_primal f (A.adjoint yBar)).toReal : ℝ) : EReal)) -
            ((((conjugate_function_primal g (-yBar)).toReal : ℝ) : EReal)) =
          -(conjugate_function_primal f (A.adjoint yBar)) - conjugate_function_primal g (-yBar) := by
            rw [hF_val, hG_val]
        _ = ⊤ := by
            simpa [dual_based_proximal_gradient_lagrange_dual_objective_primal_apply] using htop
    exact hfinite_ne_top htop'

/-- Under the dual-based proximal-gradient problem hypotheses, the dual value at
`yBar` plus `(σ / 2) ‖xBar - xStar‖²` is bounded by the primal value at `xStar`,
where `xBar` is a primal argmax point at `yBar` and `xStar` is a global primal minimizer. -/
lemma _root_.half_sigma_sqdist_add_dual_objective_le_primal_value_of_primal_argmax
    (σ : PosReal)
    (h_problem : IsDualBasedProximalGradientProblem f g A σ)
    (yBar : V)
    (xBar xStar : E)
    (hxBar : xBar ∈ dual_proximal_gradient_primal_x_argmax f A yBar)
    (hxStar : IsMinOn (f + (g ∘ A)) Set.univ xStar) :
    ((((σ : ℝ) / 2) * ‖xBar - xStar‖ ^ (2 : ℕ) : ℝ) : EReal) +
      dual_based_proximal_gradient_lagrange_dual_objective_primal f g A yBar ≤
      (f + (g ∘ A)) xStar := by
  let innerBar : ℝ := inner ℝ xBar (A.adjoint yBar)
  let innerStar : ℝ := inner ℝ xStar (A.adjoint yBar)
  let dualCoeff : ℝ := (conjugate_function_primal f (A.adjoint yBar)).toReal
  have hxStar_dom :
      xStar ∈ effective_domain f := by
    exact primal_minimizer_mem_effective_domain
      (f := f) (g := g) (A := A) σ h_problem xStar hxStar
  have hgap :=
    shifted_objective_gap_ge_half_sigma_sqdist_of_mem_primal_argmax
      (f := f) (g := g) (A := A) σ h_problem yBar xBar hxBar xStar hxStar_dom
  have hF_finite :=
    dual_based_proximal_gradient_dual_F_primal_finite_valued
      (σ := σ) (f := f) (A := A)
      h_problem.toIsProperExtendedRealFunction h_problem.f_closed h_problem.f_strongly_convex yBar
  have hdualCoeff :
      (((dualCoeff : ℝ) : EReal)) = conjugate_function_primal f (A.adjoint yBar) := by
    -- The conjugate of `f` is finite everywhere, so we can safely pass to its real value.
    exact EReal.coe_toReal hF_finite.2.ne hF_finite.1
  have hshift_bar :
      f xBar - (((innerBar : ℝ) : EReal)) = -(conjugate_function_primal f (A.adjoint yBar)) := by
    -- Identify the shifted value at `xBar` with the negative conjugate value.
    calc
      f xBar - (((innerBar : ℝ) : EReal)) =
          -((((innerBar : ℝ) : EReal) - f xBar)) := by
            simpa [innerBar] using (ereal_neg_real_sub (a := f xBar) (r := innerBar)).symm
      _ = -(conjugate_function_primal f (A.adjoint yBar)) := by
            rw [conjugate_primal_eq_pairing_sub_of_mem_primal_argmax
              (f := f) (g := g) (A := A) σ h_problem yBar xBar hxBar]
  have hadj :
      inner ℝ xStar (A.adjoint yBar) = inner ℝ yBar (A xStar) := by
    -- Rewrite the primal-space pairing through the adjoint before the final cancellation step.
    simpa [real_inner_comm] using (LinearMap.adjoint_inner_right A xStar yBar)
  calc
    ((((σ : ℝ) / 2) * ‖xBar - xStar‖ ^ (2 : ℕ) : ℝ) : EReal) +
      dual_based_proximal_gradient_lagrange_dual_objective_primal f g A yBar ≤
        ((f xStar - (((innerStar : ℝ) : EReal))) -
          (f xBar - (((innerBar : ℝ) : EReal)))) +
          dual_based_proximal_gradient_lagrange_dual_objective_primal f g A yBar := by
          simpa [add_assoc, add_left_comm, add_comm, innerBar, innerStar, norm_sub_rev] using
            add_le_add_left hgap (dual_based_proximal_gradient_lagrange_dual_objective_primal f g A yBar)
    _ = (f xStar - (((innerStar : ℝ) : EReal))) +
          (((dualCoeff : ℝ) : EReal) +
            (-(((dualCoeff : ℝ) : EReal)) - conjugate_function_primal g (-yBar))) := by
          rw [hshift_bar, dual_based_proximal_gradient_lagrange_dual_objective_primal_apply,
            hdualCoeff]
          rw [sub_eq_add_neg, sub_eq_add_neg, neg_neg]
          ac_rfl
    _ = (f xStar - (((innerStar : ℝ) : EReal))) - conjugate_function_primal g (-yBar) := by
          rw [ereal_add_real_cancel_sub]
    _ ≤ (f xStar - (((innerStar : ℝ) : EReal))) +
          (g (A xStar) + (((inner ℝ yBar (A xStar) : ℝ) : EReal))) := by
          -- Apply Fenchel to the `g`-term at `z = A xStar`.
          simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using
            add_le_add_left
              (fenchel_neg_conjugate_le_primal_plus_pairing
                (f := f) (g := g) (A := A) σ h_problem yBar (A xStar))
              (f xStar - (((innerStar : ℝ) : EReal)))
    _ = f xStar + g (A xStar) := by
          simpa [innerStar, hadj] using
            (ereal_sub_real_add_real_cancel
              (a := f xStar) (b := g (A xStar)) (r := inner ℝ yBar (A xStar)))
    _ = (f + (g ∘ A)) xStar := by
          rw [Pi.add_apply, Function.comp_apply]

/-- Under the dual-based proximal-gradient problem hypotheses, the extended-real dual
gap at `yBar` bounds `(σ / 2) ‖xBar - xStar‖²`, where `xBar` maximizes
`x ↦ ⟪x, Aᵀ yBar⟫ - f x` and `xStar` minimizes `x ↦ f x + g (A x)`. -/
theorem _root_.half_sigma_sqdist_le_dual_gap_of_primal_argmax
    (σ : PosReal)
    (h_problem : IsDualBasedProximalGradientProblem f g A σ)
    (yBar : V)
    (xBar xStar : E)
    (hxBar : xBar ∈ dual_proximal_gradient_primal_x_argmax f A yBar)
    (hxStar : IsMinOn (f + (g ∘ A)) Set.univ xStar) :
    ((((σ : ℝ) / 2) * ‖xBar - xStar‖ ^ (2 : ℕ) : ℝ) : EReal) ≤
      dual_based_proximal_gradient_lagrange_dual_problem_value f g A -
        dual_based_proximal_gradient_lagrange_dual_objective_primal f g A yBar := by
  have hadd :
      ((((σ : ℝ) / 2) * ‖xBar - xStar‖ ^ (2 : ℕ) : ℝ) : EReal) +
      dual_based_proximal_gradient_lagrange_dual_objective_primal f g A yBar ≤
        dual_based_proximal_gradient_lagrange_dual_problem_value f g A := by
    -- First use the additive inequality against the primal value,
    -- then identify the attained primal value with the dual supremum.
    calc
      ((((σ : ℝ) / 2) * ‖xBar - xStar‖ ^ (2 : ℕ) : ℝ) : EReal) +
      dual_based_proximal_gradient_lagrange_dual_objective_primal f g A yBar ≤
          (f + (g ∘ A)) xStar :=
        half_sigma_sqdist_add_dual_objective_le_primal_value_of_primal_argmax
          (f := f) (g := g) (A := A) σ h_problem yBar xBar xStar hxBar hxStar
      _ = dual_based_proximal_gradient_lagrange_dual_problem_value f g A := by
          simpa using primal_minimizer_value_eq_dual_problem_value
            (f := f) (g := g) (A := A) σ h_problem xStar hxStar
  -- Convert the additive inequality into the displayed dual-gap subtraction form.
  have hq_ne_top : dual_based_proximal_gradient_lagrange_dual_objective_primal f g A yBar ≠ ⊤ :=
    dual_objective_ne_top (f := f) (g := g) (A := A) σ h_problem yBar
  have hqOpt_ne_bot : dual_based_proximal_gradient_lagrange_dual_problem_value f g A ≠ ⊥ := by
    rw [← primal_minimizer_value_eq_dual_problem_value
      (f := f) (g := g) (A := A) σ h_problem xStar hxStar]
    simp [Pi.add_apply, Function.comp_apply,
      h_problem.ne_bot xStar, h_problem.g_proper.ne_bot (A xStar)]
  exact
    (EReal.le_sub_iff_add_le
      (a := ((((σ : ℝ) / 2) * ‖xBar - xStar‖ ^ (2 : ℕ) : ℝ) : EReal))
      (b := dual_based_proximal_gradient_lagrange_dual_objective_primal f g A yBar)
      (c := dual_based_proximal_gradient_lagrange_dual_problem_value f g A)
      (.inr hqOpt_ne_bot)
      (.inl hq_ne_top)).2 hadd

end

/-- Under the dual-based proximal-gradient problem hypotheses, the adjoint-based
Lagrange dual objective `y ↦ -f*(Aᵀ y) - g*(-y)` attains its maximum on `V`. -/
theorem exists_isGreatest_dual
    (f : E → EReal) (g : V → EReal) (A : E →ₗ[ℝ] V) (σ : PosReal)
    (h_problem : IsDualBasedProximalGradientProblem f g A σ) :
    ∃ y : V,
      IsGreatest
        (Set.range (dual_based_proximal_gradient_lagrange_dual_objective_primal f g A))
        (dual_based_proximal_gradient_lagrange_dual_objective_primal f g A y) := by
  have hf_convex : is_convex_function f := by
    rw [is_convex_function_iff_convexOn_toReal (fun x _ ↦ h_problem.ne_bot x)]
    exact (h_problem.f_strongly_convex.strictConvexOn σ.2).convexOn
  have hsplit_convex : is_convex_function (admm_objective f g) :=
    admm_objective_convex h_problem.toIsProperExtendedRealFunction h_problem.g_proper
      hf_convex h_problem.g_convex
  obtain ⟨ψStar, hψStarGreatest⟩ :=
    exists_isGreatest_fenchel_dual_objective (admm_objective f g)
      (extendedIndicator (Set.univ.graphOn A))
      (admm_objective_proper h_problem.toIsProperExtendedRealFunction h_problem.g_proper)
      (graphIndicator_proper A) hsplit_convex (graphIndicator_convex A)
      (splitGraphFenchelQualification_nonempty f g A h_problem)
  by_cases hψStar : ψStar ∈ Set.range (graphDual A)
  · rcases hψStar with ⟨yDual, hyDual⟩
    let y : V := (toDual ℝ V).symm (LinearMap.toContinuousLinearMap yDual)
    refine ⟨y, ?_⟩
    constructor
    · exact ⟨y, rfl⟩
    · rintro r ⟨yBar, rfl⟩
      have hsplit_le :
          fenchel_dual_objective
              (admm_objective f g)
              (extendedIndicator (Set.univ.graphOn A))
              (graphDual A (toDualMap ℝ V yBar)) ≤
            fenchel_dual_objective
              (admm_objective f g)
              (extendedIndicator (Set.univ.graphOn A))
              ψStar := by
        have hmem :
            fenchel_dual_objective
                (admm_objective f g)
                (extendedIndicator (Set.univ.graphOn A))
                (graphDual A (toDualMap ℝ V yBar)) ∈
              Set.range
                (fenchel_dual_objective
                  (admm_objective f g)
                  (extendedIndicator (Set.univ.graphOn A))) := by
          exact ⟨graphDual A (toDualMap ℝ V yBar), rfl⟩
        exact hψStarGreatest.2 hmem
      have hleft :
          dual_based_proximal_gradient_lagrange_dual_objective_primal f g A yBar =
            fenchel_dual_objective
              (admm_objective f g)
              (extendedIndicator (Set.univ.graphOn A))
              (graphDual A (toDualMap ℝ V yBar)) := by
        calc
          dual_based_proximal_gradient_lagrange_dual_objective_primal f g A yBar =
              dual_based_proximal_gradient_lagrange_dual_objective f g A (toDualMap ℝ V yBar) :=
            primalDualObjective_eqDualOwner f g A yBar
          _ =
              fenchel_dual_objective
                (admm_objective f g)
                (extendedIndicator (Set.univ.graphOn A))
                (graphDual A (toDualMap ℝ V yBar)) := by
                  symm
                  exact splitGraphFenchelDualObjective_onGraphDual
                    f g A h_problem (toDualMap ℝ V yBar)
      have hright :
          fenchel_dual_objective
              (admm_objective f g)
              (extendedIndicator (Set.univ.graphOn A))
              ψStar =
            dual_based_proximal_gradient_lagrange_dual_objective_primal f g A y := by
        calc
          fenchel_dual_objective
              (admm_objective f g)
              (extendedIndicator (Set.univ.graphOn A))
              ψStar =
            fenchel_dual_objective
              (admm_objective f g)
              (extendedIndicator (Set.univ.graphOn A))
              (graphDual A yDual) := by
                rw [hyDual]
          _ = dual_based_proximal_gradient_lagrange_dual_objective f g A yDual := by
                exact splitGraphFenchelDualObjective_onGraphDual f g A h_problem yDual
          _ = dual_based_proximal_gradient_lagrange_dual_objective_primal f g A y := by
                symm
                simpa [y] using primalDualObjective_eqDualOwner_ofDual f g A yDual
      calc
        dual_based_proximal_gradient_lagrange_dual_objective_primal f g A yBar =
            fenchel_dual_objective
              (admm_objective f g)
              (extendedIndicator (Set.univ.graphOn A))
              (graphDual A (toDualMap ℝ V yBar)) := hleft
        _ ≤
            fenchel_dual_objective
              (admm_objective f g)
              (extendedIndicator (Set.univ.graphOn A))
              ψStar := hsplit_le
        _ = dual_based_proximal_gradient_lagrange_dual_objective_primal f g A y := hright
  · have hψStar_bot :
        fenchel_dual_objective
            (admm_objective f g)
            (extendedIndicator (Set.univ.graphOn A))
            ψStar = ⊥ := by
      exact splitGraphFenchelDualObjective_eqBot_of_notMemGraphDualRange f g A ψStar hψStar
    have hall_bot :
        ∀ y : V, dual_based_proximal_gradient_lagrange_dual_objective_primal f g A y = ⊥ := by
      intro y
      have hsplit_le :
          fenchel_dual_objective
              (admm_objective f g)
              (extendedIndicator (Set.univ.graphOn A))
              (graphDual A (toDualMap ℝ V y)) ≤
            fenchel_dual_objective
              (admm_objective f g)
              (extendedIndicator (Set.univ.graphOn A))
              ψStar := by
        have hmem :
            fenchel_dual_objective
                (admm_objective f g)
                (extendedIndicator (Set.univ.graphOn A))
                (graphDual A (toDualMap ℝ V y)) ∈
              Set.range
                (fenchel_dual_objective
                  (admm_objective f g)
                  (extendedIndicator (Set.univ.graphOn A))) := by
          exact ⟨graphDual A (toDualMap ℝ V y), rfl⟩
        exact hψStarGreatest.2 hmem
      have hsplit_bot :
          fenchel_dual_objective
              (admm_objective f g)
              (extendedIndicator (Set.univ.graphOn A))
              (graphDual A (toDualMap ℝ V y)) = ⊥ := by
        exact le_bot_iff.mp <|
          calc
            fenchel_dual_objective
                (admm_objective f g)
                (extendedIndicator (Set.univ.graphOn A))
                (graphDual A (toDualMap ℝ V y)) ≤
              fenchel_dual_objective
                (admm_objective f g)
                (extendedIndicator (Set.univ.graphOn A))
                ψStar := hsplit_le
            _ = ⊥ := hψStar_bot
      calc
        dual_based_proximal_gradient_lagrange_dual_objective_primal f g A y =
            dual_based_proximal_gradient_lagrange_dual_objective f g A (toDualMap ℝ V y) :=
          primalDualObjective_eqDualOwner f g A y
        _ =
            fenchel_dual_objective
              (admm_objective f g)
              (extendedIndicator (Set.univ.graphOn A))
              (graphDual A (toDualMap ℝ V y)) := by
                symm
                exact splitGraphFenchelDualObjective_onGraphDual f g A h_problem (toDualMap ℝ V y)
        _ = ⊥ := hsplit_bot
    refine ⟨0, ?_⟩
    constructor
    · exact ⟨0, rfl⟩
    · rintro r ⟨y, rfl⟩
      rw [hall_bot y, hall_bot 0]

/-- The linear-composite Lagrange dual supremum is finite. -/
private theorem dualBasedDualProblemValue_finite
    (f : E → EReal) (g : V → EReal) (A : E →ₗ[ℝ] V) {σ : PosReal}
    (h_problem : IsDualBasedProximalGradientProblem f g A σ) :
    ∃ r : ℝ, dual_based_proximal_gradient_lagrange_dual_problem_value f g A = (r : EReal) := by
  obtain ⟨xHat, hxHat, zHat, hzHat, hAz⟩ := h_problem.exists_mem_intrinsicInterior_map_eq
  have hxHat_eff : xHat ∈ effective_domain f := intrinsicInterior_subset hxHat
  have hzHat_eff : zHat ∈ effective_domain g := intrinsicInterior_subset hzHat
  have hpOpt_le :
      sInf (Set.range (f + (g ∘ A))) ≤
        (f + (g ∘ A)) xHat := by
    exact sInf_le ⟨xHat, rfl⟩
  have hprimal_val_ne_top :
      (f + (g ∘ A)) xHat ≠ ⊤ := by
    simpa [Pi.add_apply, Function.comp_apply, hAz] using
      (ne_of_lt (EReal.add_lt_top (ne_of_lt hxHat_eff) (ne_of_lt hzHat_eff)))
  have hpOpt_ne_top :
      sInf (Set.range (f + (g ∘ A))) ≠ ⊤ := by
    exact lt_top_iff_ne_top.mp (lt_of_le_of_lt hpOpt_le (lt_top_iff_ne_top.mpr hprimal_val_ne_top))
  let hGproper :=
    dual_based_proximal_gradient_dual_G_primal_proper
      (g := g)
      h_problem.g_proper
      h_problem.g_convex
  rcases hGproper.effective_domain_nonempty with ⟨y0, hy0⟩
  have hF_finite :=
    dual_based_proximal_gradient_dual_F_primal_finite_valued
      (σ := σ)
      (f := f)
      (A := A)
      h_problem.toIsProperExtendedRealFunction
      h_problem.f_closed
      h_problem.f_strongly_convex
      y0
  have hnegF_ne_bot : -(conjugate_function_primal f (A.adjoint y0)) ≠ ⊥ := by
    intro hbot
    have htop : conjugate_function_primal f (A.adjoint y0) = ⊤ := by
      simpa using congrArg Neg.neg hbot
    exact hF_finite.2.ne htop
  have hGy_ne_top : conjugate_function_primal g (-y0) ≠ ⊤ := by
    simpa [effective_domain] using (mem_effective_domain.mp hy0).ne
  have hnegG_ne_bot : -(conjugate_function_primal g (-y0)) ≠ ⊥ := by
    intro hbot
    have htop : conjugate_function_primal g (-y0) = ⊤ := by
      simpa using congrArg Neg.neg hbot
    exact hGy_ne_top htop
  have hdualValue_ne_bot :
      dual_based_proximal_gradient_lagrange_dual_objective_primal f g A y0 ≠ ⊥ := by
    rw [dual_based_proximal_gradient_lagrange_dual_objective_primal_apply, sub_eq_add_neg]
    exact EReal.add_ne_bot_iff.mpr ⟨hnegF_ne_bot, hnegG_ne_bot⟩
  have hqOpt_ne_bot :
      dual_based_proximal_gradient_lagrange_dual_problem_value f g A ≠ ⊥ := by
    have hle :
        dual_based_proximal_gradient_lagrange_dual_objective_primal f g A y0 ≤
          dual_based_proximal_gradient_lagrange_dual_problem_value f g A := by
      exact primalDualObjective_leDualProblemValue f g A y0
    intro hbot
    rw [hbot] at hle
    exact hdualValue_ne_bot (le_bot_iff.mp hle)
  have hqOpt_ne_top :
      dual_based_proximal_gradient_lagrange_dual_problem_value f g A ≠ ⊤ := by
    rw [← dual_based_proximal_gradient_problem_strong_duality f g A σ h_problem]
    exact hpOpt_ne_top
  refine ⟨(dual_based_proximal_gradient_lagrange_dual_problem_value f g A).toReal, ?_⟩
  exact (EReal.coe_toReal hqOpt_ne_top hqOpt_ne_bot).symm

end DualBasedProximalGradient
