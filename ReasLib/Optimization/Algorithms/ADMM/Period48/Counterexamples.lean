/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Polytope
public import ReasLib.Optimization.Algorithms.ADMM.FiniteObjectivesAndGrowth
public import ReasLib.Optimization.Algorithms.ADMM.Period48.Threshold
public import ReasLib.Optimization.Algorithms.ADMM.SmoothCycle
import ReasLib.Optimization.Algorithms.ADMM.Period48.CriticalCycle
import ReasLib.Optimization.Algorithms.ADMM.Period48.Trajectory
import ReasLib.Optimization.Problems.ADMM.ConsensusOptimality
import Mathlib.Analysis.Matrix.Order
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Tactic.NormNum

/-!
# Period-48 counterexamples for consensus ADMM

A single pair of compact convex polytopes in `ℝ⁹⁶` gives an exact period-48
trajectory for every multiplier factor at or above the critical value, with a
constant positive residual norm. At the critical value, smooth strongly convex
and finite closed convex piecewise-quadratic objectives admit periodic
trajectories of constant positive objective value. A further piecewise-quadratic
construction makes the residual norm and objective value grow geometrically.
All the examples have unique updates and an optimal KKT triple at the origin.
-/

public section

namespace ConsensusADMM

open scoped MatrixOrder

/-- Every factor on the critical half-line is positive. -/
private lemma criticalFactorLE_imp_pos {γ : ℝ} (lowerBound : criticalFactor ≤ γ) :
    0 < γ := by
  -- Transitivity transfers positivity of the endpoint to the whole half-line.
  exact criticalFactor_pos.trans_le lowerBound

/-- An injective family indexed by `Fin 48`, read cyclically along `ℕ`, has
minimal positive period `48`. -/
private lemma fin48Sequence_exactPeriod {α : Type u} (phase : Fin 48 → α)
    (phase_injective : Function.Injective phase) :
    Function.Periodic (fun k : ℕ ↦ phase (Fin.ofNat 48 k)) 48 ∧
      ∀ n, 0 < n →
        Function.Periodic (fun k : ℕ ↦ phase (Fin.ofNat 48 k)) n → 48 ≤ n := by
  -- Adding 48 does not change the residue class indexing the phase family.
  constructor
  · intro k
    apply congrArg phase
    ext
    simp [Fin.ofNat]
  -- Any other positive period identifies phase `n` with phase zero; injectivity
  -- therefore forces divisibility by 48 and hence the desired lower bound.
  · intro n n_pos periodic
    have phase_eq : Fin.ofNat 48 n = Fin.ofNat 48 0 := by
      apply phase_injective
      simpa using periodic 0
    have mod_eq_zero : n % 48 = 0 := by
      have value_eq := congrArg Fin.val phase_eq
      simpa [Fin.ofNat] using value_eq
    have divides : 48 ∣ n := Nat.dvd_of_mod_eq_zero mod_eq_zero
    exact Nat.le_of_dvd n_pos divides

/-- A post-update ADMM state identified with an injective cyclic family of 48
phases has exact period `48`. -/
private lemma hasExactPeriod_of_fin48State {E : Type u}
    (x y dual : ℕ → E) (phase : Fin 48 → E × E × E)
    (phase_injective : Function.Injective phase)
    (state_eq : ∀ k, (x (k + 1), y (k + 1), dual (k + 1)) = phase (Fin.ofNat 48 k)) :
    HasExactPeriod 48 x y dual := by
  -- Transfer periodicity and its minimality from the injective finite family to
  -- the displayed post-update state without unfolding any cycle construction.
  rw [exactPeriod_iff]
  obtain ⟨phase_periodic, phase_minimal⟩ :=
    fin48Sequence_exactPeriod phase phase_injective
  constructor
  · intro k
    simp only
    rw [state_eq (k + 48), state_eq k]
    exact phase_periodic k
  · intro n n_pos state_periodic
    apply phase_minimal n n_pos
    intro k
    simp only
    rw [← state_eq (k + n), ← state_eq k]
    exact state_periodic k

/-- A real linear isometric equivalence carries compact convex polytopes to compact
convex polytopes. -/
private lemma isCompactConvexPolytope_image_linearIsometryEquiv
    {E F : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (e : E ≃ₗᵢ[ℝ] F) {X : Set E} (hX : Set.IsCompactConvexPolytope X) :
    Set.IsCompactConvexPolytope (e '' X) := by
  rw [Set.isCompactConvexPolytope_iff_isCompact_and_isPolytope] at hX ⊢
  exact ⟨hX.1.image e.continuous, isPolytope_image_continuousLinearEquiv
    e.toContinuousLinearEquiv hX.2⟩

/-- The rational period-48 Gram data realize two fixed origin-containing
compact convex polytopes and a supported cyclic configuration on the whole
critical half-line. -/
private theorem period48GramSupportCertificate :
    ∃ X Y : Set (EuclideanSpace ℝ (Fin 96)),
      Set.IsCompactConvexPolytope X ∧ Set.IsCompactConvexPolytope Y ∧
      0 ∈ X ∧ 0 ∈ Y ∧
      ∀ γ, criticalFactor ≤ γ →
        ∃ eta nu : ZMod 48 → EuclideanSpace ℝ (Fin 96),
          ∃ c_r : ℝ,
          ∃ phase : Fin 48 →
              EuclideanSpace ℝ (Fin 96) × EuclideanSpace ℝ (Fin 96) ×
                EuclideanSpace ℝ (Fin 96),
            0 < c_r ∧
            IsProjectionCycle γ eta nu ∧
            ProjectionCycle.xSet γ eta nu = X ∧
            ProjectionCycle.ySet eta = Y ∧
            Function.Injective phase ∧
            (∀ k,
              (ProjectionCycle.xSequence γ eta nu (k + 1),
                  ProjectionCycle.ySequence eta (k + 1),
                  ProjectionCycle.dualSequence nu (k + 1)) =
                phase (Fin.ofNat 48 k)) ∧
            ∀ k,
              ‖ProjectionCycle.xSequence γ eta nu (k + 1) -
                  ProjectionCycle.ySequence eta (k + 1)‖ = c_r := by
  classical
  -- Factor the positive-definite Gram matrix and reindex its Euclidean realization
  -- from block coordinates to the required 96 flat coordinates.
  obtain ⟨S, factor_source⟩ := (CStarAlgebra.nonneg_iff_eq_star_mul_self (a := Period48.gramMatrix)).mp
    Period48.gramMatrix_posDef.posSemidef.nonneg
  have factor : S.transpose * S = Period48.gramMatrix := by
    simpa only [Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using factor_source.symm
  let e : EuclideanSpace ℝ (Fin 2 × Fin 48) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 96) :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ finProdFinEquiv
  let X := e '' Period48.Realization.xSet S
  let Y := e '' Period48.Realization.ySet S
  have compact_sets := Period48.Realization.xSet_ySet_isCompactConvexPolytope S
  have compact_X : Set.IsCompactConvexPolytope X := by
    exact isCompactConvexPolytope_image_linearIsometryEquiv e compact_sets.1
  have compact_Y : Set.IsCompactConvexPolytope Y := by
    exact isCompactConvexPolytope_image_linearIsometryEquiv e compact_sets.2
  have zero_mem_X : 0 ∈ X := by
    refine ⟨0, ?_, ?_⟩
    · rw [Period48.Realization.xSet_def]
      exact subset_convexHull ℝ _ (Set.mem_insert 0 _)
    · exact e.map_zero
  have zero_mem_Y : 0 ∈ Y := by
    refine ⟨0, ?_, ?_⟩
    · rw [Period48.Realization.ySet_def]
      exact subset_convexHull ℝ _ (Set.mem_insert 0 _)
    · exact e.map_zero
  refine ⟨X, Y, compact_X, compact_Y, zero_mem_X, zero_mem_Y, ?_⟩
  intro gamma lowerBound
  let eta : ZMod 48 → EuclideanSpace ℝ (Fin 96) :=
    fun i ↦ e (Period48.Realization.eta S i)
  let nu : ZMod 48 → EuclideanSpace ℝ (Fin 96) :=
    fun i ↦ e (Period48.Realization.nu S gamma i)
  let phase : Fin 48 →
      EuclideanSpace ℝ (Fin 96) × EuclideanSpace ℝ (Fin 96) ×
        EuclideanSpace ℝ (Fin 96) := fun i ↦
    (e (ProjectionCycle.xVertex gamma (Period48.Realization.eta S)
        (Period48.Realization.nu S gamma) (ZMod.finEquiv 48 i)),
      e (Period48.Realization.eta S (ZMod.finEquiv 48 i)),
      e (Period48.Realization.nu S gamma (ZMod.finEquiv 48 i)))
  have cycle_source := Period48.Realization.isProjectionCycle S factor gamma lowerBound
  have cycle : IsProjectionCycle gamma eta nu := by
    exact IsProjectionCycle.comp_linearIsometry e.toLinearIsometry gamma _ _ cycle_source
  obtain ⟨c_r, residual_pos, residual_eq⟩ :=
    Period48.Realization.constantPositiveResidual S factor gamma lowerBound
  have sets_source := Period48.Realization.xSet_ySet_eq S gamma lowerBound
  have phase_injective : Function.Injective phase := by
    intro i j phase_eq
    apply (ZMod.finEquiv 48).injective
    apply Period48.Realization.statePhase_injective S factor gamma
    have x_eq := e.injective (congrArg (fun state ↦ state.1) phase_eq)
    have y_eq := e.injective (congrArg (fun state ↦ state.2.1) phase_eq)
    have dual_eq := e.injective (congrArg (fun state ↦ state.2.2) phase_eq)
    exact Prod.ext x_eq (Prod.ext y_eq dual_eq)
  refine ⟨eta, nu, c_r, phase, residual_pos, cycle, ?_, ?_, phase_injective, ?_, ?_⟩
  · -- The first mapped hull is the fixed image `X`, independently of `gamma`.
    calc
      ProjectionCycle.xSet gamma eta nu =
          e '' ProjectionCycle.xSet gamma (Period48.Realization.eta S)
            (Period48.Realization.nu S gamma) := by
              exact ProjectionCycle.xSet_comp_linearIsometry e.toLinearIsometry gamma _ _
      _ = e '' Period48.Realization.xSet S := congrArg (fun Z ↦ e '' Z) sets_source.1
      _ = X := rfl
  · -- The second mapped hull is the fixed image `Y`.
    calc
      ProjectionCycle.ySet eta = e '' ProjectionCycle.ySet (Period48.Realization.eta S) := by
        exact ProjectionCycle.ySet_comp_linearIsometry e.toLinearIsometry _
      _ = e '' Period48.Realization.ySet S := congrArg (fun Z ↦ e '' Z) sets_source.2
      _ = Y := rfl
  · -- Each post-update state is the transported state at the corresponding phase.
    intro k
    simp only [ProjectionCycle.xSequence_succ, ProjectionCycle.ySequence_succ,
      ProjectionCycle.dualSequence_succ, eta, nu, phase]
    rfl
  · -- Isometry preserves the common positive residual norm.
    intro k
    simp only [ProjectionCycle.xSequence_succ, ProjectionCycle.ySequence_succ,
      ProjectionCycle.xVertex_apply, eta, nu, add_sub_cancel_left]
    change ‖ProjectionCycle.residual gamma
      (fun i ↦ e.toLinearIsometry (Period48.Realization.nu S gamma i)) (k : ZMod 48)‖ = c_r
    rw [ProjectionCycle.residual_comp_linearIsometry, LinearIsometry.norm_map]
    exact residual_eq (k : ZMod 48)

/-- One fixed pair of compact convex polytopes in `ℝ⁹⁶` supports, for every
multiplier factor at least `criticalFactor`, a unique-update consensus ADMM
trajectory of exact period `48` and constant positive residual. The origin
gives a KKT triple and minimizes the indicator sum with value zero. -/
theorem fixedPolytopes :
    ∃ X Y : Set (EuclideanSpace ℝ (Fin 96)),
      Set.IsCompactConvexPolytope X ∧ Set.IsCompactConvexPolytope Y ∧
      IsKKT (_root_.extendedIndicator X) (_root_.extendedIndicator Y) 0 0 0 ∧
      IsPrimalMinimizer (_root_.extendedIndicator X) (_root_.extendedIndicator Y) 0 ∧
      _root_.extendedIndicator X 0 + _root_.extendedIndicator Y 0 = 0 ∧
      ∀ γ, criticalFactor ≤ γ →
        ∃ x y dual : ℕ → EuclideanSpace ℝ (Fin 96), ∃ c_r : ℝ,
          0 < c_r ∧
          IsTrajectory γ (_root_.extendedIndicator X) (_root_.extendedIndicator Y) x y dual ∧
          HasUniqueUpdates (_root_.extendedIndicator X) (_root_.extendedIndicator Y) x y dual ∧
          HasExactPeriod 48 x y dual ∧
          ∀ k, ‖x (k + 1) - y (k + 1)‖ = c_r := by
  -- Unpack only the stable geometric interface; the generic projection-cycle
  -- API supplies both optimization updates from its support inequalities.
  obtain ⟨X, Y, compact_X, compact_Y, zero_mem_X, zero_mem_Y, cycles⟩ :=
    period48GramSupportCertificate
  -- Generic indicator optimality supplies the static clauses independently
  -- of the numerical period-48 construction.
  obtain ⟨kkt, primal, value⟩ := indicator_origin_optimality zero_mem_X zero_mem_Y
  refine ⟨X, Y, compact_X, compact_Y, kkt, primal, value, ?_⟩
  intro γ lowerBound
  obtain ⟨eta, nu, c_r, phase, residual_pos, cycle, xSet_eq, ySet_eq,
    phase_injective, state_eq, residual_eq⟩ := cycles γ lowerBound
  have gamma_pos : 0 < γ := criticalFactorLE_imp_pos lowerBound
  have two_le_phases : 2 ≤ 48 := by
    norm_num
  have trajectory :=
    IsProjectionCycle.isTrajectory γ eta nu two_le_phases gamma_pos cycle
  have unique_updates :=
    IsProjectionCycle.hasUniqueUpdates γ eta nu two_le_phases gamma_pos cycle
  -- Rewrite the generic cycle hulls to the fixed polytopes, then transfer
  -- exactness from the injective phase family.
  refine ⟨ProjectionCycle.xSequence γ eta nu, ProjectionCycle.ySequence eta,
    ProjectionCycle.dualSequence nu, c_r, residual_pos, ?_, ?_, ?_, residual_eq⟩
  · simpa only [xSet_eq, ySet_eq] using trajectory
  · simpa only [xSet_eq, ySet_eq] using unique_updates
  · exact hasExactPeriod_of_fin48State _ _ _ phase phase_injective state_eq

/-- At `criticalFactor`, smooth strongly convex objectives on `ℝ⁹⁶` with
globally Lipschitz derivatives have a unique-update period-`48` trajectory of
constant positive objective value, while the origin is their unique primal
optimum of value zero and forms a KKT triple. -/
theorem smoothCounterexample :
    ∃ f g : EuclideanSpace ℝ (Fin 96) → ℝ,
      ∃ μf μg : ℝ, ∃ Lf Lg : NNReal,
      ∃ x y dual : ℕ → EuclideanSpace ℝ (Fin 96), ∃ c_f : ℝ,
        0 < μf ∧ 0 < μg ∧
        StrongConvexOn Set.univ μf f ∧ StrongConvexOn Set.univ μg g ∧
        ContDiff ℝ 1 f ∧ ContDiff ℝ 1 g ∧
        LipschitzWith Lf (fderiv ℝ f) ∧ LipschitzWith Lg (fderiv ℝ g) ∧
        IsTrajectory criticalFactor (Function.toEReal f) (Function.toEReal g) x y dual ∧
        HasUniqueUpdates (Function.toEReal f) (Function.toEReal g) x y dual ∧
        Function.Periodic (fun k ↦ (x (k + 1), y (k + 1), dual (k + 1))) 48 ∧
        0 < c_f ∧ (∀ k, f (x (k + 1)) + g (y (k + 1)) = c_f) ∧
        IsKKT (Function.toEReal f) (Function.toEReal g) 0 0 0 ∧
        Function.toEReal f 0 + Function.toEReal g 0 = 0 ∧
        IsPrimalMinimizer (Function.toEReal f) (Function.toEReal g) 0 ∧
        ∀ z, IsPrimalMinimizer (Function.toEReal f) (Function.toEReal g) z → z = 0 := by
  -- The generic smooth realization preserves the strict cycle in its padded
  -- ambient dimension and gives the quantitative lower bound at the origin.
  obtain ⟨η, ν, hstrict, _, hsym⟩ := Period48.exists_criticalStrictCycle
  exact SmoothCycle.counterexample criticalFactor η ν criticalFactor_pos hstrict hsym

/-- Finite closed convex piecewise-quadratic objectives at `criticalFactor`
support a unique-update period-`48` trajectory with constant positive objective
value, while the origin is KKT and has optimal value zero. -/
theorem periodicPiecewiseQuadratic :
    ∃ f g : EuclideanSpace ℝ (Fin 96) → ℝ,
      ∃ x y dual : ℕ → EuclideanSpace ℝ (Fin 96), ∃ c_f : ℝ,
        IsFiniteClosedConvexPiecewiseQuadratic f ∧
        IsFiniteClosedConvexPiecewiseQuadratic g ∧
        IsTrajectory criticalFactor (Function.toEReal f) (Function.toEReal g) x y dual ∧
        HasUniqueUpdates (Function.toEReal f) (Function.toEReal g) x y dual ∧
        Function.Periodic (fun k ↦ (x (k + 1), y (k + 1), dual (k + 1))) 48 ∧
        0 < c_f ∧ (∀ k, f (x (k + 1)) + g (y (k + 1)) = c_f) ∧
        IsKKT (Function.toEReal f) (Function.toEReal g) 0 0 0 ∧
        Function.toEReal f 0 + Function.toEReal g 0 = 0 ∧
        IsPrimalMinimizer (Function.toEReal f) (Function.toEReal g) 0 := by
  obtain ⟨η, ν, hstrict, _, hsym⟩ := Period48.exists_criticalStrictCycle
  obtain ⟨f, g, hf, hg, htrajectory, hunique, ⟨p, _, hdiv, hexact⟩,
    ⟨c_f, hc_f, hvalue⟩, hkkt, hprimal, horigin⟩ :=
    FiniteObjectivesAndGrowth.periodic criticalFactor η ν (by norm_num)
      criticalFactor_pos hstrict hsym
  obtain ⟨m, hm⟩ := hdiv
  have hperiod := (exactPeriod_iff.mp hexact).1.nsmul m
  refine ⟨f, g, ProjectionCycle.xSequence criticalFactor η ν, ProjectionCycle.ySequence η,
    ProjectionCycle.dualSequence ν, c_f, hf.piecewiseQuadratic, hg.piecewiseQuadratic,
    htrajectory, hunique, ?_, hc_f, hvalue, hkkt, ?_, hprimal⟩
  · simpa only [hm, Nat.nsmul_eq_mul, Nat.mul_comm] using hperiod
  · simpa only [Function.toEReal_apply, EReal.coe_add, EReal.coe_zero] using
      congrArg (fun r : ℝ ↦ (r : EReal)) horigin

/-- A pair of finite closed convex piecewise-quadratic objectives at
`criticalFactor` has uniquely attained ADMM updates whose residual and
objective values grow geometrically; the origin is KKT and has optimal value
zero. -/
theorem growingPiecewiseQuadratic :
    ∃ f g : EuclideanSpace ℝ (Fin 96) → ℝ,
      ∃ x y dual : ℕ → EuclideanSpace ℝ (Fin 96), ∃ c_r c_f κ : ℝ,
        IsFiniteClosedConvexPiecewiseQuadratic f ∧
        IsFiniteClosedConvexPiecewiseQuadratic g ∧
        IsTrajectory criticalFactor (Function.toEReal f) (Function.toEReal g) x y dual ∧
        HasUniqueUpdates (Function.toEReal f) (Function.toEReal g) x y dual ∧
        0 < c_r ∧ 0 < c_f ∧ 1 < κ ∧
        (∀ k, ‖x (k + 1) - y (k + 1)‖ = c_r * κ ^ k) ∧
        (∀ k, f (x (k + 1)) + g (y (k + 1)) = c_f * κ ^ (2 * k)) ∧
        IsKKT (Function.toEReal f) (Function.toEReal g) 0 0 0 ∧
        Function.toEReal f 0 + Function.toEReal g 0 = 0 ∧
        IsPrimalMinimizer (Function.toEReal f) (Function.toEReal g) 0 := by
  obtain ⟨η, ν, hstrict, hnonzero, hsym⟩ := Period48.exists_criticalStrictCycle
  exact GeometricGrowth.counterexample criticalFactor η ν criticalFactor_pos
    hstrict hnonzero hsym

end ConsensusADMM
