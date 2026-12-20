/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Algorithms.ADMM.SupportedCycle
public import ReasLib.Optimization.Problems.ADMM.ConsensusOptimality
public import ReasLib.Analysis.Convex.SmoothInterpolation.Strong
public import ReasLib.Analysis.Convex.StrongConvex
import ReasLib.Optimization.Algorithms.ADMM.SmoothRealization
import ReasLib.Optimization.Algorithms.ADMM.ProjectionCycleTrajectory
import ReasLib.Optimization.Proximal.AffineQuadratic
import ReasLib.Analysis.Convex.SupportingNormal
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Smooth strongly convex realizations of ADMM cycles

Strict supporting planes with orthogonal phase symmetry can be interpolated
by a strongly convex C¹ function with Lipschitz derivative. The interpolant
has minimum zero at the origin and assigns the same positive value to each
phase. Applying this to both blocks gives unique ADMM updates and a periodic
orbit with constant positive objective value.

A further realization theorem for strict cycles with nonzero residual gives
globally unique block minimizers, the zero KKT triple as the unique KKT triple,
and a least positive post-update period dividing the number of phases.
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace ConsensusADMM.SmoothCycle

variable {N : ℕ} [NeZero N] {E : Type*}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- A strict cyclic support family with orthogonal phase symmetry admits a globally
strongly convex, C¹ interpolant with Lipschitz derivative. It vanishes at the origin,
satisfies a quadratic lower bound, and assigns one positive value to every phase
while preserving the prescribed supporting planes. -/
theorem exists_interpolant (p n : ZMod N → E)
    (supports : ProjectionCycle.StrictNonselfSupports p n)
    (symmetry : ProjectionCycle.HasOrthogonalCyclicSymmetry p n) :
    ∃ f : E → ℝ, ∃ μ α : ℝ, ∃ L : NNReal,
      0 < μ ∧ 0 < α ∧ StrongConvexOn Set.univ μ f ∧ ContDiff ℝ 1 f ∧
      LipschitzWith L (fderiv ℝ f) ∧ f 0 = 0 ∧
      (∀ x, μ/2 * ‖x‖^2 ≤ f x) ∧
      (∀ i, f (p i) = α) ∧
      (∀ i x, f (p i) + inner ℝ (n i) (x-p i) ≤ f x) := by
  classical
  obtain ⟨a, ha, hself, _⟩ := cyclicSupport_activeForm p n supports symmetry
  let z : Option (ZMod N) → E := Option.elim' 0 p
  let q : Option (ZMod N) → E := Option.elim' 0 n
  let φ : Option (ZMod N) → ℝ := Option.elim' 0 (fun _ ↦ a/2)
  have hstrict (i j : Option (ZMod N)) (hij : i ≠ j) :
      0 < φ i - φ j - inner ℝ (q j) (z i-z j) := by
    cases i with
    | none =>
      cases j with
      | none => exact False.elim (hij rfl)
      | some j =>
        simp only [φ, q, z, Option.elim', zero_sub, inner_neg_right, hself]
        linarith
    | some i =>
      cases j with
      | none =>
        simp only [φ, q, z, Option.elim', sub_zero, inner_zero_left]
        linarith
      | some j =>
        have hji : i ≠ j := fun h ↦ hij (congrArg some h)
        have hs := (supports j).2 i hji
        simp only [φ, q, z, Option.elim', sub_self, zero_sub]
        simp only [inner_sub_right] at hs ⊢
        linarith
  obtain ⟨f, μ, L, hf⟩ := SmoothInterpolation.exists_strongInterpolation z q φ none
    rfl rfl rfl hstrict
  refine ⟨f, μ, a/2, L, hf.positive, by positivity, hf.stronglyConvex,
    hf.contDiff, hf.lipschitz, hf.zero, hf.lower, ?_, ?_⟩
  · intro i
    exact hf.values (some i)
  · intro i x
    exact hf.supports (some i) x

/-- A strict projection cycle with orthogonal phase symmetry and positive parameter
is realized by C¹ strongly convex objectives with Lipschitz derivatives. The ADMM
updates are unique, and the trajectory from the first update has period `N` and a
constant positive objective value. The zero triple satisfies the KKT conditions,
and the origin is the unique primal minimizer with value zero. -/
theorem counterexample (γ : ℝ) (η ν : ZMod N → E) (hγ : 0 < γ)
    (hstrict : IsStrictProjectionCycle γ η ν)
    (hsym : ProjectionCycle.HasOrthogonalCyclicSymmetry η ν) :
    ∃ f g : E → ℝ, ∃ μf μg : ℝ, ∃ Lf Lg : NNReal,
      ∃ x y dual : ℕ → E, ∃ c_f : ℝ,
        0 < μf ∧ 0 < μg ∧
        StrongConvexOn Set.univ μf f ∧ StrongConvexOn Set.univ μg g ∧
        ContDiff ℝ 1 f ∧ ContDiff ℝ 1 g ∧
        LipschitzWith Lf (fderiv ℝ f) ∧ LipschitzWith Lg (fderiv ℝ g) ∧
        IsTrajectory γ (Function.toEReal f) (Function.toEReal g) x y dual ∧
        HasUniqueUpdates (Function.toEReal f) (Function.toEReal g) x y dual ∧
        Function.Periodic (fun k ↦ (x (k+1), y (k+1), dual (k+1))) N ∧
        0 < c_f ∧ (∀ k, f (x (k+1)) + g (y (k+1)) = c_f) ∧
        IsKKT (Function.toEReal f) (Function.toEReal g) 0 0 0 ∧
        Function.toEReal f 0 + Function.toEReal g 0 = 0 ∧
        IsPrimalMinimizer (Function.toEReal f) (Function.toEReal g) 0 ∧
        ∀ z, IsPrimalMinimizer (Function.toEReal f) (Function.toEReal g) z → z = 0 := by
  obtain ⟨hstrictX, hstrictY⟩ := isStrictProjectionCycle_iff.mp hstrict
  obtain ⟨hsymX, hsymY⟩ := projectionCycleSupportFamilies_hasOrthogonalCyclicSymmetry
    γ η ν hsym
  obtain ⟨f, μf, αf, Lf, hμf, hαf, hcf, hdf, hlf, hf0, hf_lower, hf_value, hf_support⟩ :=
    exists_interpolant (ProjectionCycle.xVertex γ η ν) (ProjectionCycle.firstNormal γ η ν)
      hstrictX hsymX
  obtain ⟨g, μg, αg, Lg, hμg, hαg, hcg, hdg, hlg, hg0, hg_lower, hg_value, hg_support⟩ :=
    exists_interpolant η (ProjectionCycle.secondNormal γ ν) hstrictY hsymY
  obtain ⟨trajectory, updates⟩ := ofRealSupportedCycle_updates γ η ν f g hγ
    hf_support hg_support
  have periodic : Function.Periodic
      (fun k ↦ (ProjectionCycle.xSequence γ η ν (k+1),
        ProjectionCycle.ySequence η (k+1), ProjectionCycle.dualSequence ν (k+1))) N := by
    intro k
    have phase : ((k + N : ℕ) : ZMod N) = (k : ZMod N) := by
      rw [Nat.cast_add, ZMod.natCast_self, add_zero]
    simp only [ProjectionCycle.xSequence_succ, ProjectionCycle.ySequence_succ,
      ProjectionCycle.dualSequence_succ, phase]
  have value (k : ℕ) : f (ProjectionCycle.xSequence γ η ν (k+1)) +
      g (ProjectionCycle.ySequence η (k+1)) = αf + αg := by
    simp only [ProjectionCycle.xSequence_succ, ProjectionCycle.ySequence_succ,
      hf_value, hg_value]
  have hf_nonneg (z : E) : 0 ≤ f z :=
    (mul_nonneg (by positivity : 0 ≤ μf/2) (sq_nonneg _)).trans (hf_lower z)
  have hg_nonneg (z : E) : 0 ≤ g z :=
    (mul_nonneg (by positivity : 0 ≤ μg/2) (sq_nonneg _)).trans (hg_lower z)
  obtain ⟨kkt, zero_value, primal⟩ := ofRealOriginOptimality f g hf0 hg0 hf_nonneg hg_nonneg
  refine ⟨f, g, μf, μg, Lf, Lg, ProjectionCycle.xSequence γ η ν,
    ProjectionCycle.ySequence η, ProjectionCycle.dualSequence ν, αf+αg,
    hμf, hμg, hcf, hcg, hdf, hdg, hlf, hlg, trajectory, updates, periodic,
    add_pos hαf hαg, value, kkt, zero_value, primal, ?_⟩
  intro z hz
  have hmin := primalMinimizer_iff.mp hz 0
  have hsum : f z + g z ≤ 0 := by
    simpa only [Function.toEReal_apply, hf0, hg0, EReal.coe_zero, add_zero,
      ← EReal.coe_add, ← EReal.coe_zero, EReal.coe_le_coe_iff] using hmin
  by_contra hne
  have hquad : 0 < μf / 2 * ‖z‖ ^ 2 :=
    mul_pos (by positivity) (pow_pos (norm_pos_iff.mpr hne) 2)
  linarith [hf_lower z, hg_nonneg z]

end ConsensusADMM.SmoothCycle

namespace ConsensusADMM.IsStrictProjectionCycle

open ProjectionCycle

/-- A strict projection cycle in a finite-dimensional real inner product space with
at least two phases, positive parameter, and a nonzero residual is realized by
strongly convex C¹ objectives with Lipschitz derivatives. Their unit-penalty
consensus ADMM trajectory follows the prescribed cycle, with a least positive
post-update period dividing the phase count and a constant positive post-update
objective sum. Both block minimizers are globally unique for every center and
multiplier. The zero triple is the unique KKT triple, and the origin minimizes the
primal objective with value zero. -/
theorem smoothStronglyConvexRealization {N : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (γ : ℝ)
    (η ν : ZMod N → E) (hN : 2 ≤ N) (hγ : 0 < γ)
    (hcycle : ConsensusADMM.IsStrictProjectionCycle γ η ν)
    (hnonzero : ∃ i, residual γ ν i ≠ 0) :
    ∃ f g : E → ℝ,
      IsSmoothStronglyConvex f ∧ IsSmoothStronglyConvex g ∧
      IsTrajectory γ (f.toEReal) (g.toEReal) (xSequence γ η ν) (ySequence η)
        (dualSequence ν) ∧
      HasUniqueBlockMinimizers (f.toEReal) (g.toEReal) ∧
      (∃ p : ℕ, 0 < p ∧ p ∣ N ∧
        HasExactPeriod p (xSequence γ η ν) (ySequence η) (dualSequence ν)) ∧
      (∃ c : ℝ, 0 < c ∧
        ∀ k, f (xSequence γ η ν (k + 1)) + g (ySequence η (k + 1)) = c) ∧
      IsUniqueKKT (f.toEReal) (g.toEReal) 0 0 0 ∧
      IsPrimalMinimizer (f.toEReal) (g.toEReal) 0 ∧ f 0 + g 0 = 0 := by
  have hNeZero : NeZero N := ⟨by omega⟩
  obtain ⟨hfirstSupport, hsecondSupport⟩ := isStrictProjectionCycle_iff.mp hcycle
  obtain ⟨f, ⟨hf⟩⟩ := @SmoothRealization.exists_interpolates N E _ _ hNeZero _
    (xVertex γ η ν) (firstNormal γ η ν) hfirstSupport
  obtain ⟨g, ⟨hg⟩⟩ := @SmoothRealization.exists_interpolates N E _ _ hNeZero _
    η (secondNormal γ ν) hsecondSupport
  have htrajectory := (ofRealSupportedCycle_updates γ η ν f g hγ hf.supports hg.supports).1
  have hblocks : HasUniqueBlockMinimizers (f.toEReal) (g.toEReal) := by
    apply uniqueBlockMinimizers_iff.mpr
    constructor
    · intro center dual
      exact SmoothRealization.exists_unique_augmented_ofReal f hf.modulus hf.modulus_pos
        hf.contDiff.continuous hf.stronglyConvex hf.zero hf.lower center dual
    · intro center dual
      have h := SmoothRealization.exists_unique_augmented_ofReal g hg.modulus hg.modulus_pos
        hg.contDiff.continuous hg.stronglyConvex hg.zero hg.lower center (-dual)
      have identity (z : E) :
          inner ℝ (-dual) (z - center) + ‖z - center‖ ^ 2 / 2 =
            inner ℝ dual (center - z) + ‖center - z‖ ^ 2 / 2 := by
        rw [show z - center = -(center - z) by abel,
          inner_neg_left, inner_neg_right, norm_neg, neg_neg]
      simpa only [identity] using h
  have hf_nonneg (z : E) : 0 ≤ f z :=
    (mul_nonneg (half_pos hf.modulus_pos).le (sq_nonneg _)).trans (hf.lower z)
  have hg_nonneg (z : E) : 0 ≤ g z :=
    (mul_nonneg (half_pos hg.modulus_pos).le (sq_nonneg _)).trans (hg.lower z)
  obtain ⟨hkkt, _, hprimal⟩ := ofRealOriginOptimality f g hf.zero hg.zero hf_nonneg hg_nonneg
  have huniquekkt : IsUniqueKKT (f.toEReal) (g.toEReal) 0 0 0 := by
    refine uniqueKKT_iff.mpr ⟨hkkt, ?_⟩
    intro x y dual hother
    obtain ⟨hxy, hxSupport, hySupport⟩ := kkt_iff.mp hother
    have hfirst : f x + inner ℝ (-dual) (-x) ≤ 0 := by
      simpa only [Function.toEReal_apply, hf.zero, zero_sub, ← EReal.coe_add,
        ← EReal.coe_zero, EReal.coe_le_coe_iff] using hxSupport 0
    have hsecond : g x + inner ℝ dual (-x) ≤ 0 := by
      simpa only [Function.toEReal_apply, hg.zero, ← hxy, zero_sub, ← EReal.coe_add,
        ← EReal.coe_zero, EReal.coe_le_coe_iff] using hySupport 0
    have hsum : f x + g x ≤ 0 := by
      simp only [inner_neg_left] at hfirst
      linarith
    have hx : x = 0 := by
      by_contra hne
      have hquad : 0 < hf.modulus / 2 * ‖x‖ ^ 2 :=
        mul_pos (half_pos hf.modulus_pos) (pow_pos (norm_pos_iff.mpr hne) 2)
      linarith [hf.lower x, hg_nonneg x]
    have hy : y = 0 := hxy.symm.trans hx
    have hdual : -dual = 0 := SmoothRealization.supporting_normal_at_origin_eq_zero
      hf.derivative_zero (by
        intro z
        simpa only [Function.toEReal_apply, hx, sub_zero, ← EReal.coe_add,
          EReal.coe_le_coe_iff] using hxSupport z)
    exact ⟨hx, hy, neg_eq_zero.mp hdual⟩
  refine ⟨f, g, ⟨hf.modulus, hf.constant, hf.modulus_pos, hf.stronglyConvex,
    hf.contDiff, hf.lipschitz⟩, ⟨hg.modulus, hg.constant, hg.modulus_pos,
    hg.stronglyConvex, hg.contDiff, hg.lipschitz⟩, htrajectory, hblocks,
    IsProjectionCycle.minimalPeriod_dvd γ η ν hN hγ hcycle.isProjectionCycle,
    ⟨hf.level + hg.level, add_pos hf.level_pos hg.level_pos, ?_⟩,
    huniquekkt, hprimal, ?_⟩
  · intro k
    simp only [xSequence_succ, ySequence_succ, hf.values, hg.values]
  · rw [hf.zero, hg.zero, add_zero]

end ConsensusADMM.IsStrictProjectionCycle
