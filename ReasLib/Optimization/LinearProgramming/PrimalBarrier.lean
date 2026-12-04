module

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import ReasLib.Optimization.LinearProgramming.InteriorPoint
import Mathlib.Analysis.Calculus.LocalExtr.LineDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The primal logarithmic barrier for linear programming

The barrier objective is the linear cost minus `τ` times the sum of the
logarithms of the primal coordinates, on the positive slice `A x = b`.
A strictly feasible primal–dual witness and `τ > 0` give a compact sublevel
set on which the minimum is attained. The directional derivative pairs
`c - τ / x` with the direction, so at a minimizer this reduced cost is
orthogonal to the kernel of `A`.
-/

public section

noncomputable section

open Matrix
open Filter
open scoped Topology

namespace LinearProgramming

variable {n m : ℕ}

/-- On the affine slice `A.mulVec x = b`, a strict
feasible witness rewrites the linear term `c ⬝ᵥ x` as a constant part `z0.lam ⬝ᵥ b` plus the slack
term `z0.s ⬝ᵥ x`. -/
private lemma dotProduct_eq_strictFeasible_linearTerm
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (c : EuclideanSpace ℝ (Fin n))
    {z0 : PrimalDual.State n m} (hz0 : z0 ∈ strictlyFeasibleSet A b c)
    {x : EuclideanSpace ℝ (Fin n)} (hxA : A.mulVec x = b) :
    c ⬝ᵥ x = z0.lam ⬝ᵥ b + z0.s ⬝ᵥ x := by
  rcases (mem_strictlyFeasibleSet_iff A b c z0).1 hz0 with ⟨_, hz0Dual, _, _⟩
  -- Rewrite `c` through the strict-feasible dual equation, then move `Aᵀ` across the dot product.
  calc
    c ⬝ᵥ x = (A.transpose.mulVec z0.lam) ⬝ᵥ x + z0.s ⬝ᵥ x := by
      rw [← hz0Dual, add_dotProduct]
    _ = x ⬝ᵥ (A.transpose.mulVec z0.lam) + z0.s ⬝ᵥ x := by
      rw [dotProduct_comm]
    _ = (A.mulVec x) ⬝ᵥ z0.lam + z0.s ⬝ᵥ x := by
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    _ = z0.lam ⬝ᵥ b + z0.s ⬝ᵥ x := by
      rw [hxA, dotProduct_comm]

/-- The strictly positive primal vectors in the affine slice `A x = b`. -/
@[expose] def primalFeasibleSlice
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | A.mulVec x = b ∧ EuclideanSpace.IsStrictlyPositive x}

/-- The primal logarithmic-barrier objective `c · x - τ ∑ i, log (x i)`. -/
@[expose] def primalBarrierObjective
    (τ : ℝ) (c : EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  c.ofLp ⬝ᵥ x.ofLp - τ * ∑ i, Real.log (x i)

/-- The Euclidean coordinate box with closed coordinate intervals `[ℓ i, u i]`. -/
private def primalCoordinateBox
    (ℓ u : Fin n → ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ i, x i ∈ Set.Icc (ℓ i) (u i)}

/-- The barrier sublevel through a strict-feasible
witness `z0.x`. -/
private def primalBarrierSublevel
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (c : EuclideanSpace ℝ (Fin n))
    (τ : ℝ) (z0 : PrimalDual.State n m) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x |
    x ∈ primalFeasibleSlice A b ∧
      primalBarrierObjective τ c x ≤ primalBarrierObjective τ c z0.x}

/-- On the affine slice `A x = b`, the primal
barrier objective splits into the strict-feasible constant `z0.lam ⬝ᵥ b` plus the scalar barrier
sum with coefficients `z0.s i`. -/
private lemma primalBarrierObjective_eq_strictFeasibleBarrierSum
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (c : EuclideanSpace ℝ (Fin n))
    {τ : ℝ} {z0 : PrimalDual.State n m} (hz0 : z0 ∈ strictlyFeasibleSet A b c)
    {x : EuclideanSpace ℝ (Fin n)} (hxA : A.mulVec x = b) :
    primalBarrierObjective τ c x =
      z0.lam ⬝ᵥ b + ∑ i, (z0.s i * x i - τ * Real.log (x i)) := by
  -- Rewrite the linear term `c ⬝ᵥ x` through the strict-feasible dual witness.
  rw [primalBarrierObjective, dotProduct_eq_strictFeasible_linearTerm A b c hz0 hxA, dotProduct]
  -- Then regroup the finite sum into the barrier summands coordinatewise.
  have hdot : z0.s ⬝ᵥ x = ∑ i, z0.s i * x i := by
    rw [dotProduct]
  calc
    z0.lam ⬝ᵥ b + z0.s ⬝ᵥ x - τ * ∑ i, Real.log (x i)
        = z0.lam ⬝ᵥ b + (z0.s ⬝ᵥ x - τ * ∑ i, Real.log (x i)) := by ring
    _ = z0.lam ⬝ᵥ b + (∑ i, z0.s i * x i - τ * ∑ i, Real.log (x i)) := by
          rw [hdot]
    _ = z0.lam ⬝ᵥ b + ∑ i, (z0.s i * x i - τ * Real.log (x i)) := by
          congr 1
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum]

/-- The coordinate box on `(EuclideanSpace ℝ (Fin n))` is the
image of the ordinary function-space box under `WithLp.toLp 2`. -/
private lemma primalCoordinateBox_eq_image
    (ℓ u : Fin n → ℝ) :
    primalCoordinateBox ℓ u = WithLp.toLp 2 '' Set.univ.pi (fun i => Set.Icc (ℓ i) (u i)) := by
  ext x
  constructor
  · intro hx
    refine ⟨x.ofLp, ?_, ?_⟩
    · intro i hi
      exact hx i
    · simp
  · rintro ⟨y, hy, rfl⟩
    intro i
    exact hy i (by simp)

/-- Every coordinate box is compact because it is
the continuous image of a compact function-space product of closed intervals. -/
private lemma primalCoordinateBox_isCompact
    (ℓ u : Fin n → ℝ) :
    IsCompact (primalCoordinateBox ℓ u) := by
  rw [primalCoordinateBox_eq_image]
  have hcont : Continuous (WithLp.toLp 2 : (Fin n → ℝ) → (EuclideanSpace ℝ (Fin n))) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).symm.continuous
  exact (isCompact_univ_pi fun i => isCompact_Icc).image_of_continuousOn hcont.continuousOn

/-- The scalar barrier term
`t ↦ a * t - τ * log t` is bounded below by its value at the minimizer `τ / a`. -/
private lemma scalarLinearMinusLog_lowerBound
    {a τ t : ℝ} (ha : 0 < a) (hτ : 0 < τ) (ht : 0 < t) :
    τ * (1 + Real.log (a / τ)) ≤ a * t - τ * Real.log t := by
  have hu : 0 < a * t / τ := by
    positivity
  have hlog : Real.log (a * t / τ) ≤ a * t / τ - 1 := Real.log_le_sub_one_of_pos hu
  have hsplit : Real.log (a * t / τ) = Real.log (a / τ) + Real.log t := by
    have hrew : a * t / τ = (a / τ) * t := by
      field_simp [hτ.ne']
    rw [hrew, Real.log_mul (div_pos ha hτ).ne' ht.ne']
  rw [hsplit] at hlog
  have hmul := mul_le_mul_of_nonneg_left hlog hτ.le
  have hright : τ * (a * t / τ - 1) = a * t - τ := by
    field_simp [hτ.ne']
  rw [hright] at hmul
  nlinarith

/-- Every scalar sublevel of the barrier term
`t ↦ a * t - τ * log t` with `a, τ > 0` is trapped in a positive closed interval. The lower bound
comes from `log t → -∞` as `t → 0+`, while the upper bound uses the global estimate
`log t ≤ ε t - 1 - log ε`. -/
private lemma scalarLinearMinusLog_sublevel_subset_Icc
    {a τ M : ℝ} (ha : 0 < a) (hτ : 0 < τ) :
    ∃ ℓ u : ℝ, 0 < ℓ ∧
      ∀ {t : ℝ}, 0 < t → a * t - τ * Real.log t ≤ M → t ∈ Set.Icc ℓ u := by
  have hlogSmall :
      ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), Real.log t < -((|M| + 1) / τ) := by
    exact Real.tendsto_log_nhdsGT_zero.eventually_lt_atBot _
  rcases Metric.mem_nhdsWithin_iff.1 hlogSmall with ⟨δ, hδ, hδlog⟩
  let ε : ℝ := a / (2 * τ)
  have hε : 0 < ε := by
    dsimp [ε]
    positivity
  let K : ℝ := τ * (1 + Real.log ε)
  let u : ℝ := (|M| + |K| + 1) / (a / 2)
  refine ⟨δ / 2, u, by positivity, ?_⟩
  intro t ht hsub
  have htLower : δ / 2 ≤ t := by
    by_contra hlt
    have htBall : t ∈ Metric.ball (0 : ℝ) δ := by
      have hAbs : |t| < δ := by
        simpa [abs_of_pos ht] using (show t < δ by linarith)
      simpa [Metric.mem_ball, Real.dist_eq] using hAbs
    have htLog : Real.log t < -((|M| + 1) / τ) := hδlog ⟨htBall, ht⟩
    -- Near `0+`, the logarithmic term dominates and forces the barrier above the target level.
    have hlarge : M < a * t - τ * Real.log t := by
      have hnonneg : 0 ≤ a * t := by positivity
      have hlogPart : |M| + 1 < -τ * Real.log t := by
        have htLog' : Real.log t < (-(|M| + 1)) / τ := by
          have hrewrite : -((|M| + 1) / τ) = (-(|M| + 1)) / τ := by ring
          exact hrewrite ▸ htLog
        have hmul : τ * Real.log t < -(|M| + 1) := by
          simpa [mul_comm] using (lt_div_iff₀ hτ).1 htLog'
        linarith
      linarith [le_abs_self M, hnonneg, hlogPart]
    linarith
  have hlogLinear : Real.log t ≤ ε * t - 1 - Real.log ε := by
    have hεt : 0 < ε * t := mul_pos hε ht
    have hscaled : Real.log (ε * t) ≤ ε * t - 1 := Real.log_le_sub_one_of_pos hεt
    have hsplit : Real.log (ε * t) = Real.log ε + Real.log t := by
      rw [Real.log_mul hε.ne' ht.ne']
    linarith
  -- Away from `0`, the barrier grows at least linearly because the logarithm is sublinear.
  have hbarrierLower : a / 2 * t + K ≤ a * t - τ * Real.log t := by
    have hεmul : τ * ε = a / 2 := by
      dsimp [ε]
      field_simp [hτ.ne']
    have haEq : a = 2 * τ * ε := by
      nlinarith [hεmul]
    calc
      a / 2 * t + K = τ * ε * t + τ * (1 + Real.log ε) := by
        dsimp [K]
        rw [← hεmul]
      _ = a * t - τ * (ε * t - 1 - Real.log ε) := by
        rw [haEq]
        ring
      _ ≤ a * t - τ * Real.log t := by
        nlinarith [hlogLinear, hτ]
  have hcore : a / 2 * t ≤ |M| + |K| := by
    have hMK : a / 2 * t + K ≤ M := le_trans hbarrierLower hsub
    have hMabs : M ≤ |M| := le_abs_self M
    have hKabs : -K ≤ |K| := neg_le_abs K
    linarith
  have htUpper : t ≤ u := by
    have hhalf : 0 < a / 2 := by positivity
    have hcore' : a / 2 * t ≤ |M| + |K| + 1 := by linarith
    exact (le_div_iff₀ hhalf).2 (by simpa [mul_comm] using hcore')
  exact ⟨htLower, htUpper⟩

/-- The logarithmic-barrier objective is continuous
on any coordinate box whose lower bounds stay strictly positive. -/
private lemma primalBarrierObjective_continuousOn_box
    (τ : ℝ) (c : EuclideanSpace ℝ (Fin n)) {ℓ u : Fin n → ℝ}
    (hℓ : ∀ i, 0 < ℓ i) :
    ContinuousOn (primalBarrierObjective τ c) (primalCoordinateBox ℓ u) := by
  classical
  have hcoordCont : ∀ i : Fin n, Continuous (fun x : EuclideanSpace ℝ (Fin n) => x.ofLp i) := by
    intro i
    exact (continuous_apply i).comp (PiLp.continuous_ofLp (p := 2) (β := fun _ : Fin n => ℝ))
  have hlinear :
      ContinuousOn (fun x : EuclideanSpace ℝ (Fin n) => c.ofLp ⬝ᵥ x.ofLp) (primalCoordinateBox ℓ u) := by
    simpa [dotProduct] using
      (continuousOn_finsetSum Finset.univ fun i _ =>
        ((continuous_const.mul (hcoordCont i)).continuousOn :
          ContinuousOn (fun x : EuclideanSpace ℝ (Fin n) => c.ofLp i * x.ofLp i) (primalCoordinateBox ℓ u)))
  have hlogsum :
      ContinuousOn (fun x : EuclideanSpace ℝ (Fin n) => ∑ i, Real.log (x.ofLp i)) (primalCoordinateBox ℓ u) := by
    refine continuousOn_finsetSum Finset.univ ?_
    intro i _
    refine (Real.continuousOn_log.comp (hcoordCont i).continuousOn ?_)
    intro x hx
    exact (ne_of_gt (lt_of_lt_of_le (hℓ i) (hx i).1))
  -- The barrier objective is the difference of the continuous linear term and the log-sum term.
  change ContinuousOn
      (fun x : EuclideanSpace ℝ (Fin n) => c.ofLp ⬝ᵥ x.ofLp - τ * ∑ i, Real.log (x.ofLp i))
      (primalCoordinateBox ℓ u)
  exact hlinear.sub (continuousOn_const.mul hlogsum)

/-- Given a strictly feasible primal-dual witness and positive barrier weight, the sublevel through
the primal witness lies in a compact coordinate box with strictly positive lower bounds. -/
private lemma primalBarrierSublevel_subset_box
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (c : EuclideanSpace ℝ (Fin n))
    {τ : ℝ} {z0 : PrimalDual.State n m} (hz0 : z0 ∈ strictlyFeasibleSet A b c)
    (hτ : 0 < τ) :
    ∃ ℓ u : Fin n → ℝ, (∀ i, 0 < ℓ i) ∧
      primalBarrierSublevel A b c τ z0 ⊆ primalCoordinateBox ℓ u := by
  classical
  rcases (mem_strictlyFeasibleSet_iff A b c z0).1 hz0 with
    ⟨_, _, _, hz0Poss⟩
  let lower : Fin n → ℝ := fun i ↦ τ * (1 + Real.log (z0.s i / τ))
  let bound : Fin n → ℝ := fun i ↦
    primalBarrierObjective τ c z0.x - z0.lam ⬝ᵥ b -
      Finset.sum (Finset.univ.erase i) lower
  have hlower :
      ∀ i : Fin n, ∀ {t : ℝ}, 0 < t → lower i ≤ z0.s i * t - τ * Real.log t := by
    intro i t ht
    simpa [lower] using scalarLinearMinusLog_lowerBound (hz0Poss i) hτ ht
  have hinterval :
      ∀ i : Fin n,
        ∃ ℓ u : ℝ, 0 < ℓ ∧
          ∀ {t : ℝ}, 0 < t → z0.s i * t - τ * Real.log t ≤ bound i → t ∈ Set.Icc ℓ u := by
    intro i
    simpa [bound] using scalarLinearMinusLog_sublevel_subset_Icc (hz0Poss i) hτ
  choose ℓ u hℓ hbound using hinterval
  refine ⟨ℓ, u, hℓ, ?_⟩
  intro x hx
  rcases hx with ⟨hxSlice, hxObj⟩
  rcases hxSlice with ⟨hxA, hxPos⟩
  intro i
  let term : Fin n → ℝ := fun j ↦ z0.s j * x j - τ * Real.log (x j)
  have hsumUpper :
      z0.lam ⬝ᵥ b + ∑ j, term j ≤ primalBarrierObjective τ c z0.x := by
    -- Rewrite the barrier objective on the affine slice to expose the scalar summands.
    simpa [term, primalBarrierObjective_eq_strictFeasibleBarrierSum A b c hz0 hxA] using hxObj
  have hsumSplit :
      ∑ j, term j = term i + Finset.sum (Finset.univ.erase i) term := by
    simpa [term, add_comm] using
      (Finset.sum_erase_add (s := Finset.univ) (f := term) (a := i)
        (by simp : i ∈ Finset.univ)).symm
  have hothersLower :
      Finset.sum (Finset.univ.erase i) lower ≤ Finset.sum (Finset.univ.erase i) term := by
    refine Finset.sum_le_sum ?_
    intro j hj
    exact hlower j (hxPos j)
  have htermUpper :
      z0.s i * x i - τ * Real.log (x i) ≤ bound i := by
    have hsumUpper' := hsumUpper
    rw [hsumSplit] at hsumUpper'
    have hsumUpper'' :
        z0.lam ⬝ᵥ b + (term i + Finset.sum (Finset.univ.erase i) term) ≤
          primalBarrierObjective τ c z0.x := hsumUpper'
    -- Lower-bounding the other coordinates isolates the `i`-th scalar barrier term.
    have hrest :
        z0.lam ⬝ᵥ b + (term i + Finset.sum (Finset.univ.erase i) lower) ≤
          primalBarrierObjective τ c z0.x := by
      linarith
    have htermUpper' : term i ≤ bound i := by
      linarith
    simpa [term] using htermUpper'
  exact hbound i (hxPos i) htermUpper

/-- The barrier sublevel through a strict-feasible
witness is compact once it is trapped in a positive coordinate box. -/
private lemma primalBarrierSublevel_isCompact
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (c : EuclideanSpace ℝ (Fin n))
    {τ : ℝ} {z0 : PrimalDual.State n m} (hz0 : z0 ∈ strictlyFeasibleSet A b c)
    (hτ : 0 < τ) :
    IsCompact (primalBarrierSublevel A b c τ z0) := by
  classical
  rcases primalBarrierSublevel_subset_box A b c hz0 hτ with ⟨ℓ, u, hℓ, hsub⟩
  let box : Set (EuclideanSpace ℝ (Fin n)) := primalCoordinateBox ℓ u
  let objSet : Set (EuclideanSpace ℝ (Fin n)) :=
    {x | primalBarrierObjective τ c x ≤ primalBarrierObjective τ c z0.x}
  let affineSet : Set (EuclideanSpace ℝ (Fin n)) := {x | A.mulVec x = b}
  have hboxCompact : IsCompact box := primalCoordinateBox_isCompact ℓ u
  have hboxClosed : IsClosed box := hboxCompact.isClosed
  have hobjClosed : IsClosed (box ∩ objSet) := by
    -- The barrier objective is continuous on the positive box, so the box-restricted sublevel is
    -- closed there.
    simpa [box, objSet, Set.preimage] using
      (primalBarrierObjective_continuousOn_box τ c hℓ).preimage_isClosed_of_isClosed
        hboxClosed isClosed_Iic
  have haffineClosed : IsClosed affineSet := by
    have hAcont : Continuous (fun x : EuclideanSpace ℝ (Fin n) => A.mulVec x) := by
      simpa using
        (Continuous.matrix_mulVec (A := fun _ : EuclideanSpace ℝ (Fin n) => A)
          continuous_const
          ((PiLp.continuous_ofLp (p := 2) (β := fun _ : Fin n => ℝ))))
    simpa [affineSet, Set.preimage] using isClosed_singleton.preimage hAcont
  have hclosed :
      IsClosed ((box ∩ objSet) ∩ affineSet) := hobjClosed.inter haffineClosed
  have hEq :
      primalBarrierSublevel A b c τ z0 = (box ∩ objSet) ∩ affineSet := by
    ext x
    constructor
    · intro hx
      rcases hx with ⟨hxSlice, hxObj⟩
      rcases hxSlice with ⟨hxA, hxPos⟩
      exact ⟨⟨hsub ⟨⟨hxA, hxPos⟩, hxObj⟩, hxObj⟩, hxA⟩
    · rintro ⟨⟨hxBox, hxObj⟩, hxA⟩
      have hxPos : EuclideanSpace.IsStrictlyPositive x := by
        intro i
        exact lt_of_lt_of_le (hℓ i) (hxBox i).1
      exact ⟨⟨hxA, hxPos⟩, hxObj⟩
  -- The sublevel is a closed subset of the compact coordinate box.
  rw [hEq]
  exact hboxCompact.of_isClosed_subset hclosed (fun x hx ↦ hx.1.1)

/-- Given a strictly feasible primal-dual witness and `τ > 0`, the primal logarithmic barrier attains
a minimum on the affine strictly positive slice. -/
lemma exists_primalBarrierMinimizer
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (c : EuclideanSpace ℝ (Fin n))
    {τ : ℝ} {z0 : PrimalDual.State n m} (hz0 : z0 ∈ strictlyFeasibleSet A b c)
    (hτ : 0 < τ) :
    ∃ xτ : EuclideanSpace ℝ (Fin n),
      A.mulVec xτ = b ∧
        EuclideanSpace.IsStrictlyPositive xτ ∧
        IsMinOn (primalBarrierObjective τ c) (primalFeasibleSlice A b) xτ := by
  classical
  rcases (mem_strictlyFeasibleSet_iff A b c z0).1 hz0 with
    ⟨hz0Ax, _, hz0Posx, _⟩
  have hz0Sublevel : z0.x ∈ primalBarrierSublevel A b c τ z0 := by
    exact ⟨⟨hz0Ax, hz0Posx⟩, le_rfl⟩
  rcases primalBarrierSublevel_subset_box A b c hz0 hτ with ⟨ℓ, u, hℓ, hsub⟩
  have hcontSublevel :
      ContinuousOn (primalBarrierObjective τ c) (primalBarrierSublevel A b c τ z0) :=
    (primalBarrierObjective_continuousOn_box τ c hℓ).mono hsub
  rcases (primalBarrierSublevel_isCompact A b c hz0 hτ).exists_isMinOn
      ⟨z0.x, hz0Sublevel⟩ hcontSublevel with ⟨xτ, hxτSublevel, hxτMin⟩
  rcases hxτSublevel with ⟨hxτSlice, hxτObj⟩
  rcases hxτSlice with ⟨hxτA, hxτPos⟩
  refine ⟨xτ, hxτA, hxτPos, ?_⟩
  change primalFeasibleSlice A b ⊆
      {x | primalBarrierObjective τ c xτ ≤ primalBarrierObjective τ c x}
  intro y hy
  by_cases hySublevel : y ∈ primalBarrierSublevel A b c τ z0
  · exact hxτMin hySublevel
  · have hyObjGt : primalBarrierObjective τ c z0.x < primalBarrierObjective τ c y := by
      by_contra hyNotGt
      exact hySublevel ⟨hy, le_of_not_gt hyNotGt⟩
    -- Outside the chosen sublevel, the objective is already larger than the barrier value at
    -- `z0.x`, while the minimizer lies below that reference value.
    exact le_trans hxτObj (le_of_lt hyObjGt)

/-- A kernel direction through a strictly positive
primal feasible point stays inside the affine strictly-positive slice for all sufficiently small
line parameters. -/
private lemma eventually_mem_primalFeasibleSlice_add_smul_of_kernel
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) {x d : EuclideanSpace ℝ (Fin n)}
    (hxA : A.mulVec x = b) (hxPos : EuclideanSpace.IsStrictlyPositive x) (hdA : A.mulVec d = 0) :
    ∀ᶠ t : ℝ in nhds 0, x + t • d ∈ primalFeasibleSlice A b := by
  have hcoord : ∀ i : Fin n, ∀ᶠ t : ℝ in nhds 0, 0 < (x + t • d : EuclideanSpace ℝ (Fin n)) i := by
    intro i
    let coord : ℝ → ℝ := fun t ↦ (x + t • d : EuclideanSpace ℝ (Fin n)) i
    have hcoordCont : Continuous coord := by
      change Continuous (fun t : ℝ ↦ x i + t * d i)
      exact continuous_const.add (continuous_id.mul continuous_const)
    have hEventually :
        ∀ᶠ t : ℝ in nhds 0, coord t ∈ Set.Ioi 0 :=
      hcoordCont.continuousAt.preimage_mem_nhds
        (isOpen_Ioi.mem_nhds (by simpa [coord] using hxPos i))
    -- Continuity preserves strict positivity of each coordinate near `t = 0`.
    simpa [coord] using hEventually
  have hPos : ∀ᶠ t : ℝ in nhds 0, EuclideanSpace.IsStrictlyPositive (x + t • d) := by
    simpa [EuclideanSpace.IsStrictlyPositive] using
      (Finset.univ.eventually_all.2 fun i _ ↦ hcoord i)
  filter_upwards [hPos] with t htPos
  constructor
  · -- The affine equation is preserved exactly along kernel directions.
    calc
      A.mulVec (x + t • d) = A.mulVec x + t • A.mulVec d := by
        rw [Matrix.mulVec_add, Matrix.mulVec_smul]
      _ = b + t • 0 := by rw [hxA, hdA]
      _ = b := by simp
  · exact htPos

/-- The line derivative of the primal logarithmic
barrier at a strictly positive point is the reduced-cost dot product `⟪c - τ / x, d⟫`. -/
lemma hasLineDerivAt_primalBarrierObjective
    {τ : ℝ} (c : EuclideanSpace ℝ (Fin n)) {x d : EuclideanSpace ℝ (Fin n)}
    (hxPos : EuclideanSpace.IsStrictlyPositive x) :
    HasLineDerivAt ℝ (primalBarrierObjective τ c)
      (((fun i ↦ c i - τ / x i) ⬝ᵥ d)) x d := by
  have hcoord :
      ∀ i : Fin n,
        HasDerivAt
          (fun t : ℝ ↦ c i * (x i + t * d i) - τ * Real.log (x i + t * d i))
          (c i * d i - τ * (d i / x i)) 0 := by
    intro i
    have hConst : HasDerivAt (fun _ : ℝ ↦ x i) 0 0 := by
      simpa using (hasDerivAt_const (x := (0 : ℝ)) (c := x i))
    have hMul : HasDerivAt (fun t : ℝ ↦ t * d i) (d i) 0 := by
      simpa using (hasDerivAt_id' (x := (0 : ℝ))).mul_const (d i)
    have hArg : HasDerivAt (fun t : ℝ ↦ x i + t * d i) (d i) 0 := by
      change HasDerivAt ((fun _ : ℝ ↦ x i) + fun t : ℝ ↦ t * d i) (d i) 0
      simpa using hConst.add hMul
    have hLog : HasDerivAt (fun t : ℝ ↦ Real.log (x i + t * d i)) (d i / x i) 0 := by
      simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
        hArg.log (by simpa using (hxPos i).ne')
    -- Differentiate the linear and logarithmic pieces separately before subtracting them.
    change
      HasDerivAt
        ((fun t : ℝ ↦ c i * (x i + t * d i)) - fun t : ℝ ↦ τ * Real.log (x i + t * d i))
        (c i * d i - τ * (d i / x i)) 0
    exact (hArg.const_mul (c i)).sub (hLog.const_mul τ)
  have hsum :
      HasDerivAt
        (fun t : ℝ ↦ ∑ i, (c i * (x i + t * d i) - τ * Real.log (x i + t * d i)))
        (∑ i, (c i * d i - τ * (d i / x i))) 0 := by
    simpa using HasDerivAt.fun_sum (u := Finset.univ) (fun i _ ↦ hcoord i)
  have hpath :
      HasDerivAt (fun t : ℝ ↦ primalBarrierObjective τ c (x + t • d))
        (∑ i, (c i * d i - τ * (d i / x i))) 0 := by
    convert hsum using 1
    · ext t
      simp [primalBarrierObjective, dotProduct, ← Finset.mul_sum, Finset.sum_sub_distrib]
  have hvalue :
      (∑ i, (c i * d i - τ * (d i / x i))) = ((fun i ↦ c i - τ / x i) ⬝ᵥ d) := by
    rw [dotProduct]
    refine Finset.sum_congr rfl ?_
    intro i hi
    have hxi : x i ≠ 0 := (hxPos i).ne'
    field_simp [hxi]
  -- Repackage the scalar path derivative as a line derivative at `x` along `d`.
  exact hvalue ▸ (by simpa [HasLineDerivAt] using hpath)

/-- A minimizer of the primal barrier on the affine
strictly-positive slice has reduced cost orthogonal to every feasible direction in `ker A`. -/
lemma barrierReducedCost_orthogonalKernel_of_isMinOn
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (c : EuclideanSpace ℝ (Fin n)) {τ : ℝ} {xτ : EuclideanSpace ℝ (Fin n)}
    (hxτA : A.mulVec xτ = b) (hxτPos : EuclideanSpace.IsStrictlyPositive xτ)
    (hxτMin : IsMinOn (primalBarrierObjective τ c) (primalFeasibleSlice A b) xτ) :
    ∀ d : EuclideanSpace ℝ (Fin n), A.mulVec d = 0 → ((fun i ↦ c i - τ / xτ i) ⬝ᵥ d = 0) := by
  intro d hdA
  have hEventually :
      ∀ᶠ t : ℝ in nhds 0, xτ + t • d ∈ primalFeasibleSlice A b :=
    eventually_mem_primalFeasibleSlice_add_smul_of_kernel A b hxτA hxτPos hdA
  have hDeriv :
      HasLineDerivAt ℝ (primalBarrierObjective τ c)
        (((fun i ↦ c i - τ / xτ i) ⬝ᵥ d)) xτ d :=
    hasLineDerivAt_primalBarrierObjective c hxτPos
  -- The on-slice line-derivative vanishes at a minimizer.
  exact hxτMin.hasLineDerivAt_eq_zero hDeriv hEventually

end LinearProgramming
