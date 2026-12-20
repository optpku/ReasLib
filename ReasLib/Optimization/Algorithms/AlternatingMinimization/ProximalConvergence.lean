/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Algorithms.AlternatingMinimization.ProximalRun
public import ReasLib.Analysis.Calculus.LSmooth.GradientBounds
public import ReasLib.Analysis.KurdykaLojasiewicz.Limiting
import ReasLib.Analysis.KurdykaLojasiewicz.LocalConvergence
import ReasLib.Analysis.Calculus.Subdifferential.Frechet.InnerProduct.WithTop
public import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Convergence of exact proximal alternating minimization

Each block update minimizes its exact slice plus a quadratic displacement
penalty. Uniform positive lower and upper bounds on the penalties give
sufficient descent and, with Lipschitz gradient of the coupling on bounded
sets, a subgradient residual controlled by the step length.

For a bounded run with an initially proper first-block slice and a
lower-bounded objective satisfying the Kurdyka–Łojasiewicz property, these
estimates give convergence to a point whose limiting subdifferential
contains zero.
-/

public section

open Filter PALM Subdifferential
open scoped Topology RealInnerProductSpace

namespace AlternatingMinimization

section Model

variable {n m : ℕ}
  {f : EuclideanSpace ℝ (Fin n) → WithTop ℝ} {g : EuclideanSpace ℝ (Fin m) → WithTop ℝ}
  {H : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → ℝ}
  {c d : ℝ} {s t : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)}

/-- The smooth part left after subtracting the two
penalized slice objectives from the full objective. -/
private noncomputable def sweepModel
    (H : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → ℝ) (c d : ℝ)
    (s t w : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) : ℝ :=
  H w - H (w.1, s.2) - H (t.1, w.2) -
    (c / 2) * ‖w.1 - s.1‖ ^ 2 - (d / 2) * ‖w.2 - s.2‖ ^ 2

/-- At a legal sweep's final point, the change in the
smooth model is a global lower bound for the change in the objective. -/
private lemma proxStepLowerModel (ht : t ∈ prox_step (objective f g H) c d s)
    (hm : objective f g H (t.1, s.2) < ⊤)
    (w : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :
    objective f g H t + WithTop.some (sweepModel H c d s t w - sweepModel H c d s t t) ≤
      objective f g H w := by
  let A := fun x ↦ H (x, s.2) + (c / 2) * ‖x - s.1‖ ^ 2
  let B := fun y ↦ H (t.1, y) + (d / 2) * ‖y - s.2‖ ^ 2
  -- Remove the finite frozen terms from the respective block comparisons.
  have hblocks := (WithTop.add_lt_top.mp (WithTop.add_lt_top.mp hm).1)
  have h := (mem_prox_step_iff _ _ _ _ _).mp ht
  obtain ⟨hx, hy⟩ := (mem_prox_step_iff_of_pos _ _ _ h.1.1 h.2.1).mp ht
  have hfirst : f t.1 + WithTop.some (A t.1) ≤ f w.1 + WithTop.some (A w.1) := by
    refine WithTop.le_of_add_le_add_left hblocks.2.ne ?_
    simpa only [PALM.objective_apply, Prod.fst, Prod.snd, A, WithTop.coe_add, add_assoc, add_left_comm]
      using isMinOn_univ_iff.mp hx w.1
  have hsecond : g t.2 + WithTop.some (B t.2) ≤ g w.2 + WithTop.some (B w.2) := by
    refine WithTop.le_of_add_le_add_left hblocks.1.ne ?_
    simpa only [PALM.objective_apply, Prod.fst, Prod.snd, B, WithTop.coe_add, add_assoc] using isMinOn_univ_iff.mp hy w.2
  -- Sum the independent slice comparisons and restore the smooth correction.
  have hrepresentation (v : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :
      objective f g H v = (f v.1 + WithTop.some (A v.1)) +
        (g v.2 + WithTop.some (B v.2)) + WithTop.some (sweepModel H c d s t v) := by
    have hrecombine : A v.1 + B v.2 + sweepModel H c d s t v = H v := by
      dsimp only [A, B, sweepModel]
      ring
    rw [show objective f g H v = f v.1 + g v.2 + WithTop.some (H v) from
      PALM.objective_apply f g H v.1 v.2, ← hrecombine, WithTop.coe_add, WithTop.coe_add]
    ac_rfl
  rw [hrepresentation t, hrepresentation w, add_assoc, ← WithTop.coe_add,
    add_sub_cancel]
  exact add_le_add (add_le_add hfirst hsecond) le_rfl

end Model

section Displacements

variable {Z : Type*} [MetricSpace Z] {z : ℕ → Z} {e : ℕ → ℝ} {q : Z} {a : ℝ}

/-- Quadratic descent to a finite level implies
that successive displacements tend to zero. -/
private lemma stepDistTendstoZero (ha : 0 < a) (he : Tendsto e atTop (𝓝 0))
    (hDesc : ∀ k, a * dist (z (k + 1)) (z k) ^ 2 ≤ e k - e (k + 1)) :
    Tendsto (fun k ↦ dist (z (k + 1)) (z k)) atTop (𝓝 0) := by
  -- The square root of the rescaled energy drop bounds the displacement.
  have he' : Tendsto (fun k ↦ e (k + 1)) atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat 1).2 he
  have hDrop : Tendsto (fun k ↦ (e k - e (k + 1)) / a) atTop (𝓝 0) := by
    simpa only [sub_self, zero_div] using (he.sub he').div_const a
  have hSqrt : Tendsto (fun k ↦ Real.sqrt ((e k - e (k + 1)) / a)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp hDrop
  refine squeeze_zero (fun _ ↦ dist_nonneg) (fun k ↦ Real.le_sqrt_of_sq_le ?_) hSqrt
  apply (le_div_iff₀ ha).mpr
  simpa only [mul_comm] using hDesc k

end Displacements

section Residual

variable {n m : ℕ}
  {f : EuclideanSpace ℝ (Fin n) → WithTop ℝ} {g : EuclideanSpace ℝ (Fin m) → WithTop ℝ}
  {H : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → ℝ}
  {c d : ℝ} {s t : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)}

/-- A differentiable lower support gives a
Fréchet subgradient of an extended-real objective at the contact point. -/
private lemma frechetOfLowerSupport {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {ψ : E → WithTop ℝ} {F : E → ℝ} {x v : E}
    (hFin : ψ x < ⊤) (hF : HasGradientAt F v x)
    (hSupport : ∀ y, ψ x + WithTop.some (F y - F x) ≤ ψ y) :
    v ∈ frechet (WithBot.some ∘ ψ) x := by
  -- The first-order remainder of the lower support bounds the subgradient error.
  refine mem_frechet_withTop_iff.mpr ⟨hFin, ?_⟩
  intro ε hε
  filter_upwards [(hasGradientAt_iff_isLittleO.mp hF).bound hε] with y hy
  have hLower : inner ℝ v (y - x) - ε * ‖y - x‖ ≤ F y - F x := by
    rw [Real.norm_eq_abs] at hy
    linarith only [(abs_le.mp hy).1]
  exact (add_le_add_right (WithTop.coe_le_coe.mpr hLower) _).trans (hSupport y)

/-- The sweep residual is the coupling-gradient
change on the first block minus the weighted displacement on each block. -/
private noncomputable def sweepResidual
    (H : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → ℝ) (c d : ℝ)
    (s t : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :
    WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :=
  let G := gradient (H ∘ WithLp.ofLp : WithLp 2 _ → ℝ)
  let delta := G (WithLp.toLp 2 t) - G (WithLp.toLp 2 (t.1, s.2))
  WithLp.toLp 2 (delta.fst - c • (t.1 - s.1), - (d • (t.2 - s.2)))

/-- The gradient of the lifted sweep model at the
new point is the sweep residual. -/
private lemma sweepModelHasGradient (hH : ContDiff ℝ 1 H) :
    HasGradientAt (sweepModel H c d s t ∘ WithLp.ofLp) (sweepResidual H c d s t)
      (WithLp.toLp 2 t) := by
  let z := WithLp.toLp 2 t
  let toLpL := (WithLp.prodContinuousLinearEquiv 2 ℝ
    (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin m))).symm.toContinuousLinearMap
  let fstL := WithLp.fstL 2 ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin m))
  let sndL := WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin m))
  -- Differentiate the full coupling and its two frozen-coordinate versions.
  have hForget : ⇑(WithLp.prodContinuousLinearEquiv 2 ℝ
      (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin m))) = WithLp.ofLp := rfl
  have hDiff := (hH.differentiable one_ne_zero).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).differentiable
  rw [hForget] at hDiff
  have hJoint (x : WithLp 2 _) := (hDiff x).hasGradientAt.hasFDerivAt
  have hFst := toLpL.hasFDerivAt.comp z
    ((hasFDerivAt_prodMk_left t.1 s.2).comp z fstL.hasFDerivAt)
  have hSnd := toLpL.hasFDerivAt.comp z
    ((hasFDerivAt_prodMk_right t.1 t.2).comp z sndL.hasFDerivAt)
  have hA := (hJoint (WithLp.toLp 2 (t.1, s.2))).comp z hFst
  have hB := (hJoint z).comp z hSnd
  -- The quadratic derivatives give the two weighted coordinate displacements.
  have hP := (((fstL.hasFDerivAt (x := z)).sub_const s.1).norm_sq).const_mul (c / 2)
  have hQ := (((sndL.hasFDerivAt (x := z)).sub_const s.2).norm_sq).const_mul (d / 2)
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (((hJoint z).sub hA |>.sub hB |>.sub hP).sub hQ).congr_fderiv ?_
  ext direction
  -- Evaluate the derivative on an arbitrary direction and pair its two coordinates.
  simp only [sub_apply, ContinuousLinearMap.comp_apply,
    smul_apply, smul_eq_mul, innerSL_apply_apply,
    InnerProductSpace.toDual_apply_apply, WithLp.prod_inner_apply, fstL, sndL,
    WithLp.fstL_apply, WithLp.sndL_apply, ContinuousLinearMap.inl_apply,
    ContinuousLinearMap.inr_apply, toLpL, ContinuousLinearEquiv.coe_coe,
    WithLp.prodContinuousLinearEquiv_symm_apply, WithLp.toLp_fst, WithLp.toLp_snd,
    inner_zero_right, add_zero, zero_add, sweepResidual, WithLp.sub_fst,
    inner_sub_left, real_inner_smul_left, inner_neg_left, WithLp.ofLp_fst, WithLp.ofLp_snd, z]
  ring

/-- An exact sweep from a finite mixed point
produces a Fréchet subgradient at the final point. -/
private lemma sweepResidualMemFrechet (hH : ContDiff ℝ 1 H)
    (ht : t ∈ prox_step (objective f g H) c d s) (hm : objective f g H (t.1, s.2) < ⊤) :
    sweepResidual H c d s t ∈ frechet (WithBot.some ∘ objective f g H ∘ WithLp.ofLp)
      (WithLp.toLp 2 t) := by
  -- The lower model contacts the objective at the final point.
  refine frechetOfLowerSupport ?_ (sweepModelHasGradient hH) ?_
  · simpa only [Function.comp_apply, WithLp.ofLp_toLp] using (prox_step_finite ht hm).2
  · intro y
    simpa only [Function.comp_apply, WithLp.ofLp_toLp] using proxStepLowerModel ht hm y.ofLp

end Residual

section Cluster

variable {n m : ℕ}
  {f : EuclideanSpace ℝ (Fin n) → WithTop ℝ} {g : EuclideanSpace ℝ (Fin m) → WithTop ℝ}
  {H : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → ℝ}

/-- A uniformly bounded nonnegative weight times
a squared displacement tends to zero when the displacement does. -/
private lemma weightedSqTendstoZero {w r : ℕ → ℝ} {M : ℝ}
    (hw : ∀ k, w k ∈ Set.Icc 0 M) (hr : Tendsto r atTop (𝓝 0)) :
    Tendsto (fun k ↦ (w k / 2) * r k ^ 2) atTop (𝓝 0) := by
  -- Use the upper weight to squeeze the quadratic costs.
  have hBound : Tendsto (fun k ↦ (M / 2) * r k ^ 2) atTop (𝓝 0) := by
    simpa only [zero_pow (Nat.succ_ne_zero 1), mul_zero] using (hr.pow 2).const_mul (M / 2)
  exact squeeze_zero (fun k ↦ mul_nonneg (div_nonneg (hw k).1 zero_le_two) (sq_nonneg _))
    (fun k ↦ mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (hw k).2 zero_le_two)
      (sq_nonneg _)) hBound

/-- The common limit of the old and new points of
converging sweeps has the limiting objective value. -/
private lemma proxClusterValueEq (hf : LowerSemicontinuous f) (hg : LowerSemicontinuous g)
    (hH : Continuous H) {s t : ℕ → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)}
    {q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)} {r M : ℝ} {c d : ℕ → ℝ}
    (hc : ∀ k, c k ∈ Set.Icc 0 M) (hd : ∀ k, d k ∈ Set.Icc 0 M)
    (hs : Tendsto s atTop (𝓝 q)) (ht : Tendsto t atTop (𝓝 q))
    (hSweep : ∀ k, t k ∈ prox_step (objective f g H) (c k) (d k) (s k))
    (hMixed : ∀ k, objective f g H ((t k).1, (s k).2) < ⊤)
    (hVal : Tendsto (WithBot.some ∘ objective f g H ∘ t : ℕ → EReal) atTop (𝓝 (r : EReal))) :
    (WithBot.some (objective f g H q) : EReal) = ↑r := by
  let σ : _ → EReal := WithBot.some ∘ objective f g H
  -- Lower semicontinuity bounds the cluster value above by the limiting energy.
  have hLe : σ q ≤ (r : EReal) := by
    have hLsc : LowerSemicontinuousAt σ q := (WithTop.lowerSemicontinuous_withBotSome_iff.mpr
      (PALM.objective_lowerSemicontinuous hf hg hH)) q
    by_contra! h
    obtain ⟨b, hb, hbq⟩ := exists_between h
    have hAbove := ht.eventually (hLsc b hbq)
    exact ((hAbove.and (hVal.eventually_lt_const hb)).exists).elim fun _ hh ↦
      (lt_asymm hh.1 hh.2)
  -- The lower model at the cluster point gives the opposite bound: its correction vanishes.
  have hP (v : ℕ → EuclideanSpace ℝ (Fin n)) (hv : Tendsto v atTop (𝓝 q.1)) :=
    weightedSqTendstoZero hc (by simpa only [dist_self] using hv.dist hs.fst_nhds)
  have hQ (v : ℕ → EuclideanSpace ℝ (Fin m)) (hv : Tendsto v atTop (𝓝 q.2)) :=
    weightedSqTendstoZero hd (by simpa only [dist_self] using hv.dist hs.snd_nhds)
  have hMix := hH.continuousAt.tendsto.comp (ht.fst_nhds.prodMk_nhds hs.snd_nhds)
  have hFirst := hH.continuousAt.tendsto.comp
    ((tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ q.1) atTop (𝓝 q.1)).prodMk_nhds hs.snd_nhds)
  have hSecond := hH.continuousAt.tendsto.comp
    (ht.fst_nhds.prodMk_nhds (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ q.2) atTop (𝓝 q.2)))
  have hAtT : Tendsto (fun k ↦ sweepModel H (c k) (d k) (s k) (t k) (t k)) atTop (𝓝 (- H q)) := by
    simpa only [sweepModel, sub_self, zero_sub, sub_zero, Function.comp_def, dist_eq_norm] using
      (((hH.continuousAt.tendsto.comp ht).sub hMix).sub (hH.continuousAt.tendsto.comp ht)).sub
        (hP _ ht.fst_nhds) |>.sub (hQ _ ht.snd_nhds)
  have hAtQ : Tendsto (fun k ↦ sweepModel H (c k) (d k) (s k) (t k) q) atTop (𝓝 (- H q)) := by
    have hConst : Tendsto (fun _ : ℕ ↦ H q) atTop (𝓝 (H q)) := tendsto_const_nhds
    simpa only [sweepModel, sub_self, zero_sub, sub_zero, Function.comp_def, dist_eq_norm] using
      ((hConst.sub hFirst).sub hSecond).sub (hP _ tendsto_const_nhds) |>.sub
        (hQ _ tendsto_const_nhds)
  let correction := fun k ↦ sweepModel H (c k) (d k) (s k) (t k) q -
    sweepModel H (c k) (d k) (s k) (t k) (t k)
  have hCorrection : Tendsto (fun k ↦ (correction k : EReal)) atTop (𝓝 (0 : EReal)) := by
    simpa only [sub_self, EReal.coe_zero, correction] using EReal.tendsto_coe.mpr (hAtQ.sub hAtT)
  have hSum : Tendsto (fun k ↦ σ (t k) + (correction k : EReal)) atTop (𝓝 (r : EReal)) := by
    have hVal' : Tendsto (fun k ↦ σ (t k)) atTop (𝓝 (r : EReal)) := hVal
    simpa only [Function.comp_def, EReal.coe_zero, add_zero] using
      (EReal.continuousAt_add_coe_coe r 0).tendsto.comp (hVal'.prodMk_nhds hCorrection)
  have hGe : (r : EReal) ≤ σ q := by
    refine le_of_tendsto' hSum fun k ↦ ?_
    have hModel := WithBot.coe_le_coe.mpr (proxStepLowerModel (hSweep k) (hMixed k) q)
    rw [WithBot.coe_add] at hModel
    exact hModel
  exact le_antisymm hLe hGe

end Cluster

section ConvergenceData

variable {n m : ℕ}
  {ψ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → WithTop ℝ}
  {H : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → ℝ}
  {s t : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)} {c d lower upper : ℝ}

/-- On the finite tail, descent controls the square
of the ℓ² product distance with the common lower penalty bound. -/
private lemma proxRealDescent (ht : t ∈ prox_step ψ c d s)
    (hsFin : ψ s < ⊤) (htFin : ψ t < ⊤) (hc : lower ≤ c) (hd : lower ≤ d) :
    (lower / 2) * dist (WithLp.toLp 2 t) (WithLp.toLp 2 s) ^ 2 ≤
      EReal.toReal (WithBot.some (ψ s)) - EReal.toReal (WithBot.some (ψ t)) := by
  -- Reflect descent into real arithmetic at the two finite objective values.
  obtain ⟨u, hu⟩ := WithTop.ne_top_iff_exists.mp hsFin.ne
  obtain ⟨v, hv⟩ := WithTop.ne_top_iff_exists.mp htFin.ne
  have h := prox_step_sufficient_decrease ht
  rw [← hu, ← hv, ← WithTop.coe_add, WithTop.coe_le_coe] at h
  have huReal : EReal.toReal (WithBot.some (ψ s)) = u := by
    rw [← hu]
    exact EReal.toReal_coe u
  have hvReal : EReal.toReal (WithBot.some (ψ t)) = v := by
    rw [← hv]
    exact EReal.toReal_coe v
  rw [huReal, hvReal, dist_eq_norm,
    WithLp.prod_norm_sq_eq_of_L2, WithLp.sub_fst, WithLp.sub_snd, WithLp.toLp_fst,
    WithLp.toLp_fst, WithLp.toLp_snd, WithLp.toLp_snd, mul_add]
  exact (add_le_add
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hc zero_le_two) (sq_nonneg _))
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hd zero_le_two) (sq_nonneg _))).trans
    (le_sub_iff_add_le.mpr ((add_comm _ v).trans_le h))

/-- The ℓ² norm of a pair is bounded above by
the sum of the two block norms. -/
private lemma normLiftLeAdd {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    (x : X) (y : Y) : ‖WithLp.toLp 2 (x, y)‖ ≤ ‖x‖ + ‖y‖ := by
  -- Decompose the pair into its two axes and use the triangle inequality.
  have h : (x, y) = (x, 0) + (0, y) := by simp only [Prod.mk_add_mk, add_zero, zero_add]
  conv_lhs => rw [h, WithLp.toLp_add]
  simpa only [WithLp.norm_toLp_fst, WithLp.norm_toLp_snd] using
    norm_add_le (WithLp.toLp 2 (x, (0 : Y))) (WithLp.toLp 2 ((0 : X), y))

/-- One Lipschitz estimate at the mixed and new
points controls the norm of the entire sweep residual. -/
private lemma sweepResidualNormLe {M : ℝ}
    (hc : c ∈ Set.Icc 0 upper) (hd : d ∈ Set.Icc 0 upper) (hM : 0 ≤ M)
    (hGrad : let G := gradient (H ∘ WithLp.ofLp : WithLp 2 _ → ℝ)
      ‖G (WithLp.toLp 2 t) - G (WithLp.toLp 2 (t.1, s.2))‖ ≤
        M * dist (WithLp.toLp 2 t) (WithLp.toLp 2 (t.1, s.2))) :
    ‖sweepResidual H c d s t‖ ≤ (M + upper + upper) * dist (WithLp.toLp 2 t) (WithLp.toLp 2 s) := by
  let z := WithLp.toLp 2 t
  let w := WithLp.toLp 2 s
  let mixed := WithLp.toLp 2 (t.1, s.2)
  let G := gradient (H ∘ WithLp.ofLp : WithLp 2 _ → ℝ)
  let delta := G z - G mixed
  -- A mixed-to-new displacement moves just the second block.
  have hMixed : dist z mixed = dist t.2 s.2 := by
    simp only [z, mixed, WithLp.prod_dist_eq_of_L2, WithLp.toLp_fst, WithLp.toLp_snd,
      dist_self, zero_pow (Nat.succ_ne_zero 1), zero_add, Real.sqrt_sq_eq_abs,
      abs_of_nonneg dist_nonneg]
  have hy : ‖t.2 - s.2‖ ≤ dist z w := by
    simpa only [dist_eq_norm, WithLp.sub_snd, z, w, WithLp.toLp_snd] using WithLp.dist_snd_le z w
  have hx : ‖t.1 - s.1‖ ≤ dist z w := by
    simpa only [dist_eq_norm, WithLp.sub_fst, z, w, WithLp.toLp_fst] using WithLp.dist_fst_le z w
  have hyDist : dist t.2 s.2 ≤ dist z w := by rwa [dist_eq_norm t.2 s.2]
  have hDelta := (WithLp.norm_fst_le _ delta).trans
    (hGrad.trans (mul_le_mul_of_nonneg_left (hMixed.trans_le hyDist) hM))
  -- Bound the two weighted steps and add the coupling-gradient change.
  have hcx : c * ‖t.1 - s.1‖ ≤ upper * dist z w :=
    (mul_le_mul_of_nonneg_left hx hc.1).trans (mul_le_mul_of_nonneg_right hc.2 dist_nonneg)
  have hdy : d * ‖t.2 - s.2‖ ≤ upper * dist z w :=
    (mul_le_mul_of_nonneg_left hy hd.1).trans (mul_le_mul_of_nonneg_right hd.2 dist_nonneg)
  calc
    ‖sweepResidual H c d s t‖ ≤ ‖delta.fst - c • (t.1 - s.1)‖ + ‖-(d • (t.2 - s.2))‖ :=
      normLiftLeAdd _ _
    _ ≤ ‖delta.fst‖ + c * ‖t.1 - s.1‖ + d * ‖t.2 - s.2‖ := by
      have hFirst := norm_sub_le delta.fst (c • (t.1 - s.1))
      simpa only [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg hc.1,
        abs_of_nonneg hd.1] using add_le_add hFirst (le_refl ‖d • (t.2 - s.2)‖)
    _ ≤ _ := by
      rw [add_mul, add_mul]
      exact add_le_add (add_le_add hDelta hcx) hdy

/-- A bounded orbit gives a uniform relative-error
bound for the residuals, by using one ball for the new and mixed iterates. -/
private lemma proxRunResidualBound
    (hGradient : ReasLib.HasLipschitzGradientOnBounded (H ∘ WithLp.ofLp : WithLp 2 _ → ℝ))
    (p : ℕ → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) (c d : ℕ → ℝ)
    (hBounded : Bornology.IsBounded (Set.range p)) (hUpper : 0 < upper)
    (hPen : ∀ k, c k ∈ Set.Icc 0 upper ∧ d k ∈ Set.Icc 0 upper) :
    ∃ B : ℝ, 0 < B ∧ ∀ k, ‖sweepResidual H (c k) (d k) (p k) (p (k + 1))‖ ≤
      B * dist (WithLp.toLp 2 (p (k + 1))) (WithLp.toLp 2 (p k)) := by
  -- The norm bound on each block puts all mixed pairs in the same ℓ² ball.
  obtain ⟨R, hR⟩ := hBounded.exists_norm_le
  let X := WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))
  have hBall (i j : ℕ) : WithLp.toLp 2 ((p i).1, (p j).2) ∈ Metric.closedBall (0 : X) (R + R) := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (normLiftLeAdd _ _).trans (add_le_add
      ((norm_fst_le (p i)).trans (hR _ (Set.mem_range_self i)))
      ((norm_snd_le (p j)).trans (hR _ (Set.mem_range_self j))))
  obtain ⟨M, hM, hLip⟩ := ReasLib.HasLipschitzGradientOnBounded.on hGradient
    (Metric.isBounded_closedBall (x := (0 : X)) (r := R + R))
  -- Apply the common Lipschitz estimate at the two points of each sweep.
  refine ⟨(M : ℝ) + upper + upper, add_pos (add_pos_of_nonneg_of_pos M.coe_nonneg hUpper) hUpper,
    fun k ↦ sweepResidualNormLe (hPen k).1 (hPen k).2 M.coe_nonneg ?_⟩
  have hNew : WithLp.toLp 2 (p (k + 1)) ∈ Metric.closedBall (0 : X) (R + R) := hBall (k + 1) (k + 1)
  have hGrad := hLip.dist_le_mul _ hNew _ (hBall (k + 1) k)
  rwa [dist_eq_norm (gradient (H ∘ WithLp.ofLp) (WithLp.toLp 2 (p (k + 1))))] at hGrad

end ConvergenceData

/-- A bounded exact proximal Gauss–Seidel run converges to a limiting critical point
when the objective is bounded below, the initial first-block slice is proper, both
penalties are uniformly bounded above and away from zero, the lifted coupling has
Lipschitz gradient on bounded sets, and the lifted objective satisfies the
Kurdyka–Łojasiewicz property. The block costs are proper and lower semicontinuous
and the coupling is C¹. -/
theorem prox_tendsto_critical {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → WithTop ℝ) (g : EuclideanSpace ℝ (Fin m) → WithTop ℝ)
    (hfProper : WithTop.IsProper f) (hfLsc : LowerSemicontinuous f)
    (hgProper : WithTop.IsProper g) (hgLsc : LowerSemicontinuous g)
    (H : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → ℝ) (hH : ContDiff ℝ 1 H)
    (p : ℕ → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) (c d : ℕ → ℝ)
    (hRun : ∀ k, p (k + 1) ∈ prox_step (objective f g H) (c k) (d k) (p k))
    (hLower : (⊥ : EReal) < (⨅ q, (WithBot.some (objective f g H q) : EReal)))
    (hInitial : WithTop.IsProper (fun x ↦ objective f g H (x, (p 0).2)))
    (lower upper : ℝ) (hPositive : 0 < lower)
    (hPenalties : ∀ k, c k ∈ Set.Icc lower upper ∧ d k ∈ Set.Icc lower upper)
    (hGradient : ReasLib.HasLipschitzGradientOnBounded (H ∘ WithLp.ofLp : WithLp 2 _ → ℝ))
    (hKL : KurdykaLojasiewicz.IsKL (objective f g H ∘ WithLp.ofLp : WithLp 2 _ → WithTop ℝ))
    (hBounded : Bornology.IsBounded (Set.range p)) :
    ∃ q, Tendsto p atTop (nhds q) ∧
      0 ∈ limitingOnDomain (objective f g H ∘ WithLp.ofLp) (WithLp.toLp 2 q) := by
  let tail := fun k ↦ p (k + 1)
  let z := WithLp.toLp 2 ∘ tail
  let ψ := objective f g H ∘ (WithLp.ofLp : WithLp 2 _ → _)
  let σ : WithLp 2 _ → EReal := WithBot.some ∘ ψ
  -- Start at the first completed sweep: the comparison witness need not be the initial point.
  obtain ⟨x, hx⟩ := hInitial
  have hStart := (prox_step_finite (hRun 0) hx).2
  have hAnti := prox_values_antitone f g hfProper hfLsc hgProper hgLsc H hH p c d hRun
  have hFin k : objective f g H (tail k) < ⊤ :=
    (hAnti (Nat.succ_le_succ (Nat.zero_le k))).trans_lt hStart
  have hMixed k : objective f g H ((tail (k + 1)).1, (tail k).2) < ⊤ :=
    (prox_step_finite (hRun (k + 1)) (hFin k)).1
  obtain ⟨r, hr⟩ := prox_values_tendsto f g hfProper hfLsc hgProper hgLsc H hH p c d hRun
    hLower ⟨1, hStart⟩
  have hEnergy : Tendsto (σ ∘ z) atTop (𝓝 (r : EReal)) := (tendsto_add_atTop_iff_nat 1).2 hr
  let e := fun k ↦ (σ (z k)).toReal - r
  have hReal : Tendsto (fun k ↦ (σ (z k)).toReal) atTop (𝓝 r) := by
    have h := (EReal.tendsto_toReal (EReal.coe_ne_top r) (EReal.coe_ne_bot r)).comp hEnergy
    rw [EReal.toReal_coe] at h
    exact h
  have he : Tendsto e atTop (𝓝 0) := by
    simpa only [e, sub_self] using hReal.sub_const r
  have hDesc k : (lower / 2) * dist (z (k + 1)) (z k) ^ 2 ≤ e k - e (k + 1) := by
    have h := proxRealDescent (hRun (k + 1)) (hFin k) (hFin (k + 1))
      (hPenalties (k + 1)).1.1 (hPenalties (k + 1)).2.1
    have hGap : e k - e (k + 1) = (σ (z k)).toReal - (σ (z (k + 1))).toReal := by
      dsimp only [e]
      ring
    rw [hGap]
    exact h
  have hStep := stepDistTendstoZero (half_pos hPositive) he hDesc
  have hPen k : c k ∈ Set.Icc 0 upper ∧ d k ∈ Set.Icc 0 upper :=
    ⟨⟨hPositive.le.trans (hPenalties k).1.1, (hPenalties k).1.2⟩,
      ⟨hPositive.le.trans (hPenalties k).2.1, (hPenalties k).2.2⟩⟩
  have hUpper := hPositive.trans_le ((hPenalties 0).1.1.trans (hPenalties 0).1.2)
  obtain ⟨B, hB, hBound⟩ := proxRunResidualBound hGradient p c d hBounded hUpper hPen
  let v := fun k ↦ sweepResidual H (c (k + 1)) (d (k + 1)) (tail k) (tail (k + 1))
  have hError k : ‖v k‖ ≤ B * dist (z (k + 1)) (z k) := hBound (k + 1)
  have hFrechet k : v k ∈ frechet σ (z (k + 1)) :=
    sweepResidualMemFrechet hH (hRun (k + 1)) (hMixed k)
  -- Extract a common cluster point of the old and new points of the sweeps.
  have hLiftBound := (WithLp.prod_lipschitzWith_toLp 2 _ _).isBounded_image hBounded
  obtain ⟨q, _, ix, hixMono, hCluster⟩ := tendsto_subseq_of_bounded hLiftBound
    (x := fun k ↦ z (k + 1)) (fun k ↦ ⟨tail (k + 1), Set.mem_range_self _, rfl⟩)
  have hix := hixMono.tendsto_atTop
  have hOld : Tendsto (z ∘ ix) atTop (𝓝 q) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    have hDist := tendsto_iff_dist_tendsto_zero.mp hCluster
    have hPrev := hStep.comp hix
    have hSum : Tendsto (fun j ↦ dist (z (ix j + 1)) (z (ix j)) + dist (z (ix j + 1)) q)
        atTop (𝓝 0) := by
      simpa only [Function.comp_def, zero_add] using hPrev.add hDist
    exact squeeze_zero (fun _ ↦ dist_nonneg) (fun j ↦
      (dist_triangle (z (ix j)) (z (ix j + 1)) q).trans_eq
        (congrArg (· + dist (z (ix j + 1)) q) (dist_comm _ _))) hSum
  have hAlong : Tendsto (σ ∘ fun j ↦ z (ix j + 1)) atTop (𝓝 (r : EReal)) :=
    ((tendsto_add_atTop_iff_nat 1).2 hEnergy).comp hix
  have hForget := WithLp.prod_continuous_ofLp 2
    (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin m))
  have hOld' : Tendsto (tail ∘ ix) atTop (𝓝 q.ofLp) :=
    hForget.continuousAt.tendsto.comp hOld
  have hNew' : Tendsto (fun j ↦ tail (ix j + 1)) atTop (𝓝 q.ofLp) :=
    hForget.continuousAt.tendsto.comp hCluster
  have hq : σ q = (r : EReal) := proxClusterValueEq hfLsc hgLsc hH.continuous
    (fun j ↦ (hPen (ix j + 1)).1) (fun j ↦ (hPen (ix j + 1)).2) hOld' hNew'
    (fun j ↦ hRun (ix j + 1)) (fun j ↦ hMixed (ix j)) hAlong
  -- Close the Fréchet graph using the synchronized position, value and residual limits.
  have hV : Tendsto (v ∘ ix) atTop (𝓝 0) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    have hControl : Tendsto (fun j ↦ B * dist (z (ix j + 1)) (z (ix j))) atTop (𝓝 0) := by
      simpa only [Function.comp_def, mul_zero] using (hStep.comp hix).const_mul B
    exact squeeze_zero (fun _ ↦ dist_nonneg)
      (fun j ↦ (dist_zero_right _).trans_le (hError (ix j))) hControl
  have hCrit : 0 ∈ limitingOnDomain ψ q := by
    refine mem_limitingOnDomain_iff.mpr ⟨WithBot.coe_lt_coe.mp ?_, ?_⟩
    · exact hq.trans_lt (EReal.coe_lt_top r)
    · refine mem_limiting_iff.mpr ⟨_, _, fun j ↦ hFrechet (ix j), hCluster, ?_, hV⟩
      have hAtCluster : Tendsto (σ ∘ fun j ↦ z (ix j + 1)) atTop (𝓝 (σ q)) := by
        rwa [hq]
      exact hAtCluster
  -- Align the energy and residual at each completed sweep for the KL criterion.
  let w := fun k ↦ z (k + 1)
  let incoming := fun k ↦ dist (z (k + 1)) (z k)
  let energy := fun k ↦ (σ (w k)).toReal
  have hEnergyReal : Tendsto energy atTop (𝓝 r) := (tendsto_add_atTop_iff_nat 1).2 hReal
  have hDecrease k : (lower / 2) * incoming (k + 1) ^ 2 ≤ energy k - energy (k + 1) := by
    simpa only [e, w, energy, incoming, sub_sub_sub_cancel_right] using hDesc (k + 1)
  have hEnergyAnti : Antitone energy := antitone_nat_of_succ_le fun k ↦
    sub_nonneg.mp ((mul_nonneg (half_pos hPositive).le (sq_nonneg _)).trans (hDecrease k))
  have hEnergyLower k : r ≤ energy k :=
    le_of_tendsto hEnergyReal ((eventually_ge_atTop k).mono fun _ hj ↦ hEnergyAnti hj)
  have hValue k : σ (w k) = (energy k : EReal) :=
    (EReal.coe_toReal (WithBot.coe_lt_coe.mpr (hFin (k + 1))).ne WithBot.coe_ne_bot).symm
  have hLim k : v k ∈ limiting σ (w k) :=
    mem_limiting_iff.mpr ⟨fun _ ↦ w k, fun _ ↦ v k, fun _ ↦ hFrechet k,
      tendsto_const_nhds, tendsto_const_nhds, tendsto_const_nhds⟩
  obtain ⟨φ, hφ⟩ := KurdykaLojasiewicz.at_iff_exists.mp (hKL.atPoint ⟨0, hCrit⟩)
  have hDistance k : dist (w k) (w (k + 1)) = incoming (k + 1) := dist_comm _ _
  have hConverges : Tendsto w atTop (𝓝 q) :=
    (KurdykaLojasiewicz.finite_length_of_attentive_cluster hixMono hCluster
      (half_pos hPositive) hB.le (fun _ ↦ dist_nonneg) hDistance hStep hEnergyReal
      hEnergyLower hDecrease hValue hq hLim hError hφ).2
  have hAll : Tendsto z atTop (𝓝 q) := (tendsto_add_atTop_iff_nat 1).1 hConverges
  refine ⟨q.ofLp, (tendsto_add_atTop_iff_nat 1).1 (hForget.continuousAt.tendsto.comp hAll), ?_⟩
  simpa only [WithLp.toLp_ofLp] using hCrit

end AlternatingMinimization
