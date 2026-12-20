/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
public import ReasLib.Analysis.KurdykaLojasiewicz.Limiting
public import ReasLib.Optimization.Proximal.WithTop.GradientStep
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Topology.Sequences
import ReasLib.Analysis.KurdykaLojasiewicz.LocalConvergence
import ReasLib.Optimization.Algorithms.ProximalGradient.WithTopDescent
import ReasLib.Optimization.Proximal.WithTop.Optimality
import ReasLib.Optimization.Proximal.WithTop.Regularity

/-!
# Kurdyka–Łojasiewicz convergence for proximal-gradient runs

Consider a bounded proximal-gradient run in finite-dimensional Euclidean space
for a proper, lower semicontinuous, bounded-below penalty valued in `WithTop ℝ`
plus a continuously differentiable real term. The inverse step sizes are
uniformly bounded above and uniformly above the Lipschitz constant of the
smooth gradient.

Sufficient decrease and a limiting-subgradient bound control the finite tail
starting at the first update. Under the Kurdyka–Łojasiewicz condition for the
composite objective, the tail has summable step lengths and the full sequence
converges to a point whose domain-restricted limiting subdifferential contains zero.
-/

public section

open Filter Set Subdifferential
open scoped Topology

section

variable {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → WithTop ℝ}
  {h : EuclideanSpace ℝ (Fin d) → ℝ} {Lh : NNReal}
  {x : ℕ → EuclideanSpace ℝ (Fin d)} {t : ℕ → ℝ} {tMin tMax : ℝ}
  (hSmooth : ContDiff ℝ 1 h) (hLip : LipschitzWith Lh (gradient h))
  (hfProper : WithTop.IsProper f) (hfLsc : LowerSemicontinuous f)
  (hfBelow : BddBelow (Set.range f))
  (hKL : KurdykaLojasiewicz.IsKL (fun y ↦ f y + WithTop.some (h y)))
  (hBounded : Bornology.IsBounded (Set.range x))
  (hGap : (Lh : ℝ) < tMin) (hLower : ∀ k, tMin ≤ t k) (hUpper : ∀ k, t k ≤ tMax)
  (hRun : ∀ k, x (k + 1) ∈ Moreau.prox f (t k) (x k - (t k)⁻¹ • gradient h (x k)))

include hSmooth hLip hfProper hfBelow hBounded hGap hLower hRun in
/-- The finite tail energies decrease quadratically to a finite
level, and consecutive step lengths tend to zero. -/
private lemma Moreau.gradientRunEnergy :
    ∃ (e : ℕ → ℝ) (c : ℝ),
      (∀ j, f (x (j + 1)) + (h (x (j + 1)) : WithTop ℝ) = (e j : WithTop ℝ)) ∧
      (∀ j, ((tMin - (Lh : ℝ)) / 2) * ‖x (j + 2) - x (j + 1)‖ ^ 2 ≤ e j - e (j + 1)) ∧
      Antitone e ∧ (∀ j, c ≤ e j) ∧ Tendsto e atTop (𝓝 c) ∧
      Tendsto (fun j ↦ ‖x (j + 1) - x j‖) atTop (𝓝 0) := by
  classical
  -- Each proximal successor has finite value, so descent can be read in ℝ.
  have hFinite j : f (x (j + 1)) + (h (x (j + 1)) : WithTop ℝ) < ⊤ :=
    WithTop.add_lt_top.mpr
      ⟨(Moreau.quadratic_support_of_mem_prox hfProper (hRun j)).1, WithTop.coe_lt_top _⟩
  choose e hEval using fun j ↦ WithTop.ne_top_iff_exists.mp (hFinite j).ne
  let a := (tMin - (Lh : ℝ)) / 2
  let δ (j : ℕ) := ‖x (j + 1) - x j‖
  have ha : 0 < a := half_pos (sub_pos.mpr hGap)
  have hDrop j : a * δ (j + 1) ^ 2 ≤ e j - e (j + 1) := by
    have ht : 0 < t (j + 1) := (Lh.coe_nonneg.trans_lt hGap).trans_le (hLower _)
    have hDec := Moreau.prox_gradient_additive_decrease hSmooth hLip ht.ne' (hRun (j + 1))
    rw [add_comm _ (f (x (j + 2)) + (h (x (j + 2)) : WithTop ℝ))] at hDec
    rw [← hEval (j + 1), ← hEval j, ← WithTop.coe_add, WithTop.coe_le_coe] at hDec
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg (δ (j + 1))))
      (le_sub_iff_add_le'.mpr hDec)
    exact div_le_div_of_nonneg_right (sub_le_sub_right (hLower _) _) zero_le_two
  have hAnti : Antitone e := antitone_nat_of_succ_le fun j ↦
    sub_nonneg.mp ((mul_nonneg ha.le (sq_nonneg _)).trans (hDrop j))
  -- A finite lower bound for `f` and compactness of the trajectory bound the tail energy.
  obtain ⟨m, hm⟩ := hfBelow
  obtain ⟨u, hu⟩ := hfProper
  obtain ⟨mReal, hmReal⟩ := WithTop.ne_top_iff_exists.mp ((hm (mem_range_self u)).trans_lt hu).ne
  obtain ⟨l, hl⟩ := hBounded.isCompact_closure.bddBelow_image hSmooth.continuous.continuousOn
  have hBelow : BddBelow (range e) := by
    use mReal + l
    rintro _ ⟨j, rfl⟩
    apply WithTop.coe_le_coe.mp
    rw [WithTop.coe_add, hEval j]
    exact add_le_add (hmReal ▸ hm (mem_range_self _))
      (WithTop.coe_le_coe.mpr (hl (mem_image_of_mem _ (subset_closure (mem_range_self _)))))
  let c := ⨅ j, e j
  have hLimit : Tendsto e atTop (𝓝 c) := tendsto_atTop_ciInf hAnti hBelow
  refine ⟨e, c, fun j ↦ (hEval j).symm, hDrop, hAnti, ciInf_le hBelow, hLimit, ?_⟩
  -- Squeeze the squared lengths by the difference of consecutive convergent energies.
  have hDiff : Tendsto (fun j ↦ (e j - e (j + 1)) / a) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, sub_self, zero_div] using
      (hLimit.sub (hLimit.comp (tendsto_add_atTop_nat 1))).div_const a
  have hSquare : Tendsto (fun j ↦ δ (j + 1) ^ 2) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ sq_nonneg _) (fun j ↦ (le_div_iff₀ ha).mpr
      ((mul_comm _ a).trans_le (hDrop j))) hDiff
  apply (tendsto_add_atTop_iff_nat 1).mp
  simpa only [δ, Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] using hSquare.sqrt

include hSmooth hLip hfProper hGap hLower hUpper hRun in
/-- The upper parameter bound gives a uniform relative-error
estimate on the Fréchet residuals of the successor iterates. -/
private lemma Moreau.gradientRunResidual (j : ℕ) :
    let r := t j • (x j - x (j + 1)) - gradient h (x j) + gradient h (x (j + 1))
    r ∈ frechet (fun w ↦ WithBot.some (f w + ↑(h w))) (x (j + 1)) ∧
      ‖r‖ ≤ (tMax + (Lh : ℝ)) * ‖x (j + 1) - x j‖ := by
  -- Replace the current coefficient by its uniform upper bound.
  have ht := (Lh.coe_nonneg.trans_lt hGap).trans_le (hLower j)
  obtain ⟨hMem, hNorm⟩ := Moreau.prox_gradient_frechet_residual ht hfProper
    (hSmooth.differentiable_one (x (j + 1))) hLip (hRun j)
  exact ⟨hMem, hNorm.trans (mul_le_mul_of_nonneg_right
    (add_le_add_left (hUpper j) _) (norm_nonneg _))⟩

include hSmooth hLip hfLsc hGap hLower hUpper hRun in
/-- Along a convergent subsequence of proximal-gradient updates
with vanishing displacements, the objective values converge to the value at the limit. -/
private lemma Moreau.tendstoGradientValues {i : ℕ → ℕ} {p : EuclideanSpace ℝ (Fin d)}
    (hPoint : Tendsto (fun j ↦ x (i j + 1)) atTop (𝓝 p))
    (hStep : Tendsto (fun j ↦ ‖x (i j + 1) - x (i j)‖) atTop (𝓝 0)) :
    Tendsto (fun j ↦ WithBot.some (f (x (i j + 1)) + ↑(h (x (i j + 1))))) atTop
      (𝓝 (WithBot.some (f p + ↑(h p)) : EReal)) := by
  -- The previous iterates approach the same point, hence their proximal centers are bounded.
  have hDisp := tendsto_zero_iff_norm_tendsto_zero.mpr hStep
  have hPrev : Tendsto (fun j ↦ x (i j)) atTop (𝓝 p) := by
    simpa only [sub_zero, sub_sub_cancel] using hPoint.sub hDisp
  obtain ⟨P, hP⟩ := Moreau.exists_norm_le_inv_smul_sub_center (Lh.coe_nonneg.trans_lt hGap)
    (fun j ↦ hLower (i j)) hPrev ((hLip.continuous.tendsto p).comp hPrev)
  have hValue := Moreau.tendsto_value_of_mem_prox_of_bounded_centers (hfLsc p) hPoint
    (fun j ↦ hRun (i j))
    (fun j ↦ ⟨(Lh.coe_nonneg.trans hGap.le).trans (hLower _), hUpper _⟩) hP
  -- Lift the proximal values and the continuous smooth term before taking their sum.
  have hLiftF := (WithBot.continuous_coe.tendsto (f p)).comp hValue
  have hLiftH := (WithBot.continuous_coe.tendsto (h p : WithTop ℝ)).comp
    ((WithTop.continuous_coe.tendsto (h p)).comp ((hSmooth.continuous.tendsto p).comp hPoint))
  have hAdd := EReal.continuousAt_add (p := (WithBot.some (f p), WithBot.some (h p : WithTop ℝ)))
    (.inr WithBot.coe_ne_bot) (.inl WithBot.coe_ne_bot)
  exact hAdd.tendsto.comp (hLiftF.prodMk_nhds hLiftH)

include hSmooth hLip hfProper hfLsc hGap hLower hUpper hRun in
/-- Every cluster point of the successor tail has the limiting
energy and zero in the domain-guarded limiting subdifferential. -/
private lemma Moreau.gradientClusterCritical {e : ℕ → ℝ} {c : ℝ}
    {p : EuclideanSpace ℝ (Fin d)}
    (hEval : ∀ j, f (x (j + 1)) + (h (x (j + 1)) : WithTop ℝ) = (e j : WithTop ℝ))
    (hEnergy : Tendsto e atTop (𝓝 c))
    (hStep : Tendsto (fun j ↦ ‖x (j + 1) - x j‖) atTop (𝓝 0))
    (hCluster : MapClusterPt p atTop (fun j ↦ x (j + 1))) :
    (WithBot.some (f p + ↑(h p)) : EReal) = (c : EReal) ∧
      0 ∈ limitingOnDomain (fun w ↦ f w + ↑(h w)) p := by
  -- Use a single cofinal subsequence for the points, energies, and residuals.
  obtain ⟨i, hi, hPoint⟩ := hCluster.tendsto_subseq
  have hiTop := hi.tendsto_atTop
  have hLocalStep := hStep.comp hiTop
  have hValue := Moreau.tendstoGradientValues hSmooth hLip hfLsc hGap hLower hUpper hRun
    hPoint hLocalStep
  let F (w : EuclideanSpace ℝ (Fin d)) : EReal := WithBot.some (f w + ↑(h w))
  have hAlong j : F (x (i j + 1)) = (e (i j) : EReal) := congrArg WithBot.some (hEval (i j))
  have hValueReal : Tendsto (fun j ↦ F (x (i j + 1))) atTop (𝓝 (c : EReal)) :=
    (EReal.tendsto_coe.mpr (hEnergy.comp hiTop)).congr fun j ↦ (hAlong j).symm
  have hLevel := tendsto_nhds_unique hValue hValueReal
  have hFinite : f p + (h p : WithTop ℝ) < ⊤ :=
    WithBot.coe_lt_coe.mp (hLevel.trans_lt (EReal.coe_lt_top c))
  let r j := t (i j) • (x (i j) - x (i j + 1)) - gradient h (x (i j)) + gradient h (x (i j + 1))
  have hRes j := Moreau.gradientRunResidual hSmooth hLip hfProper hGap hLower hUpper hRun (i j)
  have hUpperLimit : Tendsto (fun j ↦ (tMax + (Lh : ℝ)) * ‖x (i j + 1) - x (i j)‖)
      atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_apply] using tendsto_const_nhds.mul hLocalStep
  have hResLimit : Tendsto r atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero (fun _ ↦ norm_nonneg _) (fun j ↦ (hRes j).2) hUpperLimit)
  -- Close the Fréchet graph with its objective-value coordinate retained.
  exact ⟨hLevel, mem_limitingOnDomain_iff.mpr ⟨hFinite, mem_limiting_iff.mpr
    ⟨_, r, fun j ↦ (hRes j).1, hPoint, hValue, hResLimit⟩⟩⟩

include hSmooth hLip hfProper hfLsc hfBelow hKL hBounded hGap hLower hUpper hRun

/-- A bounded proximal-gradient run for a KL objective has finite length from
`x 1` and converges to a point with zero in the domain-guarded limiting subdifferential. -/
private theorem Moreau.gradientRunFiniteLengthAndCritical :
    Summable (fun k : ℕ ↦ ‖x (k + 2) - x (k + 1)‖) ∧
      ∃ p, Tendsto x atTop (𝓝 p) ∧
        0 ∈ limitingOnDomain (fun y ↦ f y + WithTop.some (h y)) p := by
  obtain ⟨e, c, hEval, hDrop, _, hFloor, hLimit, hStep⟩ :=
    Moreau.gradientRunEnergy hSmooth hLip hfProper hfBelow hBounded hGap hLower hRun
  let w (k : ℕ) := x (k + 1)
  let stepNorm (k : ℕ) := ‖x (k + 1) - x k‖
  let F (y : EuclideanSpace ℝ (Fin d)) : EReal := WithBot.some (f y + WithTop.some (h y))
  let r (k : ℕ) := t k • (x k - w k) - gradient h (x k) + gradient h (w k)
  -- The bounded successor tail has a cluster point with the finite limiting energy.
  have hTail : Bornology.IsBounded (range w) := hBounded.subset
    (range_subset_iff.mpr fun k ↦ mem_range_self (k + 1))
  obtain ⟨p, _, hCluster⟩ := hTail.isCompact_closure.exists_mapClusterPt
    (le_principal_iff.mpr (show ∀ᶠ k in atTop, w k ∈ closure (range w) from
      Eventually.of_forall fun k ↦ subset_closure (mem_range_self k)))
  obtain ⟨i, hi, hPoint⟩ := hCluster.tendsto_subseq
  obtain ⟨hLevel, hCritical⟩ := Moreau.gradientClusterCritical hSmooth hLip hfProper hfLsc
    hGap hLower hUpper hRun hEval hLimit hStep hCluster
  obtain ⟨φ, hAt⟩ := KurdykaLojasiewicz.at_iff_exists.mp (hKL.atPoint ⟨0, hCritical⟩)
  have ha : 0 < (tMin - (Lh : ℝ)) / 2 := half_pos (sub_pos.mpr hGap)
  have hb : 0 ≤ tMax + (Lh : ℝ) :=
    add_nonneg (((Lh.coe_nonneg.trans hGap.le).trans (hLower 0)).trans (hUpper 0)) Lh.coe_nonneg
  have hDist (k : ℕ) : dist (w k) (w (k + 1)) = stepNorm (k + 1) := by
    rw [dist_comm, dist_eq_norm]
  have hRes k := Moreau.gradientRunResidual hSmooth hLip hfProper hGap hLower hUpper hRun k
  -- Constant sequences carry the Fréchet residuals into the limiting subdifferential.
  have hMem (k : ℕ) : r k ∈ limiting F (w k) := mem_limiting_iff.mpr
    ⟨fun _ ↦ w k, fun _ ↦ r k, fun _ ↦ (hRes k).1, tendsto_const_nhds,
      tendsto_const_nhds, tendsto_const_nhds⟩
  have hLift (k : ℕ) : F (w k) = (e k : EReal) := congrArg WithBot.some (hEval k)
  obtain ⟨hLength, hConverges⟩ := KurdykaLojasiewicz.finite_length_of_attentive_cluster
    hi hPoint ha hb (fun k ↦ norm_nonneg _) hDist hStep hLimit hFloor hDrop hLift hLevel
    hMem (fun k ↦ (hRes k).2) hAt
  exact ⟨hLength, p, (tendsto_add_atTop_iff_nat 1).mp hConverges, hCritical⟩

/-- A bounded proximal-gradient run for a proper, lower semicontinuous, bounded-below
penalty `f` and a `C¹` term `h` has summable step lengths starting at `x 1` when
the composite objective is KL and the inverse stepsizes are uniformly bounded above
and uniformly separated from the Lipschitz constant of the gradient of `h`. -/
theorem Moreau.summable_prox_gradient_steps :
    Summable (fun k : ℕ ↦ ‖x (k + 2) - x (k + 1)‖) :=
  (Moreau.gradientRunFiniteLengthAndCritical hSmooth hLip hfProper hfLsc hfBelow hKL
    hBounded hGap hLower hUpper hRun).1

/-- For a proper, lower semicontinuous, bounded-below penalty `f` and a `C¹` term `h`,
a bounded proximal-gradient run converges to a point with zero in the domain-guarded
limiting subdifferential of the KL composite `f + h` if the inverse stepsizes
are uniformly bounded above and uniformly separated from the gradient Lipschitz constant. -/
theorem Moreau.tendsto_prox_gradient_critical :
    ∃ limit, Filter.Tendsto x Filter.atTop (𝓝 limit) ∧
      0 ∈ Subdifferential.limitingOnDomain (fun y ↦ f y + WithTop.some (h y)) limit :=
  (Moreau.gradientRunFiniteLengthAndCritical hSmooth hLip hfProper hfLsc hfBelow hKL
    hBounded hGap hLower hUpper hRun).2

end
