/- Source recovery for the fixed Optlib Differential/Lemmas statements.
Original headers are frozen in lemmas-plan.json. Scalar-explicit inner products
and WithLp.toLp/fst/snd record the target-version representation transport.
These adapters are test certificates, not public API or parallel instances.
-/
import ReasLib.Topology.MetricSpace.Continuity
import ReasLib.Analysis.Calculus.FDeriv.Estimates
import ReasLib.Analysis.Calculus.Gradient.Estimates
import ReasLib.Analysis.Calculus.Gradient.Quadratic
import ReasLib.Analysis.Calculus.Gradient.ContDiff
import ReasLib.Analysis.Calculus.Gradient.MeanValue
import ReasLib.Analysis.Calculus.Gradient.Add
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Analysis.Normed.Lp.ProdLp
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

noncomputable section
namespace OptlibRecovery.Lemmas
set_option linter.unusedVariables false
open Set InnerProductSpace Topology Filter

section continuous
variable {E : Type*} [NormedAddCommGroup E] {f : E → ℝ} {x y x' : E}

-- OPTLIB-0608
lemma bounded_lowersemicontinuous_to_epi_closed (f : E → ℝ) (hc : LowerSemicontinuousOn f univ)
    (underboundf : ∃ b : ℝ, ∀ x : E, b ≤ f x) :
    IsClosed {p : (E × ℝ) | f p.1 ≤ p.2} := by
  exact (lowerSemicontinuousOn_univ_iff.mp hc).isClosed_epigraph

-- OPTLIB-0609
theorem ContinuousAt_Convergence (h : ContinuousAt f x) : ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ),
    ∀ (x' : E), ‖x - x'‖ ≤ δ → ‖f x' - f x‖ ≤ ε := by
  simpa only [dist_eq_norm, norm_sub_rev] using
    (_root_.Metric.continuousAt_iff_forall_closedBall.mp h)

-- OPTLIB-0610
theorem Convergence_ContinuousAt (h: ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ (x' : E),
    ‖x - x'‖ ≤ δ → ‖f x' - f x‖ ≤ ε) :
  ContinuousAt f x := by
  apply _root_.Metric.continuousAt_iff_forall_closedBall.mpr
  simpa only [dist_eq_norm, norm_sub_rev] using h

-- OPTLIB-0611
theorem ContinuousAt_iff_Convergence: ContinuousAt f x ↔ ∀ ε > (0 : ℝ),
    ∃ δ > (0 : ℝ), ∀ (x' : E), ‖x - x'‖ ≤ δ → ‖f x' - f x‖ ≤ ε := by
  simpa only [dist_eq_norm, norm_sub_rev] using
    (_root_.Metric.continuousAt_iff_forall_closedBall (f := f) (x := x))

-- OPTLIB-0612
lemma continuous (h : ContinuousAt f x) : ∀ ε > 0, ∃ δ > 0, ∀ (y : E), ‖y - x‖ < δ
    → ‖f y - f x‖ < ε := by
  simpa only [dist_eq_norm] using (Metric.continuousAt_iff.mp h)

-- OPTLIB-0613
lemma continuous_positive_neighborhood (h : ContinuousAt f x) (hx : f x > 0) :
    ∃ ε > (0 : ℝ), ∀ (y : E), ‖y - x‖ < ε → f y > 0 := by
  obtain ⟨δ, hδ, hpos⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (h.eventually_const_lt hx)
  refine ⟨δ, hδ, fun y hy ↦ hpos ?_⟩
  simpa only [Metric.mem_closedBall, dist_eq_norm] using hy.le

-- OPTLIB-0614
lemma continuous_positive_direction [NormedSpace ℝ E] (h : ContinuousAt f x) (hx : f x > 0) (v : E) :
    ∃ ε > (0 : ℝ), ∀ t ∈ Icc 0 ε, f (x + t • v) > 0 := by
  have hp : Tendsto (fun t : ℝ ↦ x + t • v) (𝓝 0) (𝓝 x) := by
    have hpath : Continuous (fun t : ℝ ↦ x + t • v) := by fun_prop
    simpa only [zero_smul, add_zero] using hpath.tendsto (0 : ℝ)
  obtain ⟨δ, hδ, hpos⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (hp.eventually (h.eventually_const_lt hx))
  refine ⟨δ, hδ, fun t ht ↦ hpos ?_⟩
  simpa [Metric.mem_closedBall, Real.dist_eq, abs_of_nonneg ht.1] using ht.2

end continuous
section derivative
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {f : E → ℝ} {l a : ℝ} {f' : E → (E →L[ℝ] ℝ)}
variable {f'' : E → E →L[ℝ] E →L[ℝ] ℝ} {x : E}

-- OPTLIB-0615
theorem deriv_function_comp_segment (x y : E) (h₁ : ∀ x₁ : E, HasFDerivAt f (f' x₁) x₁) :
    ∀ t₀ : ℝ , HasDerivAt (fun t : ℝ ↦ f (x + t • (y - x)))
    ((fun t : ℝ ↦ (f' (x + t • (y - x)) (y - x))) t₀) t₀ := by
  intro t₀
  simpa only [Function.comp_def, id_eq, one_smul] using
    (h₁ (x + t₀ • (y - x))).comp_hasDerivAt t₀
      (((hasDerivAt_id t₀).smul_const (y - x)).const_add x)

-- OPTLIB-0616
theorem HasFDeriv_Convergence (h: HasFDerivAt f (f' x) x) :
  ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ (x' : E), ‖x - x'‖ ≤ δ
    → ‖f x' - f x - (f' x) (x' - x)‖ ≤ ε * ‖x - x'‖ := by
  exact _root_.hasFDerivAt_iff_forall_norm_sub_le.mp h

-- OPTLIB-0617
theorem Convergence_HasFDeriv (h : ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ (x' : E),
    ‖x - x'‖ ≤ δ → ‖f x' - f x - (f' x) (x' - x)‖ ≤ ε * ‖x - x'‖) :
      HasFDerivAt f (f' x) x := by
  exact _root_.hasFDerivAt_iff_forall_norm_sub_le.mpr h

-- OPTLIB-0618
theorem HasFDeriv_iff_Convergence_Point {f'x : (E →L[ℝ] ℝ)}:
  HasFDerivAt f (f'x) x ↔ ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ (x' : E),
     ‖x - x'‖ ≤ δ → ‖f x' - f x - (f'x) (x' - x)‖ ≤ ε * ‖x - x'‖ := by
  exact _root_.hasFDerivAt_iff_forall_norm_sub_le

-- OPTLIB-0619
theorem HasFDeriv_iff_Convergence :
  HasFDerivAt f (f' x) x ↔ ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ (x' : E),
     ‖x - x'‖ ≤ δ → ‖f x' - f x - (f' x) (x' - x)‖ ≤ ε * ‖x - x'‖ := by
  exact _root_.hasFDerivAt_iff_forall_norm_sub_le

end derivative
section gradient
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {x p y : E} {f : E → ℝ} {f' : E → E} {s : Set E}

-- OPTLIB-0620
theorem HasGradient_Convergence (h : HasGradientAt f (f' x) x) :
    ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ x' : E, ‖x - x'‖ ≤ δ
    → ‖f x' - f x - inner ℝ (f' x) (x' - x)‖ ≤ ε * ‖x - x'‖ := by
  exact _root_.hasGradientAt_iff_forall_norm_sub_le.mp h

-- OPTLIB-0621
theorem Convergence_HasGradient (h : ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ x' : E,
    ‖x - x'‖ ≤ δ → ‖f x' - f x - inner ℝ (f' x) (x' - x)‖ ≤ ε * ‖x - x'‖) :
    HasGradientAt f (f' x) x := by
  exact _root_.hasGradientAt_iff_forall_norm_sub_le.mpr h

-- OPTLIB-0622
theorem HasGradient_iff_Convergence_Point {f'x : E}:
      HasGradientAt f f'x x ↔ ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ x' : E,
     ‖x - x'‖ ≤ δ → ‖f x' - f x - inner ℝ (f'x) (x' - x)‖ ≤ ε * ‖x - x'‖ := by
  exact _root_.hasGradientAt_iff_forall_norm_sub_le

-- OPTLIB-0623
theorem HasGradient_iff_Convergence :
      HasGradientAt f (f' x) x ↔ ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ x' : E,
      ‖x - x'‖ ≤ δ → ‖f x' - f x - inner ℝ (f' x) (x' - x)‖ ≤ ε * ‖x - x'‖ := by
  exact _root_.hasGradientAt_iff_forall_norm_sub_le

-- OPTLIB-0624
lemma gradient_norm_sq_eq_two_self (x : E) :
    HasGradientAt (fun x ↦ ‖x‖ ^ 2) ((2 : ℝ) • x) x := by
  simpa using (_root_.hasGradientAt_const_mul_norm_sub_sq (1 : ℝ) (0 : E) x)

-- OPTLIB-0625
lemma gradient_of_inner_const (x : E) (a : E):
    HasGradientAt (fun x ↦ (inner ℝ a x : ℝ)) a x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  exact (toDual ℝ E a).hasFDerivAt

-- OPTLIB-0626
lemma gradient_of_const_mul_norm (l : ℝ) (z : E) :
    HasGradientAt (fun (x : E) => l / 2 * ‖x‖ ^ 2) (l • z) z := by
  simpa only [sub_zero, (show (2 : ℝ) * (l / 2) = l by ring)] using
    (_root_.hasGradientAt_const_mul_norm_sub_sq (l / 2) (0 : E) z)

-- OPTLIB-0627
lemma gradient_of_sq : ∀ u : E, HasGradientAt (fun u ↦ ‖u - x‖ ^ 2 / 2) (u - x) u := by
  intro u
  simpa [div_eq_mul_inv, mul_comm] using
    (_root_.hasGradientAt_const_mul_norm_sub_sq (1 / 2 : ℝ) x u)

-- OPTLIB-0628
lemma sub_normsquare_gradient (hf : ∀ x ∈ s, HasGradientAt f (f' x) x) (m : ℝ):
    ∀ x ∈ s, HasGradientAt (fun x ↦ f x - m / 2 * ‖x‖ ^ 2) (f' x - m • x) x := by
  intro x hx
  have hq : HasGradientAt (fun y : E ↦ m / 2 * ‖y‖ ^ 2) (m • x) x := by
    simpa only [sub_zero, (show (2 : ℝ) * (m / 2) = m by ring)] using
      (_root_.hasGradientAt_const_mul_norm_sub_sq (m / 2) (0 : E) x)
  exact _root_.HasGradientAt.sub (hf x hx) hq

-- OPTLIB-0629
lemma gradient_continuous_of_contdiffat {x : E} (f : E → ℝ)
    (h : ContDiffAt ℝ 1 f x) : ContinuousAt (fun x ↦ gradient f x) x := by
  exact h.continuousAt_gradient (by norm_num)

-- OPTLIB-0630
lemma gradient_continuous_of_contdiffon {x : E} {ε : ℝ} (f : E → ℝ)
    (he : ε > 0) (hf : ContDiffOn ℝ 1 f (Metric.ball x ε)) :
    ContinuousAt (fun x ↦ gradient f x) x := by
  exact (hf.contDiffAt (Metric.ball_mem_nhds x he)).continuousAt_gradient (by norm_num)

end gradient
section expansion
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {x p y : E} {f : E → ℝ} {f' : E → E} {s : Set E}

-- OPTLIB-0631
lemma expansion (hf : ∀ x : E, HasGradientAt f (f' x) x) (x p : E) :
    ∃ t : ℝ, t > 0 ∧ t < 1 ∧ f (x + p) = f x + inner ℝ (f' (x + t • p)) p := by
  obtain ⟨t, ht, heq⟩ := _root_.exists_hasGradientAt_eq_sub_on_segment x p (fun t _ ↦ hf _)
  exact ⟨t, ht.1, ht.2, by linarith⟩

-- OPTLIB-0632
lemma general_expansion (x p : E) (hf : ∀ y ∈ Metric.closedBall x ‖p‖, HasGradientAt f (f' y) y) :
    ∃ t : ℝ, t > 0 ∧ t < 1 ∧ f (x + p) = f x + inner ℝ (f' (x + t • p)) p := by
  have hsegment : ∀ t ∈ Icc (0 : ℝ) 1, HasGradientAt f (f' (x + t • p)) (x + t • p) := by
    intro t ht
    apply hf
    simp only [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left,
      norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact mul_le_of_le_one_left (norm_nonneg p) ht.2
  obtain ⟨t, ht, heq⟩ := _root_.exists_hasGradientAt_eq_sub_on_segment x p hsegment
  exact ⟨t, ht.1, ht.2, by linarith⟩

-- OPTLIB-0633
theorem lagrange (hs : Convex ℝ s) (hf : ∀ x ∈ s, HasGradientAt f (f' x) x) :
    ∀ x ∈ s, ∀ y ∈ s, ∃ c : ℝ, c ∈ Set.Ioo 0 1 ∧
    inner ℝ (f' (x + c • (y - x))) (y - x) = f y - f x := by
  intro x hx y hy
  have hsegment : ∀ t ∈ Icc (0 : ℝ) 1,
      HasGradientAt f (f' (x + t • (y - x))) (x + t • (y - x)) := by
    intro t ht
    exact hf _ (hs.add_smul_sub_mem hx hy ht)
  have hpoint : x + (y - x) = y := by abel
  simpa only [hpoint] using
    (_root_.exists_hasGradientAt_eq_sub_on_segment x (y - x) hsegment)

end expansion
section ProdLp
variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
variable {x : E} {y : F} {z : WithLp 2 (E × F)}

-- OPTLIB-0634
lemma fst_norm_le_prod_L2 (z : WithLp 2 (E × F)) : ‖z.fst‖ ≤ ‖z‖ := by
  exact WithLp.norm_fst_le (p := 2) (α := E) (β := F) z

-- OPTLIB-0635
lemma snd_norm_le_prod_L2 (z : WithLp 2 (E × F)) : ‖z.snd‖ ≤ ‖z‖ := by
  exact WithLp.norm_snd_le (p := 2) (α := E) (β := F) z

-- OPTLIB-0636
lemma prod_norm_le_block_sum_L2 (z : WithLp 2 (E × F)) : ‖z‖ ≤ ‖z.fst‖ + ‖z.snd‖ := by
  have hz : z = WithLp.toLp 2 (z.fst, (0 : F)) + WithLp.toLp 2 ((0 : E), z.snd) := by
    apply WithLp.ofLp_injective 2
    simp
    rfl
  calc
    ‖z‖ = ‖WithLp.toLp 2 (z.fst, (0 : F)) + WithLp.toLp 2 ((0 : E), z.snd)‖ := congrArg norm hz
    _ ≤ ‖WithLp.toLp 2 (z.fst, (0 : F))‖ + ‖WithLp.toLp 2 ((0 : E), z.snd)‖ := norm_add_le _ _
    _ = ‖z.fst‖ + ‖z.snd‖ := by rw [WithLp.norm_toLp_fst, WithLp.norm_toLp_snd]

-- OPTLIB-0637
lemma norm_prod_right_zero (x : E) :
    @norm (WithLp 2 (E × F)) _ (WithLp.toLp 2 (x, (0 : F))) = ‖x‖ := by
  exact WithLp.norm_toLp_fst 2 E F x

-- OPTLIB-0638
lemma norm_prod_left_zero (y : F):
    @norm (WithLp 2 (E × F)) _ (WithLp.toLp 2 ((0 : E), y)) = ‖y‖ := by
  exact WithLp.norm_toLp_snd 2 E F y

end ProdLp
section ProdLp_diff
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [NormedAddCommGroup F] [InnerProductSpace ℝ F]
variable {x : E} {y : F} {z : WithLp 2 (E × F)}

-- OPTLIB-0639
@[reducible] def instNormedSpaceProdL2 : NormedSpace ℝ (WithLp 2 (E × F)) := by
  exact WithLp.instProdNormedSpace 2 ℝ E F

-- OPTLIB-0640
def instIsBoundedLinearMapL2equiv :
    IsBoundedLinearMap ℝ (WithLp.toLp 2 : E × F → WithLp 2 (E × F)) := by
  simpa only [WithLp.prodContinuousLinearEquiv_symm_apply] using
    (WithLp.prodContinuousLinearEquiv 2 ℝ E F).symm.toContinuousLinearMap.isBoundedLinearMap

end ProdLp_diff
end OptlibRecovery.Lemmas
