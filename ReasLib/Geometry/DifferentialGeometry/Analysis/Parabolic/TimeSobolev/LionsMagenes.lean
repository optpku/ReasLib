/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Analysis.InnerProductSpace.RegularizedInverse
import ReasLib.MeasureTheory.Function.LpSpace.Nemytskii
import ReasLib.MeasureTheory.Integral.BilinearLimits
import ReasLib.Geometry.DifferentialGeometry.Analysis.Parabolic.TimeSobolev.H1.Map
import ReasLib.Geometry.DifferentialGeometry.Analysis.Parabolic.TimeSobolev.TimeH1Energy
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Topology.UniformSpace.UniformApproximation

/-!
# Energy traces for a Hilbert triple

Consider an injective bounded map J from the strong space X to the pivot space Y.
If u is square integrable in X and J*J u has a square integrable derivative in X,
then J u admits a continuous representative. The energy formula holds between
arbitrary endpoints, including the two ends of the closed time interval.

We regularize J*J by bounded functions of that operator. The regularized curves
satisfy a common energy estimate, so strong L² convergence gives uniform convergence
on the closed interval. No separability or compact embedding is required.
-/

open Set MeasureTheory Filter
open scoped Topology

namespace DifferentialGeometry.Analysis.Parabolic
open TimeSobolev

theorem lions_magenes_intermediate_trace
    {X Y : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (ι : X →L[ℝ] Y) {T : ℝ} (u : timeH1 X T) :
    ContinuousOn (fun t => ι (u.toFun t)) (Set.Icc (0 : ℝ) T) ∧
    ∀ t ∈ Set.Icc (0 : ℝ) T,
      ‖ι (u.toFun t)‖ ≤ ‖ι‖ * ((1 + Real.sqrt T) * ‖u‖) := by
  let _ := (inferInstance : (CompleteSpace X))
  refine ⟨?_, ?_⟩
  · exact ι.continuous.comp_continuousOn u.continuousOn_toFun
  · intro t ht
    have h1 : ‖ι (u.toFun t)‖ ≤ ‖ι‖ * ‖u.toFun t‖ := ι.le_opNorm _
    have h2 : ‖u.toFun t‖ ≤ (1 + Real.sqrt T) * ‖u‖ := u.norm_toFun_le_norm ht
    have hι : 0 ≤ ‖ι‖ := norm_nonneg _
    exact h1.trans (mul_le_mul_of_nonneg_left h2 hι)

namespace TimeSobolev

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] {T : ℝ}

/-- A continuous pivot-space representative with the integrated energy identity. -/
structure IsEnergyTrace (J : X →L[ℝ] Y) (u : timeL2 X T) (w : timeH1 X T) (U : ℝ → Y) : Prop where
  continuousOn : ContinuousOn U (Icc 0 T)
  ae_eq : U =ᵐ[timeMeasure T] fun t => J (u t)
  energy : ∀ a b, a ∈ Icc 0 T → b ∈ Icc 0 T →
    ‖U b‖ ^ 2 - ‖U a‖ ^ 2 = ∫ t in a..b, 2 * inner ℝ (u t) (w.deriv t)

variable {J : X →L[ℝ] Y} {u : timeL2 X T} {w : timeH1 X T} {U : ℝ → Y}

omit [InnerProductSpace ℝ Y] in
/-- Estimate the energy variation on any subinterval by the two global L² norms. -/
theorem norm_sq_sub_le_of_energy {y z : Y} {f g : timeL2 X T} {a b : ℝ}
    (ha : a ∈ Icc 0 T) (hb : b ∈ Icc 0 T)
    (he : ‖z‖ ^ 2 - ‖y‖ ^ 2 = ∫ t in a..b, 2 * inner ℝ (f t) (g t)) :
    |‖z‖ ^ 2 - ‖y‖ ^ 2| ≤ 2 * ‖f‖ * ‖g‖ := by
  rw [he, intervalIntegral.integral_const_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
    mul_assoc]
  exact mul_le_mul_of_nonneg_left (abs_intervalIntegral_inner_le_norm f g ha hb) zero_le_two

theorem IsEnergyTrace.norm_sq_sub_le (h : IsEnergyTrace J u w U) {a b : ℝ}
    (ha : a ∈ Icc 0 T) (hb : b ∈ Icc 0 T) :
    |‖U b‖ ^ 2 - ‖U a‖ ^ 2| ≤ 2 * ‖u‖ * ‖w.deriv‖ :=
  norm_sq_sub_le_of_energy ha hb (h.energy a b ha hb)

omit [InnerProductSpace ℝ Y] in
private theorem uniformCauchySeqOn_of_energy {V : ℕ → ℝ → Y}
    {f g : ℕ → timeL2 X T} {f₀ g₀ : timeL2 X T} {a : ℝ} {v₀ : Y}
    (ha : a ∈ Icc 0 T) (hc : Tendsto (fun n => V n a) atTop (𝓝 v₀))
    (hf : Tendsto f atTop (𝓝 f₀)) (hg : Tendsto g atTop (𝓝 g₀))
    (he : ∀ n m t, t ∈ Icc 0 T →
      ‖V n t - V m t‖ ^ 2 - ‖V n a - V m a‖ ^ 2 =
        ∫ s in a..t, 2 * inner ℝ ((f n - f m) s) ((g n - g m) s)) :
    UniformCauchySeqOn V atTop (Icc 0 T) := by
  have h₁ : Tendsto (@Prod.fst ℕ ℕ) atTop atTop := by
    rw [← prod_atTop_atTop_eq]
    exact tendsto_fst
  have h₂ : Tendsto (@Prod.snd ℕ ℕ) atTop atTop := by
    rw [← prod_atTop_atTop_eq]
    exact tendsto_snd
  have hbound : Tendsto (fun p : ℕ × ℕ =>
      ‖V p.1 a - V p.2 a‖ ^ 2 + 2 * ‖f p.1 - f p.2‖ * ‖g p.1 - g p.2‖) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (((hc.comp h₁).sub (hc.comp h₂)).norm.pow 2).add
        ((((hf.comp h₁).sub (hf.comp h₂)).norm.const_mul 2).mul
          ((hg.comp h₁).sub (hg.comp h₂)).norm)
  rw [Metric.uniformCauchySeqOn_iff]
  intro ε hε
  obtain ⟨⟨i, j⟩, hij⟩ := eventually_atTop.1 (hbound.eventually (gt_mem_nhds (sq_pos_of_pos hε)))
  refine ⟨max i j, fun n hn m hm t ht => ?_⟩
  have hl := hij (n, m) (show i ≤ n ∧ j ≤ m from
    ⟨(le_max_left _ _).trans hn, (le_max_right _ _).trans hm⟩)
  have hs := (le_abs_self _).trans (norm_sq_sub_le_of_energy ha ht (he n m t ht))
  rw [dist_eq_norm]
  exact (sq_lt_sq₀ (norm_nonneg _) hε.le).mp ((sub_le_iff_le_add'.mp hs).trans_lt hl)

variable [CompleteSpace X] [CompleteSpace Y]

/-- Energy identity after regularization by a map commuting with the mass operator. -/
theorem energy_of_commuting_regularization
    (hm : (fun t => J.adjoint (J (u t))) =ᵐ[timeMeasure T] w.toFun)
    {S P : X →L[ℝ] X} (hS : S.comp (J.adjoint.comp J) = P)
    (hP : (J.adjoint.comp J).comp S = P)
    {a b : ℝ} (ha : a ∈ Icc 0 T) (hb : b ∈ Icc 0 T) :
    ‖J (S (w.toFun b))‖ ^ 2 - ‖J (S (w.toFun a))‖ ^ 2 =
      ∫ t in a..b, 2 * inner ℝ (P.compLpL 2 (timeMeasure T) u t)
        (P.compLpL 2 (timeMeasure T) w.deriv t) := by
  let L := J.comp S
  have he := (timeH1.map L w).norm_sq_sub_norm_sq_eq_two_intervalIntegral ha hb
  rw [timeH1.toFun_map _ _ ha, timeH1.toFun_map _ _ hb, timeH1.deriv_map] at he
  refine he.trans (Filter.EventuallyEq.intervalIntegral_eq_of_mem_Icc ?_ ha hb)
  filter_upwards [hm, ae_restrict_mem (μ := volume) measurableSet_Icc,
    L.coeFn_compLpL w.deriv, P.coeFn_compLpL u, P.coeFn_compLpL w.deriv]
    with t ht ht' hL hu hw
  rw [timeH1.toFun_map _ _ ht', hL, hu, hw, ← ht]
  change 2 * inner ℝ (J ((S.comp (J.adjoint.comp J)) (u t))) (J (S (w.deriv t))) = _
  rw [hS, ← J.adjoint_inner_right]
  exact congrArg (fun x => 2 * inner ℝ (P (u t)) x)
    (DFunLike.congr_fun hP (w.deriv t))

/-- The Lions–Magenes trace theorem in the mass-operator formulation. In addition to
the energy identity, the mass relation holds at every point of the closed interval. -/
theorem exists_energyTrace_of_adjoint_timeH1 (hJ : Function.Injective J) (hT : 0 < T)
    (hm : (fun t => J.adjoint (J (u t))) =ᵐ[timeMeasure T] w.toFun) :
    ∃ U, IsEnergyTrace J u w U ∧ ∀ t ∈ Icc 0 T, J.adjoint (U t) = w.toFun t := by
  let A := J.adjoint.comp J
  let S := A.regularizedInverse
  let P : ℕ → X →L[ℝ] X := fun n => 1 - A.scaledResolvent n
  let V : ℕ → ℝ → Y := fun n t => J (S n (w.toFun t))
  let F (v : timeL2 X T) : ℕ → timeL2 X T := fun n => (P n).compLpL 2 (timeMeasure T) v
  have hA : A.IsPositive := J.isPositive_adjoint_comp_self
  have hP : ∀ x, Tendsto (fun n => P n x) atTop (𝓝 x) :=
    hA.tendsto_residual_scaledResolvent (ContinuousLinearMap.denseRange_adjoint_comp_self hJ)
  have hF (v : timeL2 X T) : Tendsto (F v) atTop (𝓝 v) := by
    have hbound : ∀ n x, ‖P n x‖ ≤ 1 * ‖x‖ := by
      intro n x
      rw [one_mul]
      exact hA.norm_residual_scaledResolvent_le n x
    simpa only [ContinuousLinearMap.one_compLpL] using!
      ContinuousLinearMap.tendsto_compLpL_of_bound (B := 1) (by simp) hbound hP v
  have hV (t : ℝ) (ht : J.adjoint (J (u t)) = w.toFun t) :
      Tendsto (fun n => V n t) atTop (𝓝 (J (u t))) := by
    refine (J.continuous.continuousAt.tendsto.comp (hP (u t))).congr fun n => ?_
    simp only [V, Function.comp_apply, ← ht]
    exact congrArg J (DFunLike.congr_fun (hA.regularizedInverse_comp n).symm (u t))
  have : NeZero (timeMeasure T) := ⟨timeMeasure_ne_zero hT⟩
  have hmem : ∀ᵐ t ∂timeMeasure T, t ∈ Icc 0 T :=
    ae_restrict_mem (μ := volume) measurableSet_Icc
  obtain ⟨a, ha, hma⟩ := (hmem.and hm).exists
  have hC : UniformCauchySeqOn V atTop (Icc 0 T) := by
    refine uniformCauchySeqOn_of_energy ha (hV a hma) (hF u) (hF w.deriv) ?_
    intro n m t ht
    have hS₁ : (S n - S m).comp A = P n - P m := by
      rw [ContinuousLinearMap.sub_comp, hA.regularizedInverse_comp, hA.regularizedInverse_comp]
    have hS₂ : A.comp (S n - S m) = P n - P m := by
      rw [ContinuousLinearMap.comp_sub, hA.comp_regularizedInverse, hA.comp_regularizedInverse]
    simpa only [sub_apply, map_sub, ContinuousLinearMap.sub_compLpL] using!
      energy_of_commuting_regularization hm hS₁ hS₂ ha ht
  let U (t : ℝ) := limUnder atTop (fun n => V n t)
  have hlim : TendstoUniformlyOn V U atTop (Icc 0 T) :=
    hC.tendstoUniformlyOn_of_tendsto fun _ ht =>
      tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete (hC.cauchySeq ht))
  refine ⟨U, ⟨?_, ?_, ?_⟩, ?_⟩
  · exact hlim.continuousOn (Eventually.of_forall fun n =>
      J.continuous.comp_continuousOn ((S n).continuous.comp_continuousOn
        w.continuousOn_toFun)).frequently
  · filter_upwards [hm] with t ht
    exact (hV t ht).limUnder_eq
  · intro b c hb hc
    have hleft := (((hlim.tendsto_at hc).norm.pow 2).sub ((hlim.tendsto_at hb).norm.pow 2))
    have hν : volume.restrict (uIoc b c) ≤ timeMeasure T :=
      Measure.restrict_mono (uIoc_subset_uIcc.trans (uIcc_subset_Icc hb hc)) le_rfl
    have hright := (((hF u).tendstoInLp).intervalIntegral_inner
      (hF w.deriv).tendstoInLp hν).const_mul 2
    rw [intervalIntegral.integral_const_mul]
    refine tendsto_nhds_unique hleft (hright.congr fun n => ?_)
    rw [← intervalIntegral.integral_const_mul]
    exact (energy_of_commuting_regularization hm (hA.regularizedInverse_comp n)
      (hA.comp_regularizedInverse n) hb hc).symm
  · intro t ht
    refine tendsto_nhds_unique (J.adjoint.continuous.continuousAt.tendsto.comp
      (hlim.tendsto_at ht)) ((hP (w.toFun t)).congr fun n => ?_)
    exact DFunLike.congr_fun (hA.comp_regularizedInverse n).symm (w.toFun t)

omit [CompleteSpace X] [CompleteSpace Y] in
/-- On a nonpositive time interval, a constant realizes any prescribed initial value. -/
theorem isEnergyTrace_const_of_nonpos (hT : T ≤ 0) (z : Y) :
    IsEnergyTrace J u w (fun _ => z) := by
  refine ⟨continuousOn_const, ?_, ?_⟩
  · simp only [timeMeasure_eq_zero_of_nonpos hT, ae_zero]
    exact Filter.mem_bot
  · rintro b c ⟨hb, hb'⟩ ⟨hc, hc'⟩
    have : b = c := by linarith
    simp [this]

section Triple

variable {Z E : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- For a scale X → Y → Z, it suffices to realize the duality of X and Z by
two isometric changes of coordinates. The continuous representative takes
values in the intermediate space Y. -/
theorem exists_intermediate_trace
    (J : X →L[ℝ] Y) (K : Y →L[ℝ] Z) (A : X ≃ₗᵢ[ℝ] E) (B : Z ≃ₗᵢ[ℝ] E)
    (hJ : Function.Injective J)
    (hdual : ∀ x y, inner ℝ (J x) y = inner ℝ (A x) (B (K y)))
    (hT : 0 < T) {v : timeH1 Z T}
    (hlink : (fun t => K (J (u t))) =ᵐ[timeMeasure T] v.toFun) :
    ∃ U : ℝ → Y, ContinuousOn U (Icc 0 T) ∧ (U =ᵐ[timeMeasure T] fun t => J (u t)) ∧
      (∀ t ∈ Icc 0 T, K (U t) = v.toFun t) ∧
      ∀ a b, a ∈ Icc 0 T → b ∈ Icc 0 T →
        ‖U b‖ ^ 2 - ‖U a‖ ^ 2 = ∫ t in a..b, 2 * inner ℝ (A (u t)) (B (v.deriv t)) := by
  let D := B.trans A.symm
  have hd (x z) : inner ℝ x (D z) = inner ℝ (A x) (B z) := by
    rw [← A.inner_map_map x (D z)]
    simp only [D, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.apply_symm_apply]
  have hJ' (y : Y) : J.adjoint y = D (K y) := by
    apply ext_inner_right ℝ
    intro x
    rw [J.adjoint_inner_left, real_inner_comm, real_inner_comm x (D (K y)), hdual, hd]
  let L := D.toContinuousLinearEquiv.toContinuousLinearMap
  have hm : (fun t => J.adjoint (J (u t))) =ᵐ[timeMeasure T] (timeH1.map L v).toFun := by
    filter_upwards [hlink, ae_restrict_mem (μ := volume) measurableSet_Icc] with t ht ht'
    rw [hJ', ht, timeH1.toFun_map _ _ ht']
    rfl
  obtain ⟨U, hU, hpoint⟩ := exists_energyTrace_of_adjoint_timeH1 hJ hT hm
  refine ⟨U, hU.continuousOn, hU.ae_eq, ?_, ?_⟩
  · intro t ht
    apply D.injective
    rw [← hJ', hpoint t ht, timeH1.toFun_map _ _ ht]
    rfl
  · intro a b ha hb
    refine (hU.energy a b ha hb).trans
      (Filter.EventuallyEq.intervalIntegral_eq_of_mem_Icc ?_ ha hb)
    filter_upwards [L.coeFn_compLpL v.deriv] with t ht
    rw [timeH1.deriv_map, ht]
    exact congrArg (fun r : ℝ => 2 * r) (hd (u t) (v.deriv t))

end Triple

end TimeSobolev
end DifferentialGeometry.Analysis.Parabolic
