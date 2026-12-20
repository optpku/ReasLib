/-
Integration reference: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, ReasBook, Yifan Bai, Wanli Ma, Zichen Wang
-/

module

public import ReasLib.Analysis.InnerProductSpace.EuclideanSpace.CoordinateSplit
public import ReasLib.MeasureTheory.Measure.EuclideanDomain
public import Mathlib.MeasureTheory.Integral.DivergenceTheorem
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Euclidean divergence

Compactly supported continuously differentiable fields have compactly supported
divergence with zero whole-space integral. Coordinate splitting decomposes the diagonal derivative sum.
-/

public section

noncomputable section

open EuclideanSpace
open VariationalRegularization (domainMeasure domainMeasure_def)
open scoped ENNReal

namespace MeasureTheory

/-- Each coordinate summand in the raw divergence of
a `C¹` field is continuous. -/
private lemma rawDivergenceSummandContinuous
    {d : ℕ}
    {φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hφ_cont : ContDiff ℝ 1 φ)
    (i : Fin d) :
    Continuous
      (fun x ↦
        (fderiv ℝ φ x (EuclideanSpace.single i (1 : ℝ))) i) := by
  have hderiv :
      Continuous
        (fun x : EuclideanSpace ℝ (Fin d) ↦
          fderiv ℝ φ x (PiLp.single 2 i (1 : ℝ))) := by
    have happly :
        Continuous
          (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
            (fderiv ℝ φ p.1) p.2) :=
      hφ_cont.continuous_fderiv_apply (by norm_num)
    -- Freeze the basis direction before projecting to a scalar coordinate.
    have hfreeze :
        Continuous
          (fun x : EuclideanSpace ℝ (Fin d) ↦
            (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
              (fderiv ℝ φ p.1) p.2)
              (x, WithLp.toLp 2 (Pi.single i (1 : ℝ)))) :=
      happly.comp (continuous_id.prodMk continuous_const)
    simpa [PiLp.toLp_single] using hfreeze
  have happly :
      Continuous (fun y : EuclideanSpace ℝ (Fin d) ↦ y.ofLp i) :=
    PiLp.continuous_apply (p := 2) (β := fun _ : Fin d => ℝ) i
  have hcoord :
      Continuous
        (fun x : EuclideanSpace ℝ (Fin d) ↦
          (fun y : EuclideanSpace ℝ (Fin d) ↦ y.ofLp i)
            (fderiv ℝ φ x (PiLp.single 2 i (1 : ℝ)))) :=
    happly.comp hderiv
  simpa using hcoord

/-- Each coordinate summand in the raw divergence of
a compactly supported `C¹` field has compact support. -/
private lemma rawDivergenceSummandHasCompactSupport
    {d : ℕ}
    {φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hφ_compact : HasCompactSupport φ)
    (i : Fin d) :
    HasCompactSupport
      (fun x ↦
        (fderiv ℝ φ x (EuclideanSpace.single i (1 : ℝ))) i) := by
  have hderiv :
      HasCompactSupport
        (fun x : EuclideanSpace ℝ (Fin d) ↦
          fderiv ℝ φ x (PiLp.single 2 i (1 : ℝ))) := by
    simpa using
      (hφ_compact.fderiv_apply ℝ (WithLp.toLp 2 (Pi.single i (1 : ℝ))))
  -- Push compact support through the coordinate projection.
  have hcoord :
      HasCompactSupport
        (fun x : EuclideanSpace ℝ (Fin d) ↦
          (fun y : EuclideanSpace ℝ (Fin d) ↦ y.ofLp i)
            (fderiv ℝ φ x (PiLp.single 2 i (1 : ℝ)))) :=
    hderiv.comp_left (g := fun y : EuclideanSpace ℝ (Fin d) ↦ y.ofLp i) rfl
  simpa using hcoord

/-- The raw divergence of a `C¹` field is continuous. -/
lemma rawDivergenceContinuous
    {d : ℕ}
    {φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hφ_cont : ContDiff ℝ 1 φ) :
    Continuous
      (fun x : EuclideanSpace ℝ (Fin d) ↦
        ∑ i : Fin d, (fderiv ℝ φ x (EuclideanSpace.single i (1 : ℝ))) i) := by
  -- Sum the coordinate continuity lemmas in the divergence spelling.
  exact continuous_finsetSum Finset.univ fun i _ ↦
    rawDivergenceSummandContinuous hφ_cont i

/-- The raw divergence of a compactly supported `C¹`
field has compact support. -/
lemma rawDivergenceHasCompactSupport
    {d : ℕ}
    {φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hφ_compact : HasCompactSupport φ) :
    HasCompactSupport
      (fun x : EuclideanSpace ℝ (Fin d) ↦
        ∑ i : Fin d, (fderiv ℝ φ x (EuclideanSpace.single i (1 : ℝ))) i) := by
  let ψ : Fin d → EuclideanSpace ℝ (Fin d) → ℝ := fun i x ↦
    (fderiv ℝ φ x (EuclideanSpace.single i (1 : ℝ))) i
  have hψ : ∀ i ∈ Finset.univ, HasCompactSupport (ψ i) := by
    intro i _
    simpa [ψ] using rawDivergenceSummandHasCompactSupport hφ_compact i
  have hsum :
      (∑ i : Fin d, ψ i) =
        fun x : EuclideanSpace ℝ (Fin d) ↦
          ∑ i : Fin d, (fderiv ℝ φ x (EuclideanSpace.single i (1 : ℝ))) i := by
    funext x
    simp [ψ]
  -- Sum the coordinate support lemmas before returning to the raw divergence formula.
  rw [← hsum]
  exact HasCompactSupport.finset_sum (s := Finset.univ) hψ

/-- The raw divergence of a compactly supported `C¹`
field is integrable against the domain measure. -/
lemma rawDivergenceIntegrable
    {d : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    {φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hφ_cont : ContDiff ℝ 1 φ)
    (hφ_compact : HasCompactSupport φ) :
    MeasureTheory.Integrable
      (fun x : EuclideanSpace ℝ (Fin d) ↦
        ∑ i : Fin d, (fderiv ℝ φ x (EuclideanSpace.single i (1 : ℝ))) i)
      (domainMeasure Ω) := by
  let divφ : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦
    ∑ i : Fin d, (fderiv ℝ φ x (EuclideanSpace.single i (1 : ℝ))) i
  have hdiv_cont : Continuous divφ := by
    -- Continuity comes from the `C¹` regularity of the field.
    simpa [divφ] using rawDivergenceContinuous hφ_cont
  have hdiv_compact : HasCompactSupport divφ := by
    -- Compact support is inherited from the original field through the derivative.
    simpa [divφ] using rawDivergenceHasCompactSupport hφ_compact
  have hdiv_on :
      MeasureTheory.IntegrableOn divφ (tsupport divφ) (domainMeasure Ω) := by
    have htsupport_meas : MeasurableSet (tsupport divφ) := (isClosed_tsupport divφ).measurableSet
    have htsupport_ne_top : (domainMeasure Ω) (tsupport divφ) ≠ ⊤ := by
      rw [domainMeasure_def, EuclideanSpace.euclideanHausdorffMeasure_eq_volume,
        MeasureTheory.Measure.restrict_apply htsupport_meas]
      exact MeasureTheory.measure_ne_top_of_subset Set.inter_subset_left <|
        (hdiv_compact.isCompact.measure_lt_top
          (μ := (MeasureTheory.volume :
            MeasureTheory.Measure (EuclideanSpace ℝ (Fin d))))).ne
    -- A continuous function is integrable on its compact topological support once the restricted
    -- Euclidean measure is known to be finite there.
    exact
      hdiv_cont.continuousOn.integrableOn_of_subset_isCompact
        hdiv_compact.isCompact htsupport_meas subset_rfl htsupport_ne_top
  exact
    (MeasureTheory.integrableOn_iff_integrable_of_support_subset
      (subset_tsupport divφ)).mp hdiv_on

/-- The raw divergence of a field vanishes away from the
topological support of that field. -/
lemma rawDivergence_eq_zero_of_notMem_tsupport
    {d : ℕ}
    {φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∉ tsupport φ) :
    (∑ i : Fin d, (fderiv ℝ φ x (EuclideanSpace.single i (1 : ℝ))) i) = 0 := by
  -- Each coordinate derivative vanishes once the field is locally zero.
  simp [fderiv_of_notMem_tsupport (𝕜 := ℝ) hx]

/-- A compactly supported ambient `C¹` field on
Euclidean space has zero total raw divergence against volume. -/
lemma compactlySupported_divergence_eq_zero_volume
    {n : ℕ}
    (φ : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)))
    (hφ_cont : ContDiff ℝ 1 φ)
    (hφ_compact : HasCompactSupport φ) :
    ∫ x,
        (∑ i : Fin (n + 1), fderiv ℝ φ x (EuclideanSpace.single i (1 : ℝ)) i)
        ∂(MeasureTheory.volume) = 0 := by
  let divφ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun x ↦
    ∑ i : Fin (n + 1), fderiv ℝ φ x (EuclideanSpace.single i (1 : ℝ)) i
  have hdiv_cont : Continuous divφ := by
    -- The raw divergence stays continuous because `φ` is `C¹`.
    simpa [divφ] using rawDivergenceContinuous hφ_cont
  have hdiv_support_subset : Function.support divφ ⊆ tsupport φ := by
    -- Outside the topological support of `φ`, every divergence summand vanishes.
    intro x hx
    by_contra hxφ
    exact hx <| by
      simpa [divφ] using rawDivergence_eq_zero_of_notMem_tsupport (φ := φ) hxφ
  have hdiv_tsupport_subset_tsupport : tsupport divφ ⊆ tsupport φ := by
    -- Passing from support to topological support is safe because `tsupport φ` is closed.
    simpa [tsupport] using closure_minimal hdiv_support_subset (isClosed_tsupport φ)
  obtain ⟨R₀, htsupport_ball₀⟩ :=
    hφ_compact.isCompact.isBounded.subset_ball (0 : EuclideanSpace ℝ (Fin (n + 1)))
  let R : ℝ := max R₀ 1
  have hR_pos : 0 < R := by
    -- Enlarge the bounding radius to a strictly positive one so the comparison cube has interior.
    dsimp [R]
    positivity
  have htsupport_ball :
      tsupport φ ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) R := by
    -- The compact support sits in a slightly larger open ball.
    intro x hx
    exact Metric.ball_subset_ball (le_max_left _ _) (htsupport_ball₀ hx)
  let eL : EuclideanSpace ℝ (Fin (n + 1)) ≃L[ℝ] (Fin (n + 1) → ℝ) :=
    PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (n + 1) => ℝ)
  let a : Fin (n + 1) → ℝ := fun _ ↦ -R
  let b : Fin (n + 1) → ℝ := fun _ ↦ R
  have hab : a ≤ b := fun i ↦ by
    dsimp [a, b]
    linarith
  have hball_subset_box (x : EuclideanSpace ℝ (Fin (n + 1)))
      (hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) R) :
      eL x ∈ Set.Icc a b := by
    have hcoord (i : Fin (n + 1)) : |x i| < R := by
      calc
        |x i| = ‖x i‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖x‖ := PiLp.norm_apply_le x i
        _ < R := by simpa [Metric.mem_ball, dist_zero_right] using hx
    exact ⟨fun i ↦ (abs_lt.mp (hcoord i)).1.le, fun i ↦ (abs_lt.mp (hcoord i)).2.le⟩
  have hdiv_zero_outsideBox : ∀ x ∉ Set.Icc a b, divφ (eL.symm x) = 0 := by
    intro x hx
    apply image_eq_zero_of_notMem_tsupport
    intro hxdiv
    apply hx
    simpa only [ContinuousLinearEquiv.apply_symm_apply] using
      hball_subset_box (eL.symm x) (htsupport_ball (hdiv_tsupport_subset_tsupport hxdiv))
  let coord (i : Fin (n + 1)) (x : Fin (n + 1) → ℝ) : ℝ := φ (eL.symm x) i
  let coordDeriv (i : Fin (n + 1)) (x : Fin (n + 1) → ℝ) :
      (Fin (n + 1) → ℝ) →L[ℝ] ℝ :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).comp (fderiv ℝ φ (eL.symm x))).comp
      eL.symm.toContinuousLinearMap
  have htrace (x : Fin (n + 1) → ℝ) :
      (∑ i : Fin (n + 1), coordDeriv i x (Pi.single i 1)) = divφ (eL.symm x) := by
    simp [divφ, coordDeriv, eL, PiLp.toLp_single]
  have hbox_integral :
      ∫ x in Set.Icc a b, divφ (eL.symm x) ∂MeasureTheory.volume = 0 := by
    have hcube :
        ∫ x in Set.Icc a b, divφ (eL.symm x) ∂MeasureTheory.volume =
          ∑ i : Fin (n + 1),
            ((∫ x in Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
                coord i (i.insertNth (b i) x) ∂MeasureTheory.volume) -
              ∫ x in Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
                coord i (i.insertNth (a i) x) ∂MeasureTheory.volume) := by
      simp_rw [← htrace]
      refine MeasureTheory.integral_divergence_of_hasFDerivAt_off_countable'
        a b hab coord coordDeriv ∅ Set.countable_empty ?_ ?_ ?_
      · intro i
        exact ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
          (hφ_cont.continuous.comp eL.symm.continuous)).continuousOn
      · intro x _ i
        exact (((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp (eL.symm x)
          ((hφ_cont.differentiable_one (eL.symm x)).hasFDerivAt)).comp x
            eL.symm.toContinuousLinearMap.hasFDerivAt)
      · simp_rw [htrace]
        exact (hdiv_cont.comp eL.symm.continuous).continuousOn.integrableOn_compact isCompact_Icc
    have hfront_zero :
        ∀ i : Fin (n + 1),
          ∫ x in Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
            coord i (i.insertNth (b i) x) ∂MeasureTheory.volume = 0 := by
      intro i
      refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero ?_
      intro x hx
      have hy_norm :
          R ≤ ‖eL.symm <| i.insertNth (b i) x‖ := by
        calc
          R = ‖(eL.symm <| i.insertNth (b i) x) i‖ := by
            rw [Real.norm_eq_abs]
            simpa [abs_of_nonneg hR_pos.le, eL, b]
          _ ≤ ‖eL.symm <| i.insertNth (b i) x‖ := PiLp.norm_apply_le _ i
      have hy_not_mem : eL.symm (i.insertNth (b i) x) ∉ tsupport φ := by
        intro hy_mem
        have hy_ball : eL.symm (i.insertNth (b i) x) ∈
            Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) R :=
          htsupport_ball hy_mem
        exact (not_lt_of_ge hy_norm) <| by
          simpa [Metric.mem_ball, dist_zero_right] using hy_ball
      -- The field vanishes on every front face because the whole support lies strictly inside the cube.
      simpa [coord] using
        congrArg (fun z : EuclideanSpace ℝ (Fin (n + 1)) => z i)
          (image_eq_zero_of_notMem_tsupport hy_not_mem)
    have hback_zero :
        ∀ i : Fin (n + 1),
          ∫ x in Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
            coord i (i.insertNth (a i) x) ∂MeasureTheory.volume = 0 := by
      intro i
      refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero ?_
      intro x hx
      have hy_norm :
          R ≤ ‖eL.symm <| i.insertNth (a i) x‖ := by
        calc
          R = ‖(eL.symm <| i.insertNth (a i) x) i‖ := by
            rw [Real.norm_eq_abs]
            simpa [abs_of_nonneg hR_pos.le, eL, a]
          _ ≤ ‖eL.symm <| i.insertNth (a i) x‖ := PiLp.norm_apply_le _ i
      have hy_not_mem : eL.symm (i.insertNth (a i) x) ∉ tsupport φ := by
        intro hy_mem
        have hy_ball : eL.symm (i.insertNth (a i) x) ∈
            Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) R :=
          htsupport_ball hy_mem
        exact (not_lt_of_ge hy_norm) <| by
          simpa [Metric.mem_ball, dist_zero_right] using hy_ball
      -- The same support argument kills every back-face contribution.
      simpa [coord] using
        congrArg (fun z : EuclideanSpace ℝ (Fin (n + 1)) => z i)
          (image_eq_zero_of_notMem_tsupport hy_not_mem)
    calc
      ∫ x in Set.Icc a b, divφ (eL.symm x) ∂(MeasureTheory.volume)
        = ∑ i : Fin (n + 1),
            ((∫ x in Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
                coord i (i.insertNth (b i) x) ∂MeasureTheory.volume) -
              ∫ x in Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
                coord i (i.insertNth (a i) x) ∂MeasureTheory.volume) := hcube
      _ = 0 := by
        refine Finset.sum_eq_zero ?_
        intro i hi
        simp [hfront_zero i, hback_zero i]
  have hvol : MeasurePreserving eL MeasureTheory.volume MeasureTheory.volume :=
    PiLp.volume_preserving_ofLp (Fin (n + 1))
  calc
    ∫ x, divφ x ∂MeasureTheory.volume =
        ∫ x, divφ (eL.symm x) ∂MeasureTheory.volume := by
      simpa only [ContinuousLinearEquiv.symm_apply_apply] using
        hvol.integral_comp eL.toHomeomorph.measurableEmbedding (fun x ↦ divφ (eL.symm x))
    _ = ∫ x in Set.Icc a b, divφ (eL.symm x) ∂MeasureTheory.volume :=
      (MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero hdiv_zero_outsideBox).symm
    _ = 0 := hbox_integral

/-- For a differentiable product field, the diagonal derivative sum after coordinate
insertion splits into horizontal and vertical derivatives. -/
lemma divergence_insertCoordinateMap
    {n : ℕ} (i : Fin (n + 1))
    (F : EuclideanSpace ℝ (Fin n) × ℝ → EuclideanSpace ℝ (Fin n) × ℝ)
    (q : EuclideanSpace ℝ (Fin n) × ℝ) (hF : DifferentiableAt ℝ F q) :
    (∑ j : Fin (n + 1),
      fderiv ℝ (fun p ↦ insertCoordinateMap i (F p)) q
        (removeCoordinateMap i (EuclideanSpace.single j 1)) j) =
      (∑ j : Fin n, (fderiv ℝ F q (EuclideanSpace.single j 1, 0)).1 j) +
        (fderiv ℝ F q (0, 1)).2 := by
  have hfd := ((insertCoordinateMap i).hasFDerivAt.comp q hF.hasFDerivAt).fderiv
  change fderiv ℝ (fun p ↦ insertCoordinateMap i (F p)) q = _ at hfd
  rw [hfd, Fin.sum_univ_succAbove _ i]
  simp only [ContinuousLinearMap.comp_apply, removeCoordinateMap_single_self,
    removeCoordinateMap_single_succAbove, insertCoordinateMap_apply_self,
    insertCoordinateMap_apply_succAbove]
  exact add_comm _ _

/-- The diagonal sum of an ambient continuous linear map decomposes into horizontal
and vertical diagonal sums in split coordinates. -/
lemma sum_removeCoordinateMap_trace
    {n : ℕ} (i : Fin (n + 1))
    (A : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))) :
    (∑ j : Fin n, (removeCoordinateMap i
      (A (insertCoordinateMap i (EuclideanSpace.single j 1, 0)))).1 j) +
        (removeCoordinateMap i (A (insertCoordinateMap i (0, 1)))).2 =
      ∑ j : Fin (n + 1), A (EuclideanSpace.single j 1) j := by
  rw [Fin.sum_univ_succAbove _ i]
  simp only [insertCoordinateMap_zero_eq_single, insertCoordinateMap_single_zero_eq_single_succAbove,
    removeCoordinateMap_apply_self, removeCoordinateMap_apply_succAbove]
  exact add_comm _ _

end MeasureTheory
