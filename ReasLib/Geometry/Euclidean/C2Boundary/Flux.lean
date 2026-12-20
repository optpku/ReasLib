/-
Integration reference: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, ReasBook, Yifan Bai, Wanli Ma, Zichen Wang
-/

module

public import ReasLib.Geometry.Euclidean.C2Boundary.Graph
public import ReasLib.MeasureTheory.Integral.EuclideanDivergence.Coordinate
public import ReasLib.Analysis.Calculus.GraphFlattening
public import ReasLib.MeasureTheory.Integral.ProductDivergence
public import Mathlib.Analysis.Convex.Measure
public import Mathlib.Geometry.Manifold.SmoothApprox
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Outward flux across regular boundaries

The divergence integral of a compactly supported continuously differentiable field
over the sublevel set equals its outward normal flux across the frontier.
-/

public section

noncomputable section

open MeasureTheory EuclideanSpace
open scoped ENNReal

namespace VariationalRegularization

namespace HasC2BoundaryIn

/-- If a compactly supported ambient `C¹` field lives
in an open set whose closure stays inside `interior E`, then its divergence
integral over `E` vanishes. -/
private lemma compactlySupportedInInterior_divergence_eq_zero
    {n : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    {E : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (h_boundary : HasC2BoundaryIn Ω E)
    {W : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hW_open : IsOpen W)
    (hW_subset : W ⊆ (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (hW_closure : closure W ⊆ interior E)
    (φ : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)))
    (hφ_cont : ContDiff ℝ 1 φ)
    (hφ_compact : HasCompactSupport φ)
    (hφ_subsetW : tsupport φ ⊆ W) :
    ∫ x in E,
        (∑ i : Fin (n + 1), fderiv ℝ φ x (EuclideanSpace.single i (1 : ℝ)) i)
        ∂(domainMeasure Ω) = 0 := by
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
  have hdiv_tsupport_subsetΩ : tsupport divφ ⊆ (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) := by
    -- The divergence still lives inside the ambient open domain.
    exact hdiv_tsupport_subset_tsupport.trans (hφ_subsetW.trans hW_subset)
  have hdiv_tsupport_subsetInterior :
      tsupport divφ ⊆ interior E := by
    -- The closure hypothesis on `W` pushes the whole divergence support into `interior E`.
    exact hdiv_tsupport_subset_tsupport.trans <| hφ_subsetW.trans <| subset_closure.trans hW_closure
  have hdiv_zero_outsideE : ∀ x ∉ E, divφ x = 0 := by
    -- Once the support is contained in `interior E`, the integrand vanishes on `Eᶜ`.
    intro x hxE
    exact image_eq_zero_of_notMem_tsupport <| fun hxdiv ↦
      hxE (interior_subset (hdiv_tsupport_subsetInterior hxdiv))
  have hdiv_zero_outsideΩ :
      ∀ x ∉ (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))), divφ x = 0 := by
    -- The same support localization shows that restricting to `Ω` does not change the integral.
    intro x hxΩ
    exact image_eq_zero_of_notMem_tsupport <| fun hxdiv ↦ hxΩ (hdiv_tsupport_subsetΩ hxdiv)
  rw [domainMeasure_def, EuclideanSpace.euclideanHausdorffMeasure_eq_volume]
  calc
    ∫ x in E, divφ x ∂((MeasureTheory.volume : MeasureTheory.Measure
        (EuclideanSpace ℝ (Fin (n + 1)))).restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))
      =
        ∫ x, divφ x ∂((MeasureTheory.volume : MeasureTheory.Measure
          (EuclideanSpace ℝ (Fin (n + 1)))).restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))) := by
            exact MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero hdiv_zero_outsideE
    _ =
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))), divφ x ∂(MeasureTheory.volume) := by
            rfl
    _ = ∫ x, divφ x ∂(MeasureTheory.volume) := by
            exact MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero hdiv_zero_outsideΩ
    _ = 0 := by
            simpa [divφ] using compactlySupported_divergence_eq_zero_volume φ hφ_cont hφ_compact

/-- A chart sign chosen from `{1, -1}` has square `1`. -/
private lemma signedChartSign_sq_eq_one
    {σ : ℝ}
    (hσ_cases : σ = 1 ∨ σ = -1) :
    σ * σ = 1 := by
  -- The chart orientation sign is always one of the two unit values.
  rcases hσ_cases with hσ | hσ <;> simp [hσ]

/-- A chart sign chosen from `{1, -1}` is nonzero. -/
private lemma signedChartSign_ne_zero
    {σ : ℝ}
    (hσ_cases : σ = 1 ∨ σ = -1) :
    σ ≠ 0 := by
  -- The sign normalization excludes the degenerate case needed by later cancellation steps.
  rcases hσ_cases with hσ | hσ <;> simp [hσ]

/-- The signed graph shear used in one chart is injective. -/
private lemma insertCoordinateMap_graphShear_injective
    {n : ℕ}
    (i : Fin (n + 1))
    {σ : ℝ}
    (hσ_cases : σ = 1 ∨ σ = -1)
    (ψ : EuclideanSpace ℝ (Fin n) → ℝ) :
    Function.Injective
      (fun q : EuclideanSpace ℝ (Fin n) × ℝ ↦
        insertCoordinateMap i (q.1, ψ q.1 + σ * q.2)) := by
  intro q r hqr
  have hpairs :
      (q.1, ψ q.1 + σ * q.2) = (r.1, ψ r.1 + σ * r.2) := by
    -- Remove the distinguished coordinate to compare the two chart coordinates directly.
    simpa [removeCoordinateMap_insertCoordinateMap] using
      congrArg (removeCoordinateMap i) hqr
  exact GraphFlattening.chart_injective hσ_cases ψ hpairs

/-- If a compactly supported `C¹` field stays away from
`frontier E`, then its divergence integral over `E` vanishes. -/
theorem offFrontierDivergence_eq_zero
    {n : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    {E : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (h_boundary : HasC2BoundaryIn Ω E)
    (φ : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)))
    (hφ_cont : ContDiff ℝ 1 φ)
    (hφ_compact : HasCompactSupport φ)
    (hφ_subset : tsupport φ ⊆ (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (hφ_frontier_disjoint : tsupport φ ∩ frontier E = ∅) :
    ∫ x in E,
        (∑ i : Fin (n + 1), fderiv ℝ φ x (EuclideanSpace.single i (1 : ℝ)) i)
        ∂(domainMeasure Ω) = 0 := by
  let K : Set (EuclideanSpace ℝ (Fin (n + 1))) := closure (E ∩ tsupport φ)
  have hK_compact : IsCompact K := by
    -- The compact support of `φ` controls the closure of the interior core we localize around.
    exact hφ_compact.isCompact.closure_of_subset Set.inter_subset_right
  have hK_subsetInterior : K ⊆ interior E := by
    -- Frontier-disjoint support forces the `E`-part of the support into the interior.
    simpa [K] using
      h_boundary.closureInterTsupportSubsetInteriorOfFrontierDisjoint
        (φ := φ) hφ_frontier_disjoint
  obtain ⟨U, hU_open, hKU, hU_closure⟩ :=
    normal_exists_closure_subset hK_compact.isClosed isOpen_interior hK_subsetInterior
  obtain ⟨L, hL_compact, hKL, hLU⟩ :=
    exists_compact_between hK_compact hU_open hKU
  obtain ⟨χ, hχ_smooth, hχ_compact, hχ_subsetU, hχ_one, _hχ_range⟩ :=
    SmoothCutoff.exists_compact_contDiff_one_on (Ω := ⟨U, hU_open⟩) hL_compact hLU
  have hχ_cont : ContDiff ℝ 1 χ := hχ_smooth.of_le (by simp)
  let φNear : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) := χ • φ
  let φFar : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) :=
    (fun x ↦ 1 - χ x) • φ
  have hsplit : ∀ x, φ x = φFar x + φNear x := by
    -- Split `φ` into the interior-localized piece and the complementary remainder.
    intro x
    simp [φFar, φNear, sub_eq_add_neg, add_smul]
  have hφNear_cont : ContDiff ℝ 1 φNear := by
    -- Multiplying by the smooth cutoff keeps the localized field `C¹`.
    simpa [φNear] using hχ_cont.smul hφ_cont
  have hφFar_cont : ContDiff ℝ 1 φFar := by
    -- The complementary field is also `C¹`.
    simpa [φFar] using (contDiff_const.sub hχ_cont).smul hφ_cont
  have hφNear_compact : HasCompactSupport φNear := by
    -- The cutoff support controls the near field.
    simpa [φNear] using hχ_compact.smul_right (f' := φ)
  have hφFar_compact : HasCompactSupport φFar := by
    -- Compact support of `φ` controls the far field.
    simpa [φFar] using hφ_compact.smul_left (f := fun x ↦ 1 - χ x)
  have hφNear_subsetU : tsupport φNear ⊆ U := by
    -- The localized field lives where the cutoff itself lives.
    exact (tsupport_smul_subset_left χ φ).trans hχ_subsetU
  have hU_subsetΩ : U ⊆ (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) := by
    -- The separating neighborhood still sits inside `Ω` because its closure stays in `interior E`.
    intro x hx
    exact h_boundary.subset (interior_subset (hU_closure (subset_closure hx)))
  have hφFar_notMem_tsupport : ∀ x ∈ E, x ∉ tsupport φFar := by
    -- The thicker cutoff makes the far piece vanish on a neighborhood of every point of `E`.
    intro x hxE
    by_cases hxφ : x ∈ tsupport φ
    · have hxK : x ∈ K := subset_closure ⟨hxE, hxφ⟩
      have hxL : x ∈ interior L := hKL hxK
      rw [notMem_tsupport_iff_eventuallyEq]
      filter_upwards [isOpen_interior.mem_nhds hxL] with y hy
      have hχy : χ y = 1 := hχ_one (interior_subset hy)
      simp [φFar, hχy]
    · rw [notMem_tsupport_iff_eventuallyEq] at hxφ
      rw [notMem_tsupport_iff_eventuallyEq]
      filter_upwards [hxφ] with y hy
      simp [φFar, hy]
  have hφ_diff : Differentiable ℝ φ := hφ_cont.differentiable_one
  have hφNear_diff : Differentiable ℝ φNear := hφNear_cont.differentiable_one
  have hφFar_diff : Differentiable ℝ φFar := hφFar_cont.differentiable_one
  have hdiv_split :
      ∀ x,
        (∑ i : Fin (n + 1), fderiv ℝ φ x (EuclideanSpace.single i (1 : ℝ)) i) =
          (∑ i : Fin (n + 1), fderiv ℝ φFar x (EuclideanSpace.single i (1 : ℝ)) i) +
            (∑ i : Fin (n + 1), fderiv ℝ φNear x (EuclideanSpace.single i (1 : ℝ)) i) := by
    intro x
    have hfd :
        fderiv ℝ φ x = fderiv ℝ φFar x + fderiv ℝ φNear x := by
      rw [show φ = fun y ↦ φFar y + φNear y by
            funext y
            exact hsplit y]
      exact fderiv_add (hφFar_diff x) (hφNear_diff x)
    -- Rewrite the divergence through linearity of the Fréchet derivative.
    simpa [Finset.sum_add_distrib] using
      congrArg
        (fun A : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ]
            EuclideanSpace ℝ (Fin (n + 1)) ↦
          ∑ i : Fin (n + 1), A (EuclideanSpace.single i (1 : ℝ)) i)
        hfd
  have hdivFar_integrable :
      MeasureTheory.Integrable
        (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦
          ∑ i : Fin (n + 1), fderiv ℝ φFar x (EuclideanSpace.single i (1 : ℝ)) i)
        (domainMeasure Ω) := by
    -- The far divergence remains integrable because the field is `C¹` with compact support.
    exact rawDivergenceIntegrable hφFar_cont hφFar_compact
  have hdivNear_integrable :
      MeasureTheory.Integrable
        (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦
          ∑ i : Fin (n + 1), fderiv ℝ φNear x (EuclideanSpace.single i (1 : ℝ)) i)
        (domainMeasure Ω) := by
    -- The same compact-support integrability applies to the localized divergence.
    exact rawDivergenceIntegrable hφNear_cont hφNear_compact
  have hdivFar_restrict :
      MeasureTheory.Integrable
        (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦
          ∑ i : Fin (n + 1), fderiv ℝ φFar x (EuclideanSpace.single i (1 : ℝ)) i)
        ((domainMeasure Ω).restrict E) :=
    hdivFar_integrable.restrict
  have hdivNear_restrict :
      MeasureTheory.Integrable
        (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦
          ∑ i : Fin (n + 1), fderiv ℝ φNear x (EuclideanSpace.single i (1 : ℝ)) i)
        ((domainMeasure Ω).restrict E) :=
    hdivNear_integrable.restrict
  have hdivFar_zero_on_E :
      ∀ x ∈ E,
        (∑ i : Fin (n + 1), fderiv ℝ φFar x (EuclideanSpace.single i (1 : ℝ)) i) = 0 := by
    intro x hxE
    exact rawDivergence_eq_zero_of_notMem_tsupport (hφFar_notMem_tsupport x hxE)
  have hE_null : MeasureTheory.NullMeasurableSet E (domainMeasure Ω) := by
    have hdef_ae :
        MeasureTheory.AEStronglyMeasurable
          h_boundary.boundary.definingFunction (domainMeasure Ω) := by
      simpa [domainMeasure_def, EuclideanSpace.euclideanHausdorffMeasure_eq_volume] using
        h_boundary.boundary.contDiffOn_definingFunction.continuousOn.aestronglyMeasurable
          (μ := (MeasureTheory.MeasureSpace.volume :
            MeasureTheory.Measure (EuclideanSpace ℝ (Fin (n + 1)))))
          Ω.2.measurableSet
    -- The defining-function sublevel description makes `E` null-measurable for the restricted domain measure.
    rw [h_boundary.boundary.interior_eq_nonpos]
    exact Ω.2.measurableSet.nullMeasurableSet.inter
      (hdef_ae.nullMeasurableSet_le MeasureTheory.aestronglyMeasurable_const)
  calc
    ∫ x in E,
        (∑ i : Fin (n + 1), fderiv ℝ φ x (EuclideanSpace.single i (1 : ℝ)) i)
        ∂(domainMeasure Ω)
      =
        ∫ x in E,
          ((∑ i : Fin (n + 1), fderiv ℝ φFar x (EuclideanSpace.single i (1 : ℝ)) i) +
            ∑ i : Fin (n + 1), fderiv ℝ φNear x (EuclideanSpace.single i (1 : ℝ)) i)
          ∂(domainMeasure Ω) := by
            refine MeasureTheory.integral_congr_ae ?_
            filter_upwards with x
            exact hdiv_split x
    _ =
        (∫ x in E,
          (∑ i : Fin (n + 1), fderiv ℝ φFar x (EuclideanSpace.single i (1 : ℝ)) i)
          ∂(domainMeasure Ω)) +
        ∫ x in E,
          (∑ i : Fin (n + 1), fderiv ℝ φNear x (EuclideanSpace.single i (1 : ℝ)) i)
          ∂(domainMeasure Ω) := by
            rw [MeasureTheory.integral_add hdivFar_restrict hdivNear_restrict]
    _ =
        0 +
        ∫ x in E,
          (∑ i : Fin (n + 1), fderiv ℝ φNear x (EuclideanSpace.single i (1 : ℝ)) i)
          ∂(domainMeasure Ω) := by
            congr 1
            have hzero_ae :
                ∀ᵐ x ∂((domainMeasure Ω).restrict E),
                  (∑ i : Fin (n + 1), fderiv ℝ φFar x (EuclideanSpace.single i (1 : ℝ)) i) = 0 := by
              filter_upwards [MeasureTheory.ae_restrict_mem₀ hE_null] with x hx
              exact hdivFar_zero_on_E x hx
            rw [show (∫ x in E,
                (∑ i : Fin (n + 1), fderiv ℝ φFar x (EuclideanSpace.single i (1 : ℝ)) i)
                ∂(domainMeasure Ω)) =
                ∫ x,
                  (∑ i : Fin (n + 1), fderiv ℝ φFar x (EuclideanSpace.single i (1 : ℝ)) i)
                  ∂((domainMeasure Ω).restrict E) by
                rfl]
            exact MeasureTheory.integral_eq_zero_of_ae hzero_ae
    _ =
        ∫ x in E,
          (∑ i : Fin (n + 1), fderiv ℝ φNear x (EuclideanSpace.single i (1 : ℝ)) i)
          ∂(domainMeasure Ω) := by
            simp
    _ = 0 := by
            refine compactlySupportedInInterior_divergence_eq_zero h_boundary hU_open hU_subsetΩ ?_
              φNear hφNear_cont hφNear_compact hφNear_subsetU
            exact hU_closure

/-- A finite chart-box cover of the compact frontier-support
core can be shrunk to open pieces with compact closures, and each closure admits a
subordinate `C¹` cutoff supported in the same chart box. -/
private lemma finiteCoordinateBoxShrunkCutoffs
    {n : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    {E : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (h_boundary : HasC2BoundaryIn Ω E)
    {U : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hU_open : IsOpen U)
    (hU_subset : U ⊆ (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (hU_grad : ∀ x ∈ U, gradient h_boundary.boundary.definingFunction x ≠ 0)
    (φ : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)))
    (hφ_cont : ContDiff ℝ 1 φ)
    (hφ_compact : HasCompactSupport φ)
    (hφ_subsetU : tsupport φ ⊆ U)
    (K : Set (EuclideanSpace ℝ (Fin (n + 1))))
    (hK_def : K = frontier E ∩ tsupport φ)
    (hK_compact : IsCompact K)
    (hK_subset : K ⊆ frontier E)
    {i : K → Fin (n + 1)}
    {σ : K → ℝ}
    {C : K → Set (EuclideanSpace ℝ (Fin n))}
    {T : K → Set ℝ}
    {ψ : K → EuclideanSpace ℝ (Fin n) → ℝ}
    (hσ_cases : ∀ x : K, σ x = 1 ∨ σ x = -1)
    (hC_compact : ∀ x : K, IsCompact (C x))
    (hC_convex : ∀ x : K, Convex ℝ (C x))
    (hT_compact : ∀ x : K, IsCompact (T x))
    (hT_convex : ∀ x : K, Convex ℝ (T x))
    (hψ_cont : ∀ x : K, ContDiffOn ℝ 1 (ψ x) (C x))
    (hψ_memT : ∀ x : K, ∀ z ∈ C x, ψ x z ∈ T x)
    (hxBox : ∀ x : K,
      removeCoordinateMap (i x) (x : EuclideanSpace ℝ (Fin (n + 1))) ∈
        interior (C x ×ˢ T x))
    (hbox_subset : ∀ x : K,
      insertCoordinateMap (i x) '' (C x ×ˢ T x) ⊆
        (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (hzero_graph : ∀ x : K,
      ∀ p ∈ C x ×ˢ T x,
        h_boundary.boundary.definingFunction (insertCoordinateMap (i x) p) = 0 ↔
          ψ x p.1 = p.2)
    (hsign : ∀ x : K,
      ∀ p ∈ C x ×ˢ T x,
        0 < σ x * gradient h_boundary.boundary.definingFunction
          (insertCoordinateMap (i x) p) (i x))
    {t : Finset K}
    (ht_cover : K ⊆ ⋃ x ∈ t,
      insertCoordinateMap (i x) '' interior (C x ×ˢ T x)) :
    ∃ V : {x : K // x ∈ t} → Set (EuclideanSpace ℝ (Fin (n + 1))),
      (∀ a, IsOpen (V a)) ∧
      K ⊆ ⋃ a, V a ∧
      (∀ a, IsCompact (closure (V a))) ∧
      (∀ a, closure (V a) ⊆ insertCoordinateMap (i a.1) '' interior (C a.1 ×ˢ T a.1)) ∧
      ∃ χ : {x : K // x ∈ t} → EuclideanSpace ℝ (Fin (n + 1)) → ℝ,
        (∀ a, ContDiff ℝ 1 (χ a)) ∧
        (∀ a, HasCompactSupport (χ a)) ∧
        (∀ a, tsupport (χ a) ⊆ insertCoordinateMap (i a.1) '' interior (C a.1 ×ˢ T a.1)) ∧
        (∀ a, Set.EqOn (χ a) 1 (closure (V a))) ∧
        (∀ a y, χ a y ∈ Set.Icc (0 : ℝ) 1) := by
  let W : {x : K // x ∈ t} → Set (EuclideanSpace ℝ (Fin (n + 1))) := fun a ↦
    insertCoordinateMap (i a.1) '' interior (C a.1 ×ˢ T a.1)
  have hW_open : ∀ a, IsOpen (W a) := by
    intro a
    obtain ⟨e, he⟩ := insertCoordinateMap_isInvertible (i a.1)
    have he_fun :
        ∀ p : EuclideanSpace ℝ (Fin n) × ℝ,
          e p = insertCoordinateMap (i a.1) p := by
      intro p
      simpa using congrArg
        (fun m : EuclideanSpace ℝ (Fin n) × ℝ →L[ℝ]
            EuclideanSpace ℝ (Fin (n + 1)) ↦
          m p) he
    have himage :
        insertCoordinateMap (i a.1) '' interior (C a.1 ×ˢ T a.1) =
          e '' interior (C a.1 ×ˢ T a.1) := by
      ext y
      constructor
      · rintro ⟨p, hp, rfl⟩
        exact ⟨p, hp, by simpa using he_fun p⟩
      · rintro ⟨p, hp, rfl⟩
        exact ⟨p, hp, by simpa using (he_fun p).symm⟩
    rw [show W a = e '' interior (C a.1 ×ˢ T a.1) by simpa [W] using himage]
    -- The fixed-coordinate chart is linear, so it preserves openness of the product box.
    exact e.isOpenMap _ isOpen_interior
  have hW_cover : K ⊆ ⋃ a : {x : K // x ∈ t}, W a := by
    intro y hy
    rcases Set.mem_iUnion₂.mp (ht_cover hy) with ⟨x, hxt, hyx⟩
    exact Set.mem_iUnion.mpr ⟨⟨x, hxt⟩, by simpa [W] using hyx⟩
  have hW_pointFinite :
      ∀ y ∈ K, {a : {x : K // x ∈ t} | y ∈ W a}.Finite := by
    intro y hy
    exact Set.toFinite _
  obtain ⟨V, hV_cover, hV_open, hV_closure_subset, hV_compact⟩ :=
    exists_subset_iUnion_closure_subset_t2space
      (s := K) hK_compact hW_open hW_pointFinite hW_cover
  choose χ hχ_cont hχ_compact hχ_subset hχ_one hχ_range using
    fun a ↦
      (SmoothCutoff.exists_compact_contDiff_one_on
        (Ω := ⟨W a, hW_open a⟩) (hV_compact a) (hV_closure_subset a)).imp fun χ hχ ↦
          And.intro (show ContDiff ℝ 1 χ from hχ.1.of_le (by simp)) hχ.2
  refine ⟨V, hV_open, hV_cover, hV_compact, hV_closure_subset, χ,
    hχ_cont, hχ_compact, hχ_subset, hχ_one, hχ_range⟩

/-- If a finite family of cutoffs is identically `1` on the
closures of a shrunk cover, then the product of the complementary cutoffs vanishes on a
neighborhood of each covered point. -/
private lemma finiteCoordinateCutoffProduct_eventuallyEq_zero
    {d : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))}
    {t : Finset K}
    {V : {x : K // x ∈ t} → Set (EuclideanSpace ℝ (Fin d))}
    {χ : {x : K // x ∈ t} → EuclideanSpace ℝ (Fin d) → ℝ}
    (hV_open : ∀ a, IsOpen (V a))
    (hV_cover : K ⊆ ⋃ a, V a)
    (hχ_one : ∀ a, Set.EqOn (χ a) 1 (closure (V a)))
    {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ K) :
    (fun y ↦ t.attach.prod (fun a ↦ (1 - χ a y))) =ᶠ[nhds x] 0 := by
  rcases Set.mem_iUnion.mp (hV_cover hx) with ⟨a, hxa⟩
  filter_upwards [(hV_open a).mem_nhds hxa] with y hy
  have hχ_eq_one : χ a y = 1 := hχ_one a (subset_closure hy)
  calc
    t.attach.prod (fun b ↦ (1 - χ b y))
      = (1 - χ a y) * (t.attach.erase a).prod (fun b ↦ (1 - χ b y)) := by
          symm
          exact Finset.mul_prod_erase (t.attach) (fun b ↦ 1 - χ b y)
            (by simpa using Finset.mem_attach a)
    _ = 0 := by simp [hχ_eq_one]

/-- Adding one more cutoff factor splits the near-field
coefficient into the previous remainder plus the new localized chart piece. -/
private lemma one_sub_cutoffProduct_insert
    {α ι : Type*}
    [DecidableEq ι]
    {χ : ι → α → ℝ}
    {a : ι}
    {s : Finset ι}
    (ha : a ∉ s)
    (y : α) :
    1 - (insert a s).prod (fun b ↦ (1 - χ b y)) =
      (1 - s.prod (fun b ↦ (1 - χ b y))) + χ a y * s.prod (fun b ↦ (1 - χ b y)) := by
  -- Expand the inserted product once and collect the new cutoff contribution.
  rw [Finset.prod_insert ha]
  ring

/-- The new cutoff-weighted induction piece stays `C¹`,
compactly supported, and inside the chart box indexed by `a`. -/
private lemma cutoffWeightedField_chartSupport
    {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {t : Finset K}
    {i : K → Fin (n + 1)}
    {C : K → Set (EuclideanSpace ℝ (Fin n))}
    {T : K → Set ℝ}
    {χ : {x : K // x ∈ t} → EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    {φ : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    (hχ_cont : ∀ a, ContDiff ℝ 1 (χ a))
    (hχ_compact : ∀ a, HasCompactSupport (χ a))
    (hχ_subset :
      ∀ a,
        tsupport (χ a) ⊆
          insertCoordinateMap (i a.1) '' interior (C a.1 ×ˢ T a.1))
    (hφ_cont : ContDiff ℝ 1 φ)
    (a : {x : K // x ∈ t})
    (s : Finset {x : K // x ∈ t}) :
    ContDiff ℝ 1 (fun y ↦ (χ a y * s.prod (fun b ↦ (1 - χ b y))) • φ y) ∧
      HasCompactSupport (fun y ↦ (χ a y * s.prod (fun b ↦ (1 - χ b y))) • φ y) ∧
      tsupport (fun y ↦ (χ a y * s.prod (fun b ↦ (1 - χ b y))) • φ y) ⊆
        insertCoordinateMap (i a.1) '' interior (C a.1 ×ˢ T a.1) := by
  let ρs : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun y ↦
    s.prod (fun b ↦ (1 - χ b y))
  let ψas : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) := fun y ↦
    (χ a y * ρs y) • φ y
  have hρs_cont : ContDiff ℝ 1 ρs := by
    -- The finite product of the complementary cutoffs is still `C¹`.
    simpa [ρs] using
      (contDiff_prod (t := s) (f := fun b y ↦ 1 - χ b y) fun b hb ↦
        contDiff_const.sub (hχ_cont b))
  have hcoeff_cont : ContDiff ℝ 1 (fun y ↦ χ a y * ρs y) := by
    -- Multiplying by the old remainder does not lose regularity.
    simpa [ρs] using (hχ_cont a).mul hρs_cont
  have hcoeff_compact : HasCompactSupport (fun y ↦ χ a y * ρs y) := by
    -- The new coefficient is still supported where the cutoff `χ a` is supported.
    exact (hχ_compact a).mul_right
  refine ⟨?_, ?_, ?_⟩
  · -- Multiply the ambient field by the scalar coefficient in one step.
    change ContDiff ℝ 1 (((fun y ↦ χ a y * s.prod (fun b ↦ (1 - χ b y))) ) • φ)
    simpa [ρs] using hcoeff_cont.smul hφ_cont
  · -- Compact support of the coefficient propagates to the weighted vector field.
    change HasCompactSupport (((fun y ↦ χ a y * s.prod (fun b ↦ (1 - χ b y))) ) • φ)
    simpa [ρs] using hcoeff_compact.smul_right (f' := φ)
  · -- The weighted field cannot leave the chart box already controlling `χ a`.
    exact (tsupport_smul_subset_left (fun y ↦ χ a y * ρs y) φ).trans <|
      (tsupport_mul_subset_left : tsupport (fun y ↦ χ a y * ρs y) ⊆ tsupport (χ a)).trans
        (hχ_subset a)

/-- After pulling a compact support back through one
fixed-coordinate chart and flattening the graph by `(z, τ) ↦ (z, σ * (τ - ψ z))`,
the resulting compact set lies in the interior of a centered product box whose
vertical interval crosses `0`. -/
private lemma flattenedSupport_hasHalfBox
    {n : ℕ}
    (i : Fin (n + 1))
    {σ : ℝ}
    {C : Set (EuclideanSpace ℝ (Fin n))}
    {T : Set ℝ}
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    {φ : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    (hψ_cont : ContDiffOn ℝ 1 ψ C)
    (hφ_compact : HasCompactSupport φ)
    (hφ_subset :
      tsupport φ ⊆ insertCoordinateMap i '' interior (C ×ˢ T)) :
    ∃ R : ℝ, 0 < R ∧
      ((fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ (p.1, σ * (p.2 - ψ p.1))) ''
          (removeCoordinateMap i '' tsupport φ)) ⊆
        interior ((Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R) ×ˢ Set.Icc (-R) R) := by
  let K : Set (EuclideanSpace ℝ (Fin n) × ℝ) := removeCoordinateMap i '' tsupport φ
  let flatten : EuclideanSpace ℝ (Fin n) × ℝ → EuclideanSpace ℝ (Fin n) × ℝ := fun p ↦
    (p.1, σ * (p.2 - ψ p.1))
  have hK_compact : IsCompact K := by
    -- Pull the compact topological support back through the linear chart inverse.
    simpa [K] using hφ_compact.isCompact.image (removeCoordinateMap i).continuous
  have hK_subset : K ⊆ interior (C ×ˢ T) := by
    -- Every pulled-back support point still lies in the chart interior controlling `φ`.
    intro p hp
    rcases hp with ⟨x, hx, rfl⟩
    rcases hφ_subset hx with ⟨q, hq, hqx⟩
    have hq_eq : q = removeCoordinateMap i x := by
      rw [← hqx, removeCoordinateMap_insertCoordinateMap]
    simpa [hq_eq] using hq
  have hflatten_contOn : ContinuousOn flatten (interior (C ×ˢ T)) := by
    have hψ_pull :
        ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ ψ p.1) (interior (C ×ˢ T)) := by
      have hψ_on_fst :
          ContinuousOn ψ (Prod.fst '' interior (C ×ˢ T)) := by
        refine hψ_cont.continuousOn.mono ?_
        intro z hz
        rcases hz with ⟨p, hp, rfl⟩
        exact (interior_subset hp).1
      change ContinuousOn (ψ ∘ Prod.fst) (interior (C ×ˢ T))
      exact hψ_on_fst.image_comp_continuous (s := interior (C ×ˢ T)) continuous_fst
    have hsnd :
        ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ p.2) (interior (C ×ˢ T)) :=
      continuous_snd.continuousOn
    -- The flattening map is continuous on the whole chart interior.
    exact continuous_fst.continuousOn.prodMk ((hsnd.sub hψ_pull).const_mul σ)
  have hflat_compact : IsCompact (flatten '' K) := by
    -- The flattened support remains compact because the flattening is continuous on the chart box.
    exact hK_compact.image_of_continuousOn (hflatten_contOn.mono hK_subset)
  obtain ⟨R₀, hflat_ball₀⟩ :=
    hflat_compact.isBounded.subset_ball (0 : EuclideanSpace ℝ (Fin n) × ℝ)
  let R : ℝ := max R₀ 1
  have hR_pos : 0 < R := by
    -- Enlarge the bounding radius so the product box has nonempty interior in every direction.
    dsimp [R]
    positivity
  refine ⟨R, hR_pos, ?_⟩
  intro q hq
  have hq_ball : q ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n) × ℝ) R := by
    exact Metric.ball_subset_ball (le_max_left _ _) (hflat_ball₀ hq)
  have hq_norm : ‖q‖ < R := by
    simpa [Metric.mem_ball, dist_eq_norm] using hq_ball
  have hq_max : max ‖q.1‖ ‖q.2‖ < R := by
    simpa [Prod.norm_def] using hq_norm
  have hq_fst_ball : q.1 ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R := by
    have hq_fst_norm : ‖q.1‖ < R := lt_of_le_of_lt (le_max_left _ _) hq_max
    simpa [Metric.mem_ball, dist_eq_norm] using hq_fst_norm
  have hq_snd_mem : q.2 ∈ interior (Set.Icc (-R) R) := by
    have hq_snd_norm : ‖q.2‖ < R := lt_of_le_of_lt (le_max_right _ _) hq_max
    have hq_snd_abs : |q.2| < R := by
      simpa [Real.norm_eq_abs] using hq_snd_norm
    rw [interior_Icc, Set.mem_Ioo]
    exact abs_lt.mp hq_snd_abs
  -- Convert the norm bound into the product-box interior needed by the later box divergence step.
  rw [interior_prod_eq]
  exact ⟨Metric.ball_subset_interior_closedBall hq_fst_ball, hq_snd_mem⟩

/-- A point on the side boundary or bottom face of the
lower half-box cannot lie in the interior of the centered product box coming
from `flattenedSupport_hasHalfBox`. -/
private lemma notMem_interior_centeredBox_of_sideOrBottom
    {n : ℕ}
    {R : ℝ}
    {q : EuclideanSpace ℝ (Fin n) × ℝ}
    (hq_mem :
      q ∈ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R) ×ˢ Set.Icc (-R) 0)
    (hq_boundary :
      q.1 ∉ interior (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R) ∨ q.2 = -R) :
    q ∉ interior ((Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R) ×ˢ Set.Icc (-R) R) := by
  intro hq_int
  rw [interior_prod_eq, Set.mem_prod] at hq_int
  rcases hq_boundary with hside | hbottom
  · -- A side-face point fails the horizontal interior condition.
    exact hside hq_int.1
  · -- A bottom-face point fails the vertical interior condition.
    rw [interior_Icc, Set.mem_Ioo] at hq_int
    have : (-R : ℝ) < -R := by simpa [hbottom] using hq_int.2.1
    exact lt_irrefl _ this

/-- Once the flattened support is known to lie in the
interior of the centered product box, the future flattened chart field already
vanishes pointwise on every side face and on the bottom face of the lower
half-box. -/
private lemma flattenedChartField_eq_zero_of_sideOrBottom
    {n : ℕ}
    (i : Fin (n + 1))
    {σ : ℝ}
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hσ_cases : σ = 1 ∨ σ = -1)
    {φ : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    {R : ℝ}
    (hflat_subset :
      ((fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ (p.1, σ * (p.2 - ψ p.1))) ''
          (removeCoordinateMap i '' tsupport φ)) ⊆
        interior ((Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R) ×ˢ Set.Icc (-R) R))
    {q : EuclideanSpace ℝ (Fin n) × ℝ}
    (hq_mem :
      q ∈ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R) ×ˢ Set.Icc (-R) 0)
    (hq_boundary :
      q.1 ∉ interior (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R) ∨ q.2 = -R) :
    let x := insertCoordinateMap i (q.1, ψ q.1 + σ * q.2)
    ((removeCoordinateMap i (φ x)).1,
      σ * ((φ x) i -
        ∑ j : Fin n, (φ x) (i.succAbove j) *
          fderiv ℝ ψ q.1 (EuclideanSpace.single j (1 : ℝ)))) = 0 := by
  let x : EuclideanSpace ℝ (Fin (n + 1)) := insertCoordinateMap i (q.1, ψ q.1 + σ * q.2)
  have hq_not_int :
      q ∉ interior ((Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R) ×ˢ Set.Icc (-R) R) :=
    notMem_interior_centeredBox_of_sideOrBottom hq_mem hq_boundary
  have hσσ : σ * σ = 1 := by
    rcases hσ_cases with hσ | hσ
    · simp [hσ]
    · simp [hσ]
  have hx_not_mem : x ∉ tsupport φ := by
    intro hx_mem
    have hq_image :
        q ∈
          ((fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ (p.1, σ * (p.2 - ψ p.1))) ''
            (removeCoordinateMap i '' tsupport φ)) := by
      refine ⟨removeCoordinateMap i x, ⟨x, hx_mem, rfl⟩, ?_⟩
      -- Evaluate the flattening map on the inverse-chart point once and use `σ² = 1`.
      change
        ((removeCoordinateMap i x).1,
          σ * ((removeCoordinateMap i x).2 - ψ ((removeCoordinateMap i x).1))) = q
      rw [show removeCoordinateMap i x = (q.1, ψ q.1 + σ * q.2) by
            simpa [x] using
              (removeCoordinateMap_insertCoordinateMap i (q.1, ψ q.1 + σ * q.2))]
      ext
      · simp
      · rw [show σ * ((ψ q.1 + σ * q.2) - ψ q.1) = (σ * σ) * q.2 by ring]
        simp [hσσ]
    exact hq_not_int (hflat_subset hq_image)
  have hx_zero : φ x = 0 := image_eq_zero_of_notMem_tsupport hx_not_mem
  -- Once the ambient field is zero at the inverse-chart point, every component of the
  -- flattened chart field vanishes.
  ext
  · simp [x, hx_zero]
  · simp [x, hx_zero]

/-- On the top face `s = 0`, the flattened chart field
already vanishes whenever the base point lies outside the chart-base interior
that controls the support of the ambient field. -/
private lemma flattenedChartField_eq_zero_of_top_outside_baseInterior
    {n : ℕ}
    (i : Fin (n + 1))
    {σ : ℝ}
    {C : Set (EuclideanSpace ℝ (Fin n))}
    {T : Set ℝ}
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    {φ : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    (hφ_subset : tsupport φ ⊆ insertCoordinateMap i '' interior (C ×ˢ T))
    {z : EuclideanSpace ℝ (Fin n)}
    (hz : z ∉ interior C) :
    let x := insertCoordinateMap i (z, ψ z)
    ((removeCoordinateMap i (φ x)).1,
      σ * ((φ x) i -
        ∑ j : Fin n, (φ x) (i.succAbove j) *
          fderiv ℝ ψ z (EuclideanSpace.single j (1 : ℝ)))) = 0 := by
  let x : EuclideanSpace ℝ (Fin (n + 1)) := insertCoordinateMap i (z, ψ z)
  have hx_not_mem : x ∉ tsupport φ := by
    intro hx_mem
    rcases hφ_subset hx_mem with ⟨p, hp, hp_eq⟩
    have hp_prod : p ∈ interior C ×ˢ interior T := by
      simpa [interior_prod_eq] using hp
    have hp_eq' : p = (z, ψ z) := by
      have hremoved := congrArg (removeCoordinateMap i) hp_eq
      simpa [x, removeCoordinateMap_insertCoordinateMap] using hremoved
    have hz_mem : z ∈ interior C := by
      simpa [hp_eq'] using hp_prod.1
    exact hz hz_mem
  have hx_zero : φ x = 0 := by
    -- Outside the topological support the ambient field vanishes pointwise.
    exact image_eq_zero_of_notMem_tsupport hx_not_mem
  -- The top-face flattened field is just the explicit chart formula evaluated at this zero ambient value.
  ext
  · simp [x, hx_zero]
  · simp [x, hx_zero]

/-- For a compactly supported C¹ field supported in an open subset of Ω where the
defining-function gradient is nonzero, the divergence integral over E equals its outward flux. -/
theorem regularNeighborhoodFlux_eq_boundary
    {n : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    {E : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (h_boundary : HasC2BoundaryIn Ω E)
    {U : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hU_open : IsOpen U)
    (hU_subset : U ⊆ (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (hU_grad : ∀ x ∈ U, gradient h_boundary.boundary.definingFunction x ≠ 0)
    (φ : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)))
    (hφ_cont : ContDiff ℝ 1 φ)
    (hφ_compact : HasCompactSupport φ)
    (hφ_subsetU : tsupport φ ⊆ U) :
    ∫ x in E,
        (∑ i : Fin (n + 1), fderiv ℝ φ x (EuclideanSpace.single i (1 : ℝ)) i)
        ∂(domainMeasure Ω) =
      ∫ x in frontier E,
        inner ℝ (φ x) (h_boundary.outwardNormal x)
          ∂(MeasureTheory.Measure.euclideanHausdorffMeasure n) := by
  let K : Set (EuclideanSpace ℝ (Fin (n + 1))) := frontier E ∩ tsupport φ
  have hK_compact : IsCompact K := by
    -- The relevant boundary support is compact because `φ` is compactly supported.
    simpa [K, Set.inter_comm] using hφ_compact.isCompact.inter_right isClosed_frontier
  have hK_subset : K ⊆ frontier E := by
    intro x hx
    exact hx.1
  by_cases hK_empty : K = ∅
  · have hφ_frontier_disjoint : tsupport φ ∩ frontier E = ∅ := by
      -- If the frontier-support core is empty, the whole support avoids `frontier E`.
      simpa [K, Set.inter_comm] using hK_empty
    have hboundary_zero :
        ∫ x in frontier E,
          inner ℝ (φ x) (h_boundary.outwardNormal x)
            ∂(MeasureTheory.Measure.euclideanHausdorffMeasure n) = 0 := by
      -- The boundary integrand vanishes pointwise because `φ` is zero on the frontier.
      refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero ?_
      intro x hx
      have hx_not_mem : x ∉ tsupport φ := by
        intro hx_mem
        have hxK : x ∈ K := ⟨hx, hx_mem⟩
        simpa [hK_empty] using hxK
      simp [image_eq_zero_of_notMem_tsupport hx_not_mem]
    rw [offFrontierDivergence_eq_zero h_boundary φ hφ_cont hφ_compact
      (hφ_subsetU.trans hU_subset) hφ_frontier_disjoint, hboundary_zero]
  obtain ⟨V, hV_open, hV_subsetΩ, hK_cover, hV_grad⟩ :=
    h_boundary.existsFiniteCoordinateGradientCoverOnCompact hK_compact hK_subset
  have hlocalBox :
      ∀ x : K,
        ∃ i : Fin (n + 1),
          ∃ σ : ℝ,
          ∃ C : Set (EuclideanSpace ℝ (Fin n)),
          ∃ T : Set ℝ,
          ∃ ψ : EuclideanSpace ℝ (Fin n) → ℝ,
            (σ = 1 ∨ σ = -1) ∧
            IsCompact C ∧
            Convex ℝ C ∧
            IsCompact T ∧
            Convex ℝ T ∧
            ContDiffOn ℝ 2 ψ C ∧
            (∀ z ∈ C, ψ z ∈ T) ∧
            removeCoordinateMap i (x : EuclideanSpace ℝ (Fin (n + 1))) ∈ interior (C ×ˢ T) ∧
            insertCoordinateMap i '' (C ×ˢ T) ⊆ V i ∧
            (∀ p ∈ C ×ˢ T,
              h_boundary.boundary.definingFunction (insertCoordinateMap i p) = 0 ↔
                ψ p.1 = p.2) ∧
            ∀ p ∈ C ×ˢ T,
              0 < σ * gradient h_boundary.boundary.definingFunction (insertCoordinateMap i p) i := by
    intro x
    rcases Set.mem_iUnion.mp (hK_cover x.2) with ⟨i, hxi⟩
    obtain ⟨σ, C, T, ψ, hσ_cases, hC_compact, hC_convex, hT_compact, hT_convex, hψ_cont,
      hψ_memT, hxBox, hbox_subset, hzero_graph, hsign⟩ :=
      fixedCoordinateSignedGraphBox h_boundary i (hV_open i) (hV_subsetΩ i)
        (fun y hy ↦ hV_grad i y hy) ⟨hK_subset x.2, hxi⟩
    refine ⟨i, σ, C, T, ψ, hσ_cases, hC_compact, hC_convex, hT_compact, hT_convex,
      hψ_cont, hψ_memT, hxBox, hbox_subset, hzero_graph, hsign⟩
  classical
  choose i σ C T ψ hσ_cases hC_compact hC_convex hT_compact hT_convex hψ_c2 hψ_memT
    hxBox hbox_subset hzero_graph hsign using hlocalBox
  have hψ_cont (x : K) : ContDiffOn ℝ 1 (ψ x) (C x) :=
    (hψ_c2 x).of_le (by norm_num)
  have hchartOpen :
      ∀ x : K,
        IsOpen (insertCoordinateMap (i x) '' interior (C x ×ˢ T x)) := by
    intro x
    obtain ⟨e, he⟩ := insertCoordinateMap_isInvertible (i x)
    have he_fun :
        ∀ p : EuclideanSpace ℝ (Fin n) × ℝ,
          e p = insertCoordinateMap (i x) p := by
      intro p
      simpa using congrArg
        (fun m : EuclideanSpace ℝ (Fin n) × ℝ →L[ℝ]
            EuclideanSpace ℝ (Fin (n + 1)) ↦
          m p) he
    have himage :
        insertCoordinateMap (i x) '' interior (C x ×ˢ T x) =
          e '' interior (C x ×ˢ T x) := by
      ext y
      constructor
      · rintro ⟨p, hp, rfl⟩
        exact ⟨p, hp, by simpa using he_fun p⟩
      · rintro ⟨p, hp, rfl⟩
        exact ⟨p, hp, by simpa using (he_fun p).symm⟩
    rw [himage]
    -- The fixed-coordinate chart is a linear equivalence, so it carries open product boxes to open sets.
    exact e.isOpenMap _ isOpen_interior
  have hchartCover :
      K ⊆ ⋃ x : K, insertCoordinateMap (i x) '' interior (C x ×ˢ T x) := by
    intro x hx
    refine Set.mem_iUnion.mpr ⟨⟨x, hx⟩, ?_⟩
    refine ⟨removeCoordinateMap (i ⟨x, hx⟩) x, hxBox ⟨x, hx⟩, ?_⟩
    simpa using insertCoordinateMap_removeCoordinateMap (i ⟨x, hx⟩) x
  obtain ⟨t, ht_cover⟩ :=
    hK_compact.elim_finite_subcover
      (fun x : K ↦ insertCoordinateMap (i x) '' interior (C x ×ˢ T x))
      hchartOpen hchartCover
  obtain ⟨Vshr, hVshr_open, hVshr_cover, hVshr_compact, hVshr_subset, χ, hχ_cont,
      hχ_compact, hχ_subset, hχ_one, hχ_range⟩ :=
    finiteCoordinateBoxShrunkCutoffs h_boundary hU_open hU_subset hU_grad φ hφ_cont
      hφ_compact hφ_subsetU K rfl hK_compact hK_subset
      hσ_cases hC_compact hC_convex hT_compact hT_convex hψ_cont hψ_memT
      hxBox (fun x ↦ (hbox_subset x).trans (hV_subsetΩ (i x))) hzero_graph hsign ht_cover
  let ρ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun y ↦
    t.attach.prod (fun a ↦ (1 - χ a y))
  let φFar : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) := ρ • φ
  let φNear : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) :=
    (fun y ↦ 1 - ρ y) • φ
  have hρ_cont : ContDiff ℝ 1 ρ := by
    -- The finite product of the complementary chart cutoffs stays `C¹`.
    simpa [ρ] using
      (contDiff_prod (t := t.attach) (f := fun a y ↦ 1 - χ a y) fun a ha ↦
        contDiff_const.sub (hχ_cont a))
  have hφFar_cont : ContDiff ℝ 1 φFar := by
    -- Multiplying by the cutoff product keeps the far remainder `C¹`.
    simpa [φFar] using hρ_cont.smul hφ_cont
  have hφNear_cont : ContDiff ℝ 1 φNear := by
    -- The complementary near field is also `C¹`.
    simpa [φNear] using (contDiff_const.sub hρ_cont).smul hφ_cont
  have hφFar_compact : HasCompactSupport φFar := by
    -- The far remainder is still compactly supported because it is a scalar multiple of `φ`.
    simpa [φFar] using hφ_compact.smul_left (f := ρ)
  have hφNear_compact : HasCompactSupport φNear := by
    -- The near field inherits compact support from `φ`.
    simpa [φNear] using hφ_compact.smul_left (f := fun y ↦ 1 - ρ y)
  have hφFar_subset :
      tsupport φFar ⊆ (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) := by
    -- The far remainder cannot create support outside the original field support.
    exact (tsupport_smul_subset_right ρ φ).trans (hφ_subsetU.trans hU_subset)
  have hφNear_subset :
      tsupport φNear ⊆ (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) := by
    -- The near field also stays inside the ambient open set.
    exact (tsupport_smul_subset_right (fun y ↦ 1 - ρ y) φ).trans (hφ_subsetU.trans hU_subset)
  have hφFar_frontier_disjoint : tsupport φFar ∩ frontier E = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    have hx_front : x ∈ frontier E := hx.2
    by_cases hxφ : x ∈ tsupport φ
    · have hρ_zero : ρ =ᶠ[nhds x] 0 := by
        exact finiteCoordinateCutoffProduct_eventuallyEq_zero hVshr_open hVshr_cover hχ_one
          ⟨hx_front, hxφ⟩
      have hx_not_mem : x ∉ tsupport φFar := by
        rw [notMem_tsupport_iff_eventuallyEq]
        filter_upwards [hρ_zero] with y hy
        simp [φFar, hy]
      exact hx_not_mem hx.1
    · rw [notMem_tsupport_iff_eventuallyEq] at hxφ
      have hx_not_mem : x ∉ tsupport φFar := by
        rw [notMem_tsupport_iff_eventuallyEq]
        filter_upwards [hxφ] with y hy
        simp [φFar, hy]
      exact hx_not_mem hx.1
  have hsplit : ∀ x, φ x = φFar x + φNear x := by
    -- Split `φ` into the frontier-disjoint remainder and the near piece that still needs
    -- chartwise localization.
    intro x
    simp [φFar, φNear, ρ, sub_eq_add_neg, add_smul]
  have hφFar_diff : Differentiable ℝ φFar := hφFar_cont.differentiable_one
  have hφNear_diff : Differentiable ℝ φNear := hφNear_cont.differentiable_one
  have hdiv_split :
      ∀ x,
        (∑ i : Fin (n + 1), fderiv ℝ φ x (EuclideanSpace.single i (1 : ℝ)) i) =
          (∑ i : Fin (n + 1), fderiv ℝ φFar x (EuclideanSpace.single i (1 : ℝ)) i) +
            (∑ i : Fin (n + 1), fderiv ℝ φNear x (EuclideanSpace.single i (1 : ℝ)) i) := by
    intro x
    have hfd :
        fderiv ℝ φ x = fderiv ℝ φFar x + fderiv ℝ φNear x := by
      rw [show φ = fun y ↦ φFar y + φNear y by
            funext y
            exact hsplit y]
      exact fderiv_add (hφFar_diff x) (hφNear_diff x)
    -- Rewrite the raw divergence through linearity of the Fréchet derivative.
    simpa [Finset.sum_add_distrib] using
      congrArg
        (fun A : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ]
            EuclideanSpace ℝ (Fin (n + 1)) ↦
          ∑ i : Fin (n + 1), A (EuclideanSpace.single i (1 : ℝ)) i)
        hfd
  have hdivFar_integrable :
      MeasureTheory.Integrable
        (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦
          ∑ i : Fin (n + 1), fderiv ℝ φFar x (EuclideanSpace.single i (1 : ℝ)) i)
        (domainMeasure Ω) := by
    -- The far remainder has compact support, so its raw divergence is integrable.
    exact rawDivergenceIntegrable hφFar_cont hφFar_compact
  have hdivNear_integrable :
      MeasureTheory.Integrable
        (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦
          ∑ i : Fin (n + 1), fderiv ℝ φNear x (EuclideanSpace.single i (1 : ℝ)) i)
        (domainMeasure Ω) := by
    -- The same compact-support integrability applies to the near field.
    exact rawDivergenceIntegrable hφNear_cont hφNear_compact
  have hdivFar_restrict :
      MeasureTheory.Integrable
        (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦
          ∑ i : Fin (n + 1), fderiv ℝ φFar x (EuclideanSpace.single i (1 : ℝ)) i)
        ((domainMeasure Ω).restrict E) :=
    hdivFar_integrable.restrict
  have hdivNear_restrict :
      MeasureTheory.Integrable
        (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦
          ∑ i : Fin (n + 1), fderiv ℝ φNear x (EuclideanSpace.single i (1 : ℝ)) i)
        ((domainMeasure Ω).restrict E) :=
    hdivNear_integrable.restrict
  have hboundary_eq :
      ∫ x in frontier E,
        inner ℝ (φ x) (h_boundary.outwardNormal x)
          ∂(MeasureTheory.Measure.euclideanHausdorffMeasure n) =
      ∫ x in frontier E,
        inner ℝ (φNear x) (h_boundary.outwardNormal x)
          ∂(MeasureTheory.Measure.euclideanHausdorffMeasure n) := by
    refine MeasureTheory.setIntegral_congr_fun isClosed_frontier.measurableSet ?_
    intro x hx
    have hφFar_zero : φFar x = 0 := by
      have hx_not_mem : x ∉ tsupport φFar := by
        intro hx_mem
        have hx_inter : x ∈ tsupport φFar ∩ frontier E := ⟨hx_mem, hx⟩
        simpa [hφFar_frontier_disjoint] using hx_inter
      exact image_eq_zero_of_notMem_tsupport hx_not_mem
    -- On the frontier the far remainder vanishes, so only the near piece contributes.
    calc
      inner ℝ (φ x) (h_boundary.outwardNormal x)
        = inner ℝ (φFar x + φNear x) (h_boundary.outwardNormal x) := by
            rw [hsplit x]
      _ = inner ℝ (φNear x) (h_boundary.outwardNormal x) := by
            simp [hφFar_zero]
  have hnear :
      ∫ x in E,
        (∑ i : Fin (n + 1), fderiv ℝ φNear x (EuclideanSpace.single i (1 : ℝ)) i)
        ∂(domainMeasure Ω) =
      ∫ x in frontier E,
        inner ℝ (φNear x) (h_boundary.outwardNormal x)
          ∂(MeasureTheory.Measure.euclideanHausdorffMeasure n) := by
    let μb : MeasureTheory.Measure (EuclideanSpace ℝ (Fin (n + 1))) :=
      MeasureTheory.Measure.euclideanHausdorffMeasure n
    have localizedGraphBoxFlux_eq_boundary :
        ∀ a : {x : K // x ∈ t},
          ∀ ψloc : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)),
            ContDiff ℝ 1 ψloc →
            HasCompactSupport ψloc →
            tsupport ψloc ⊆
              insertCoordinateMap (i a.1) '' interior (C a.1 ×ˢ T a.1) →
            ∫ x in E,
              (∑ i' : Fin (n + 1), fderiv ℝ ψloc x (EuclideanSpace.single i' (1 : ℝ)) i')
              ∂(domainMeasure Ω) =
            ∫ x in frontier E,
              inner ℝ (ψloc x) (h_boundary.outwardNormal x) ∂μb := by
      intro a ψloc hψloc_cont hψloc_compact hψloc_subset
      have hbox_subsetΩ :
          insertCoordinateMap (i a.1) '' (C a.1 ×ˢ T a.1) ⊆
            (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) := by
        -- The chosen chart box already sits inside the ambient domain `Ω`.
        exact (hbox_subset a.1).trans (hV_subsetΩ (i a.1))
      obtain ⟨R, hR_pos, hflat_subset⟩ :=
        flattenedSupport_hasHalfBox (i := i a.1) (σ := σ a.1)
          (C := C a.1) (T := T a.1) (ψ := ψ a.1) (φ := ψloc)
          (hψ_cont := hψ_cont a.1) hψloc_compact hψloc_subset
      let splitPull : EuclideanSpace ℝ (Fin n) × ℝ →
          EuclideanSpace ℝ (Fin (n + 1)) := fun p ↦
        insertCoordinateMap (i a.1) p
      let chartMap : EuclideanSpace ℝ (Fin n) × ℝ →
          EuclideanSpace ℝ (Fin (n + 1)) := fun q ↦
        insertCoordinateMap (i a.1) (q.1, ψ a.1 q.1 + σ a.1 * q.2)
      let flatField : EuclideanSpace ℝ (Fin n) × ℝ →
          EuclideanSpace ℝ (Fin n) × ℝ := fun q ↦
        let x := chartMap q
        ((removeCoordinateMap (i a.1) (ψloc x)).1,
          σ a.1 * ((ψloc x) (i a.1) -
            ∑ j : Fin n, (ψloc x) ((i a.1).succAbove j) *
              fderiv ℝ (ψ a.1) q.1 (EuclideanSpace.single j (1 : ℝ))))
      let flattenedBox : Set (EuclideanSpace ℝ (Fin n) × ℝ) :=
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R) ×ˢ Set.Icc (-R) R
      have hσ_sq : σ a.1 * σ a.1 = 1 := by
        -- The signed chart orientation is normalized once so later `σ²` rewrites stay propositional.
        exact signedChartSign_sq_eq_one (hσ_cases a.1)
      have hflattenedChartField_zero :
          ∀ q : EuclideanSpace ℝ (Fin n) × ℝ,
            q ∈ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R) ×ˢ Set.Icc (-R) 0 →
            q.1 ∉ interior (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R) ∨ q.2 = -R →
            flatField q = 0 := by
        intro q hq_mem hq_boundary
        -- The support geometry is now packaged: on the side faces and bottom face,
        -- the future flattened chart field is already zero pointwise.
        simpa [flatField, chartMap] using
          flattenedChartField_eq_zero_of_sideOrBottom (i := i a.1)
            (σ := σ a.1) (ψ := ψ a.1) (hσ_cases := hσ_cases a.1)
            (φ := ψloc) (R := R) hflat_subset hq_mem hq_boundary
      have hchartMap_top :
          ∀ z : EuclideanSpace ℝ (Fin n),
            chartMap (z, 0) = insertCoordinateMap (i a.1) (z, ψ a.1 z) := by
        intro z
        -- On the top face `s = 0`, the signed shear collapses back to the graph chart.
        simp [chartMap]
      have hchartMap_top_mem_frontier :
          ∀ z : EuclideanSpace ℝ (Fin n),
            z ∈ C a.1 → chartMap (z, 0) ∈ frontier E := by
        intro z hz
        have hz_box : (z, ψ a.1 z + σ a.1 * (0 : ℝ)) ∈ C a.1 ×ˢ T a.1 := by
          simpa using ⟨hz, hψ_memT a.1 z hz⟩
        -- The new chart-geometry bridge isolates the top face as the frontier slice `s = 0`.
        have hfrontier : chartMap (z, 0) ∈ frontier E := by
          exact
            (memFrontier_insertCoordinateMap_graphShear_iff
              (q := (z, 0))
              (U := (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))
              h_boundary (i a.1) (fun x hx ↦ hx) (hσ_cases a.1)
              hbox_subsetΩ (hzero_graph a.1) (by simpa using hz_box)).2 (by simp)
        simpa [hchartMap_top z] using hfrontier
      have hflatField_top_commonDensity :
          ∀ {z : EuclideanSpace ℝ (Fin n)},
            z ∈ interior (C a.1) →
              σ a.1 *
                  ‖gradient h_boundary.boundary.definingFunction (chartMap (z, 0))‖ *
                  inner ℝ
                    (ψloc (chartMap (z, 0)))
                    (h_boundary.outwardNormal (chartMap (z, 0))) =
                gradient h_boundary.boundary.definingFunction (chartMap (z, 0)) (i a.1) *
                  (flatField (z, 0)).2 := by
        intro z hz
        -- On the surviving top face, the flattened vertical component is exactly the common chart
        -- density from the boundary-pairing identity.
        have hcommon :
            σ a.1 *
                ‖gradient h_boundary.boundary.definingFunction
                    (insertCoordinateMap (i a.1) (z, ψ a.1 z))‖ *
                inner ℝ
                  (ψloc (insertCoordinateMap (i a.1) (z, ψ a.1 z)))
                  (h_boundary.outwardNormal (insertCoordinateMap (i a.1) (z, ψ a.1 z))) =
              (σ a.1 *
                  gradient h_boundary.boundary.definingFunction
                    (insertCoordinateMap (i a.1) (z, ψ a.1 z)) (i a.1)) *
                ((ψloc (insertCoordinateMap (i a.1) (z, ψ a.1 z))) (i a.1) -
                  ∑ j : Fin n,
                    (ψloc (insertCoordinateMap (i a.1) (z, ψ a.1 z))) ((i a.1).succAbove j) *
                      fderiv ℝ (ψ a.1) z (EuclideanSpace.single j (1 : ℝ))) := by
          simpa using
            (graphBoxBoundaryDensity_mul_norm_eq_commonDensity
              (U := (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))
              (σ := σ a.1) h_boundary (i a.1) (fun x hx ↦ hx) (hψ_cont a.1) hbox_subsetΩ
              (hψ_memT a.1) (hzero_graph a.1) ψloc hz)
        -- Rewrite the explicit top-face vertical component of `flatField` using `σ² = 1`.
        have htopSecond :
            (flatField (z, 0)).2 =
              σ a.1 *
                ((ψloc (chartMap (z, 0))) (i a.1) -
                  ∑ j : Fin n,
                    (ψloc (chartMap (z, 0))) ((i a.1).succAbove j) *
                      fderiv ℝ (ψ a.1) z (EuclideanSpace.single j (1 : ℝ))) := by
          simp [flatField, chartMap]
        calc
          σ a.1 *
              ‖gradient h_boundary.boundary.definingFunction (chartMap (z, 0))‖ *
              inner ℝ
                (ψloc (chartMap (z, 0)))
                (h_boundary.outwardNormal (chartMap (z, 0)))
              =
            (σ a.1 *
                gradient h_boundary.boundary.definingFunction (chartMap (z, 0)) (i a.1)) *
              ((ψloc (chartMap (z, 0))) (i a.1) -
                ∑ j : Fin n,
                  (ψloc (chartMap (z, 0))) ((i a.1).succAbove j) *
                    fderiv ℝ (ψ a.1) z (EuclideanSpace.single j (1 : ℝ))) := by
              simpa [hchartMap_top z] using hcommon
          _ =
            gradient h_boundary.boundary.definingFunction (chartMap (z, 0)) (i a.1) *
              (flatField (z, 0)).2 := by
              rw [htopSecond]
              ring_nf
      have hflatField_top_zero_outside :
          ∀ {z : EuclideanSpace ℝ (Fin n)},
            z ∉ interior (C a.1) → flatField (z, 0) = 0 := by
        intro z hz
        -- The chart-supported ambient field cannot contribute on the top face away from the
        -- graph patch base, so the flattened field vanishes there before any integration step.
        simpa [flatField, chartMap] using
          flattenedChartField_eq_zero_of_top_outside_baseInterior
            (i := i a.1) (σ := σ a.1) (C := C a.1) (T := T a.1)
            (ψ := ψ a.1) (φ := ψloc) hψloc_subset hz
      let lowerHalfBox : Set (EuclideanSpace ℝ (Fin n) × ℝ) :=
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R) ×ˢ Set.Icc (-R) 0
      let topFaceIntegral : ℝ :=
        ∫ z in Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R, (flatField (z, 0)).2
      have hsplitPull_cont : Continuous splitPull := by
        -- The fixed-coordinate insertion chart is linear, hence continuous.
        simpa [splitPull] using (insertCoordinateMap (i a.1)).continuous
      have hflattenedBox_openInterior : IsOpen (interior flattenedBox) := isOpen_interior
      have hlowerHalfImage :
          ∀ {x : EuclideanSpace ℝ (Fin (n + 1))},
            x ∈ chartMap ''
                {q : EuclideanSpace ℝ (Fin n) × ℝ |
                  (q.1, ψ a.1 q.1 + σ a.1 * q.2) ∈ C a.1 ×ˢ T a.1 ∧ q.2 ≤ 0} ↔
              x ∈ insertCoordinateMap (i a.1) '' (C a.1 ×ˢ T a.1) ∩ E := by
        intro x
        -- Normalize the lower-half image once before the later change-of-variables step.
        simpa [chartMap] using
          (memImage_insertCoordinateMap_graphShear_lowerHalf_iff
            (U := (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))
            h_boundary (i a.1) (fun x hx ↦ hx) (hσ_cases a.1) (hT_convex a.1)
            hbox_subsetΩ (hψ_memT a.1) (hzero_graph a.1) (hsign a.1)
            (x := x))
      have htopFaceImage :
          ∀ {x : EuclideanSpace ℝ (Fin (n + 1))},
            x ∈ chartMap ''
                {q : EuclideanSpace ℝ (Fin n) × ℝ |
                  (q.1, ψ a.1 q.1 + σ a.1 * q.2) ∈ C a.1 ×ˢ T a.1 ∧ q.2 = 0} ↔
              x ∈ insertCoordinateMap (i a.1) '' (C a.1 ×ˢ T a.1) ∩ frontier E := by
        intro x
        -- The same normalization isolates the top face as the graph-frontier slice.
        simpa [chartMap] using
          (memImage_insertCoordinateMap_graphShear_topFace_iff
            (U := (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))
            h_boundary (i a.1) (fun x hx ↦ hx) (hσ_cases a.1)
            hbox_subsetΩ (hzero_graph a.1) (x := x))
      have hchartMap_injective : Function.Injective chartMap := by
        -- The signed graph shear stays injective in the chosen chart coordinates.
        simpa [chartMap] using
          (insertCoordinateMap_graphShear_injective
            (i := i a.1) (hσ_cases := hσ_cases a.1) (ψ := ψ a.1))
      have hchartMap_memE_iff :
          ∀ {q : EuclideanSpace ℝ (Fin n) × ℝ},
            (q.1, ψ a.1 q.1 + σ a.1 * q.2) ∈ C a.1 ×ˢ T a.1 →
              (chartMap q ∈ E ↔ q.2 ≤ 0) := by
        intro q hq
        -- Record the pointwise membership bridge before the transport step opens the image integral.
        simpa [chartMap] using
          (memE_insertCoordinateMap_graphShear_iff
            (U := (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))
            h_boundary (i a.1) (fun x hx ↦ hx) (hσ_cases a.1) (hT_convex a.1)
            hbox_subsetΩ (hψ_memT a.1) (hzero_graph a.1) (hsign a.1) hq)
      have hchartMap_memFrontier_iff :
          ∀ {q : EuclideanSpace ℝ (Fin n) × ℝ},
            (q.1, ψ a.1 q.1 + σ a.1 * q.2) ∈ C a.1 ×ˢ T a.1 →
              (chartMap q ∈ frontier E ↔ q.2 = 0) := by
        intro q hq
        -- The frontier slice of the chart is exactly the top face `q.2 = 0`.
        simpa [chartMap] using
          (memFrontier_insertCoordinateMap_graphShear_iff
            (U := (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))
            h_boundary (i a.1) (fun x hx ↦ hx) (hσ_cases a.1)
            hbox_subsetΩ (hzero_graph a.1) hq)
      have hflattenedChartField_second_zero :
          ∀ q : EuclideanSpace ℝ (Fin n) × ℝ,
            q ∈ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R) ×ˢ Set.Icc (-R) 0 →
            q.1 ∉ interior (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R) ∨ q.2 = -R →
            (flatField q).2 = 0 := by
        intro q hq_mem hq_boundary
        -- Keep only the surviving scalar face-vanishing fact needed by the box divergence route.
        exact congrArg Prod.snd (hflattenedChartField_zero q hq_mem hq_boundary)
      have hflatField_topSecond_zero_outside :
          ∀ {z : EuclideanSpace ℝ (Fin n)},
            z ∉ interior (C a.1) → (flatField (z, 0)).2 = 0 := by
        intro z hz
        -- Off the chart base, the top-face scalar density already vanishes before transport.
        exact congrArg Prod.snd (hflatField_top_zero_outside hz)
      have hflatField_topSecond_zero_outsideBall :
          ∀ {z : EuclideanSpace ℝ (Fin n)},
            z ∉ interior (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R) →
              (flatField (z, 0)).2 = 0 := by
        intro z hz
        let x : EuclideanSpace ℝ (Fin (n + 1)) := chartMap (z, 0)
        have hx_not_mem : x ∉ tsupport ψloc := by
          intro hx_mem
          have hflat_mem :
              (z, 0) ∈
                ((fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
                    (p.1, σ a.1 * (p.2 - ψ a.1 p.1))) ''
                  (removeCoordinateMap (i a.1) '' tsupport ψloc)) := by
            refine ⟨removeCoordinateMap (i a.1) x, ⟨x, hx_mem, rfl⟩, ?_⟩
            -- Evaluate the flattening map on the inverse-chart point of the top face.
            change
              (((removeCoordinateMap (i a.1) x).1,
                  σ a.1 *
                    ((removeCoordinateMap (i a.1) x).2 -
                      ψ a.1 ((removeCoordinateMap (i a.1) x).1))) :
                EuclideanSpace ℝ (Fin n) × ℝ) = (z, 0)
            rw [show removeCoordinateMap (i a.1) x = (z, ψ a.1 z) by
                  simpa [x, chartMap] using
                    (removeCoordinateMap_insertCoordinateMap (i a.1)
                      (z, ψ a.1 z))]
            ring
          have hinside := hflat_subset hflat_mem
          rw [interior_prod_eq, Set.mem_prod] at hinside
          exact hz hinside.1
        have hx_zero : ψloc x = 0 := image_eq_zero_of_notMem_tsupport hx_not_mem
        -- Once the ambient field vanishes, the surviving scalar top-face component is also zero.
        have hx_coord_zero :
            ∀ j : Fin (n + 1), (ψloc x) j = 0 := by
          intro j
          simpa using congrArg (fun v : EuclideanSpace ℝ (Fin (n + 1)) ↦ v j) hx_zero
        have hsum_zero :
            ∑ j,
                (ψloc x).ofLp ((i a.1).succAbove j) *
                  (fderiv ℝ (ψ a.1) z) (EuclideanSpace.single j 1) = 0 := by
          simp [hx_coord_zero]
        calc
          (flatField (z, 0)).2
              = σ a.1 *
                  ((ψloc x).ofLp (i a.1) -
                    ∑ j,
                      (ψloc x).ofLp ((i a.1).succAbove j) *
                        (fderiv ℝ (ψ a.1) z) (EuclideanSpace.single j 1)) := by
                  simp [flatField, x, chartMap]
          _ = σ a.1 * (0 - 0) := by rw [hx_coord_zero, hsum_zero]
          _ = 0 := by ring
      have hchartIntegral_eq_topFaceIntegral :
          ∫ x in E,
            (∑ i' : Fin (n + 1), fderiv ℝ ψloc x (EuclideanSpace.single i' (1 : ℝ)) i')
            ∂(domainMeasure Ω) =
              topFaceIntegral := by
        have hE_null : MeasureTheory.NullMeasurableSet E (domainMeasure Ω) := by
          have hdef_ae :
              MeasureTheory.AEStronglyMeasurable
                h_boundary.boundary.definingFunction (domainMeasure Ω) := by
            simpa [domainMeasure_def, EuclideanSpace.euclideanHausdorffMeasure_eq_volume] using
              h_boundary.boundary.contDiffOn_definingFunction.continuousOn.aestronglyMeasurable
                (μ := (MeasureTheory.MeasureSpace.volume :
                  MeasureTheory.Measure (EuclideanSpace ℝ (Fin (n + 1)))))
                Ω.2.measurableSet
          -- The defining-function sublevel description makes `E` null-measurable for the
          -- restricted ambient measure used by the divergence pairing.
          rw [h_boundary.boundary.interior_eq_nonpos]
          exact Ω.2.measurableSet.nullMeasurableSet.inter
            (hdef_ae.nullMeasurableSet_le MeasureTheory.aestronglyMeasurable_const)
        have hchartIntegral_eq_chartImage :
            ∫ x in E,
              (∑ i' : Fin (n + 1), fderiv ℝ ψloc x (EuclideanSpace.single i' (1 : ℝ)) i')
              ∂(domainMeasure Ω) =
            ∫ x in chartMap ''
                {q : EuclideanSpace ℝ (Fin n) × ℝ |
                  (q.1, ψ a.1 q.1 + σ a.1 * q.2) ∈ C a.1 ×ˢ T a.1 ∧ q.2 ≤ 0},
              (∑ i' : Fin (n + 1), fderiv ℝ ψloc x (EuclideanSpace.single i' (1 : ℝ)) i')
                ∂(domainMeasure Ω) := by
          have hchartIntegral_eq_boxImage :
              ∫ x in E,
                (∑ i' : Fin (n + 1), fderiv ℝ ψloc x (EuclideanSpace.single i' (1 : ℝ)) i')
                ∂(domainMeasure Ω) =
              ∫ x in insertCoordinateMap (i a.1) '' (C a.1 ×ˢ T a.1) ∩ E,
                (∑ i' : Fin (n + 1), fderiv ℝ ψloc x (EuclideanSpace.single i' (1 : ℝ)) i')
                  ∂(domainMeasure Ω) := by
            refine MeasureTheory.setIntegral_eq_of_subset_of_ae_sdiff_eq_zero hE_null ?_ ?_
            · intro x hx
              exact hx.2
            · filter_upwards with x hx
              have hx_not_mem :
                  x ∉ insertCoordinateMap (i a.1) '' (C a.1 ×ˢ T a.1) := by
                intro hx_mem
                exact hx.2 ⟨hx_mem, hx.1⟩
              have hx_not_tsupport : x ∉ tsupport ψloc := by
                intro hx_support
                rcases hψloc_subset hx_support with ⟨p, hp, rfl⟩
                exact ⟨p, interior_subset hp, rfl⟩ |> hx_not_mem
              -- Outside the chart box, the ambient field vanishes, so its raw divergence vanishes too.
              exact rawDivergence_eq_zero_of_notMem_tsupport (φ := ψloc) hx_not_tsupport
          have hboxImage_eq_chartImage :
              insertCoordinateMap (i a.1) '' (C a.1 ×ˢ T a.1) ∩ E =
                chartMap ''
                  {q : EuclideanSpace ℝ (Fin n) × ℝ |
                    (q.1, ψ a.1 q.1 + σ a.1 * q.2) ∈ C a.1 ×ˢ T a.1 ∧ q.2 ≤ 0} := by
            ext x
            exact (hlowerHalfImage (x := x)).symm
          -- The support localization is now complete; only the change of variables through
          -- `chartMap` and the lower-half-box divergence theorem remain.
          calc
            ∫ x in E,
                (∑ i' : Fin (n + 1), fderiv ℝ ψloc x (EuclideanSpace.single i' (1 : ℝ)) i')
                ∂(domainMeasure Ω)
              =
                ∫ x in insertCoordinateMap (i a.1) '' (C a.1 ×ˢ T a.1) ∩ E,
                  (∑ i' : Fin (n + 1), fderiv ℝ ψloc x (EuclideanSpace.single i' (1 : ℝ)) i')
                  ∂(domainMeasure Ω) := hchartIntegral_eq_boxImage
            _ =
                ∫ x in chartMap ''
                    {q : EuclideanSpace ℝ (Fin n) × ℝ |
                      (q.1, ψ a.1 q.1 + σ a.1 * q.2) ∈ C a.1 ×ˢ T a.1 ∧ q.2 ≤ 0},
                  (∑ i' : Fin (n + 1), fderiv ℝ ψloc x (EuclideanSpace.single i' (1 : ℝ)) i')
                    ∂(domainMeasure Ω) := by
                  rw [hboxImage_eq_chartImage]
        -- TODO: only two ambient steps remain.
        -- First, transport the localized chart-image integral through the injective `chartMap`
        -- to the lower-half source; then use the face-vanishing scalar lemma
        -- `hflattenedChartField_second_zero` to collapse the resulting box divergence identity
        -- to `topFaceIntegral`.
        let _unusedLowerHalfBox := lowerHalfBox
        let shear : EuclideanSpace ℝ (Fin n) × ℝ →
            EuclideanSpace ℝ (Fin n) × ℝ := fun q ↦
          (q.1, ψ a.1 q.1 + σ a.1 * q.2)
        let lowerSource : Set (EuclideanSpace ℝ (Fin n) × ℝ) :=
          {q | shear q ∈ C a.1 ×ˢ T a.1 ∧ q.2 ≤ 0}
        have hshear_injective : Function.Injective shear := by
          -- Record the pure product-coordinate shear injectivity once before the same-type
          -- change-of-variables step.
          simpa only [Function.Injective, shear, GraphFlattening.chart] using
            GraphFlattening.chart_injective (hσ_cases a.1) (ψ a.1)
        let rawDiv : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun x ↦
          ∑ i' : Fin (n + 1), fderiv ℝ ψloc x (EuclideanSpace.single i' (1 : ℝ)) i'
        have hchartMap_eq_splitPull_shear :
            chartMap = fun q ↦ splitPull (shear q) := by
          -- Factor the nonlinear chart map into the fixed linear insertion and the same-type shear.
          funext q
          simp [chartMap, splitPull, shear]
        have hchartImage_eq_splitPull :
            chartMap '' lowerSource = splitPull '' (shear '' lowerSource) := by
          -- Normalize the chart image to the split coordinates before any change of variables.
          simpa [hchartMap_eq_splitPull_shear, Function.comp, lowerSource, shear] using
            (Set.image_image splitPull shear lowerSource).symm
        obtain ⟨eSplit, heSplit⟩ := insertCoordinateMap_isInvertible (i a.1)
        have hsplitPull_eq :
            (eSplit : EuclideanSpace ℝ (Fin n) × ℝ →
              EuclideanSpace ℝ (Fin (n + 1))) = splitPull := by
          funext q
          simpa [splitPull] using
            congrArg
              (fun m : EuclideanSpace ℝ (Fin n) × ℝ →L[ℝ]
                  EuclideanSpace ℝ (Fin (n + 1)) ↦
                m q) heSplit
        have hsplitPull_emb : MeasurableEmbedding splitPull := by
          -- The fixed-coordinate insertion is a measurable embedding via its continuous inverse.
          simpa [hsplitPull_eq] using eSplit.toHomeomorph.measurableEmbedding
        have hchartImage_subsetΩ :
            chartMap '' lowerSource ⊆
              (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) := by
          intro x hx
          rcases hx with ⟨q, hq, rfl⟩
          exact hbox_subsetΩ ⟨shear q, hq.1, by simp [splitPull, hchartMap_eq_splitPull_shear]⟩
        have htransportToShear :
            ∫ x in chartMap '' lowerSource, rawDiv x ∂(domainMeasure Ω) =
              ∫ q in shear '' lowerSource, rawDiv (splitPull q) ∂MeasureTheory.volume := by
          rw [hchartImage_eq_splitPull, domainMeasure_def,
            EuclideanSpace.euclideanHausdorffMeasure_eq_volume]
          change
            ∫ x, rawDiv x
              ∂((MeasureTheory.volume.restrict
                    (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))).restrict
                  (splitPull '' (shear '' lowerSource))) =
              ∫ q in shear '' lowerSource, rawDiv (splitPull q) ∂MeasureTheory.volume
          rw [MeasureTheory.Measure.restrict_restrict_of_subset]
          · change
              ∫ x in splitPull '' (shear '' lowerSource), rawDiv x ∂MeasureTheory.volume =
                ∫ q in shear '' lowerSource, rawDiv (splitPull q) ∂MeasureTheory.volume
            exact
              (insertCoordinateMap_measurePreserving (i a.1)).setIntegral_image_emb
                hsplitPull_emb rawDiv (shear '' lowerSource)
          · simpa [hchartImage_eq_splitPull] using hchartImage_subsetΩ
        -- Change variables through the shear on the measurable lower half of the chart.
        have hshearTransport : MeasurableSet lowerSource ∧
            (∫ q in shear '' lowerSource, rawDiv (splitPull q) ∂MeasureTheory.volume) =
              ∫ q in lowerSource, rawDiv (chartMap q) ∂MeasureTheory.volume := by
          have hC_meas : MeasurableSet (C a.1) := (hC_compact a.1).measurableSet
          let ψbase : C a.1 → ℝ := fun z ↦ ψ a.1 z
          have hψbase_meas : Measurable ψbase := by
            -- Restrict the chart graph to the compact base before extending it measurably.
            exact (hψ_cont a.1).continuousOn.domRestrict.measurable
          obtain ⟨ψext, hψext_meas, hψext_comp⟩ :=
            (MeasurableEmbedding.subtype_coe hC_meas).exists_measurable_extend hψbase_meas
              (fun _ ↦ ⟨(0 : ℝ)⟩)
          let shearExt : EuclideanSpace ℝ (Fin n) × ℝ →
              EuclideanSpace ℝ (Fin n) × ℝ := fun q ↦
            (q.1, ψext q.1 + σ a.1 * q.2)
          have hψext_eq :
              ∀ z ∈ C a.1, ψext z = ψ a.1 z := by
            intro z hz
            have hcomp := congrFun hψext_comp ⟨z, hz⟩
            simpa [ψbase] using hcomp
          have hshearExt_meas : Measurable shearExt := by
            -- The measurable extension lets the product-coordinate shear exist on the whole space.
            refine measurable_fst.prodMk ?_
            exact hψext_meas.comp measurable_fst |>.add
              ((measurable_const.mul measurable_snd))
          have hshearExt_pres :
              MeasureTheory.MeasurePreserving shearExt MeasureTheory.volume MeasureTheory.volume := by
            have hpres : MeasurePreserving shearExt
                ((volume : Measure (EuclideanSpace ℝ (Fin n))).prod (volume : Measure ℝ))
                ((volume : Measure (EuclideanSpace ℝ (Fin n))).prod (volume : Measure ℝ)) := by
              rcases hσ_cases a.1 with hσ | hσ
              · simpa only [shearExt, hσ, one_mul] using!
                  (MeasurePreserving.id (volume : Measure (EuclideanSpace ℝ (Fin n)))).skew_product
                    (g := fun z t ↦ ψext z + t)
                    ((hψext_meas.comp measurable_fst).add measurable_snd)
                    (Filter.Eventually.of_forall fun z ↦
                      (measurePreserving_add_left volume (ψext z)).map_eq)
              · simp only [shearExt, hσ, neg_one_mul, ← sub_eq_add_neg]
                exact (MeasurePreserving.id volume).skew_product
                  (g := fun z t ↦ ψext z - t)
                  ((hψext_meas.comp measurable_fst).sub measurable_snd)
                  (Filter.Eventually.of_forall fun z ↦
                    (volume.measurePreserving_sub_left (ψext z)).map_eq)
            exact hpres
          have hshearExt_bijective : Function.Bijective shearExt := by
            refine ⟨?_, ?_⟩
            · -- The signed graph shear is injective for any graph function.
              simpa only [Function.Injective, shearExt, GraphFlattening.chart] using
                GraphFlattening.chart_injective (hσ_cases a.1) ψext
            · intro p
              refine ⟨(p.1, σ a.1 * (p.2 - ψext p.1)), ?_⟩
              rcases hσ_cases a.1 with hσ | hσ <;> simp [shearExt, hσ]
          let shearExtEquiv :
              (EuclideanSpace ℝ (Fin n) × ℝ) ≃ᵐ (EuclideanSpace ℝ (Fin n) × ℝ) := {
            toEquiv := Equiv.ofBijective shearExt hshearExt_bijective
            measurable_toFun := hshearExt_meas
            measurable_invFun := by
              have hsymm :
                  (Equiv.ofBijective shearExt hshearExt_bijective).symm =
                    fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
                      (p.1, σ a.1 * (p.2 - ψext p.1)) := by
                funext p
                apply (hshearExt_bijective.1)
                change shearExt ((Equiv.ofBijective shearExt hshearExt_bijective).symm p) = _
                rw [Equiv.ofBijective_apply_symm_apply shearExt hshearExt_bijective p]
                rcases hσ_cases a.1 with hσ | hσ <;> simp [shearExt, hσ]
              rw [hsymm]
              exact measurable_fst.prodMk <|
                measurable_const.mul ((measurable_snd).sub (hψext_meas.comp measurable_fst)) }
          have hshearExt_image_eq :
              shearExt '' lowerSource = shear '' lowerSource := by
            ext p
            constructor
            · rintro ⟨q, hq, rfl⟩
              refine ⟨q, hq, ?_⟩
              have hqC : q.1 ∈ C a.1 := hq.1.1
              simp [shearExt, shear, hψext_eq q.1 hqC]
            · rintro ⟨q, hq, rfl⟩
              refine ⟨q, hq, ?_⟩
              have hqC : q.1 ∈ C a.1 := hq.1.1
              simp [shearExt, shear, hψext_eq q.1 hqC]
          have hsplitPull_shearExt_eq_chartMap :
              ∀ q ∈ lowerSource, splitPull (shearExt q) = chartMap q := by
            intro q hq
            have hqC : q.1 ∈ C a.1 := hq.1.1
            simp [splitPull, shearExt, chartMap, hψext_eq q.1 hqC]
          have hlowerSource_eq :
              lowerSource =
                {q : EuclideanSpace ℝ (Fin n) × ℝ |
                  shearExt q ∈ C a.1 ×ˢ T a.1 ∧ q.2 ≤ 0} := by
            ext q
            constructor
            · intro hq
              have hqC : q.1 ∈ C a.1 := hq.1.1
              simpa [lowerSource, shear, shearExt, hψext_eq q.1 hqC] using hq
            · intro hq
              have hqC : q.1 ∈ C a.1 := hq.1.1
              simpa [lowerSource, shear, shearExt, hψext_eq q.1 hqC] using hq
          have hlowerSource_meas : MeasurableSet lowerSource := by
            -- The lower source is measurable once the chart graph is replaced by the globalized
            -- measurable shear extension.
            rw [hlowerSource_eq]
            exact (hshearExt_meas (hC_meas.prod (hT_compact a.1).measurableSet)).inter
              (measurable_snd measurableSet_Iic)
          have hshearExt_map_volumeRestrict_lowerSource :
              Measure.map shearExt (MeasureTheory.volume.restrict lowerSource) =
                MeasureTheory.volume.restrict (shearExt '' lowerSource) := by
            -- Package the ambient same-type transport as a measure identity before using it in the
            -- set-integral rewrite.
            calc
              Measure.map shearExt (MeasureTheory.volume.restrict lowerSource)
                  =
                    (Measure.map shearExt MeasureTheory.volume).restrict
                      (shearExt '' lowerSource) := by
                        have hm := (shearExtEquiv.measurableEmbedding.restrict_map volume
                          (shearExt '' lowerSource)).symm
                        change Measure.map shearExt
                          (volume.restrict (shearExt ⁻¹' (shearExt '' lowerSource))) =
                          (Measure.map shearExt volume).restrict (shearExt '' lowerSource) at hm
                        simpa only [Set.preimage_image_eq _ hshearExt_bijective.1] using hm
              _ = MeasureTheory.volume.restrict (shearExt '' lowerSource) := by
                    rw [hshearExt_pres.map_eq]
          -- Retain measurability for the subsequent comparison with the fixed cylinder.
          refine ⟨hlowerSource_meas, ?_⟩
          calc
            ∫ q in shear '' lowerSource, rawDiv (splitPull q) ∂MeasureTheory.volume
                = ∫ q in shearExt '' lowerSource, rawDiv (splitPull q) ∂MeasureTheory.volume := by
                    rw [hshearExt_image_eq]
            _ =
                ∫ q, rawDiv (splitPull q)
                    ∂Measure.map shearExt (MeasureTheory.volume.restrict lowerSource) := by
                  rw [hshearExt_map_volumeRestrict_lowerSource]
            _ =
                ∫ q in lowerSource, rawDiv (splitPull (shearExt q)) ∂MeasureTheory.volume :=
                  shearExtEquiv.measurableEmbedding.integral_map _
            _ =
                ∫ q in lowerSource, rawDiv (chartMap q) ∂MeasureTheory.volume := by
                  refine MeasureTheory.setIntegral_congr_fun hlowerSource_meas ?_
                  intro q hq
                  simp [hsplitPull_shearExt_eq_chartMap q hq]
        obtain ⟨hlowerSource_meas, hshearImageIntegral_eq_lowerSourceIntegral⟩ := hshearTransport
        have hlowerSourceIntegral_eq_topFaceIntegral :
            ∫ q in lowerSource, rawDiv (chartMap q) ∂MeasureTheory.volume =
              topFaceIntegral := by
          have hlowerHalfBox_meas : MeasurableSet lowerHalfBox := by
            -- The fixed product box is measurable because both factors are closed intervals/balls.
            exact Metric.isClosed_closedBall.measurableSet.prod measurableSet_Icc
          have hlowerSourceIntegral_eq_lowerHalfBoxIntegral :
              ∫ q in lowerSource, rawDiv (chartMap q) ∂MeasureTheory.volume =
                ∫ q in lowerHalfBox, rawDiv (chartMap q) ∂MeasureTheory.volume := by
            let boxUnion := lowerSource ∪ lowerHalfBox
            have hboxUnion_meas : MeasurableSet boxUnion := hlowerSource_meas.union hlowerHalfBox_meas
            have hunion_eq_lowerSource :
                ∫ q in boxUnion, rawDiv (chartMap q) ∂MeasureTheory.volume =
                  ∫ q in lowerSource, rawDiv (chartMap q) ∂MeasureTheory.volume := by
              -- Outside `lowerSource` but inside the union, the chart point leaves the support and
              -- the raw divergence vanishes pointwise.
              refine MeasureTheory.setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hboxUnion_meas ?_ ?_
              · intro q hq
                exact Or.inl hq
              · intro q hq
                have hq_box : q ∈ lowerHalfBox := by
                  rcases hq.1 with hq_source | hq_box
                  · exact False.elim (hq.2 hq_source)
                  · exact hq_box
                have hq_not_tsupport : chartMap q ∉ tsupport ψloc := by
                  intro hq_support
                  rcases hψloc_subset hq_support with ⟨p, hp, hp_eq⟩
                  have hp_eq_chart :
                      p = (q.1, ψ a.1 q.1 + σ a.1 * q.2) := by
                    have hremoved := congrArg (removeCoordinateMap (i a.1)) hp_eq
                    simpa [chartMap, removeCoordinateMap_insertCoordinateMap] using hremoved
                  have hq_source : q ∈ lowerSource := by
                    refine ⟨?_, hq_box.2.2⟩
                    simpa [hp_eq_chart] using interior_subset hp
                  exact hq.2 hq_source
                exact rawDivergence_eq_zero_of_notMem_tsupport (φ := ψloc) hq_not_tsupport
            have hunion_eq_lowerHalfBox :
                ∫ q in boxUnion, rawDiv (chartMap q) ∂MeasureTheory.volume =
                  ∫ q in lowerHalfBox, rawDiv (chartMap q) ∂MeasureTheory.volume := by
              -- Outside the fixed lower half-box, the flattening support bound shows that the
              -- ambient chart point cannot remain in the topological support.
              refine MeasureTheory.setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hboxUnion_meas ?_ ?_
              · intro q hq
                exact Or.inr hq
              · intro q hq
                have hq_source : q ∈ lowerSource := by
                  rcases hq.1 with hq_source | hq_box
                  · exact hq_source
                  · exact False.elim (hq.2 hq_box)
                have hq_not_tsupport : chartMap q ∉ tsupport ψloc := by
                  intro hq_support
                  have hq_flat :
                      q ∈
                        ((fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
                            (p.1, σ a.1 * (p.2 - ψ a.1 p.1))) ''
                          (removeCoordinateMap (i a.1) '' tsupport ψloc)) := by
                    refine ⟨removeCoordinateMap (i a.1) (chartMap q), ⟨chartMap q, hq_support, rfl⟩, ?_⟩
                    change
                      (((removeCoordinateMap (i a.1) (chartMap q)).1),
                        σ a.1 *
                          (((removeCoordinateMap (i a.1) (chartMap q)).2) -
                            ψ a.1 ((removeCoordinateMap (i a.1) (chartMap q)).1))) = q
                    rw [show removeCoordinateMap (i a.1) (chartMap q) =
                          (q.1, ψ a.1 q.1 + σ a.1 * q.2) by
                          simpa [chartMap] using
                            (removeCoordinateMap_insertCoordinateMap (i a.1)
                              (q.1, ψ a.1 q.1 + σ a.1 * q.2))]
                    ext
                    · simp
                    · rw [show
                            σ a.1 * ((ψ a.1 q.1 + σ a.1 * q.2) - ψ a.1 q.1) =
                              (σ a.1 * σ a.1) * q.2 by ring]
                      simp [hσ_sq]
                  have hq_int := hflat_subset hq_flat
                  rw [interior_prod_eq, Set.mem_prod, interior_Icc, Set.mem_Ioo] at hq_int
                  have hq_box : q ∈ lowerHalfBox := by
                    refine ⟨interior_subset hq_int.1, ?_⟩
                    exact ⟨le_of_lt hq_int.2.1, hq_source.2⟩
                  exact hq.2 hq_box
                exact rawDivergence_eq_zero_of_notMem_tsupport (φ := ψloc) hq_not_tsupport
            calc
              ∫ q in lowerSource, rawDiv (chartMap q) ∂MeasureTheory.volume
                  = ∫ q in boxUnion, rawDiv (chartMap q) ∂MeasureTheory.volume := by
                      symm
                      exact hunion_eq_lowerSource
              _ = ∫ q in lowerHalfBox, rawDiv (chartMap q) ∂MeasureTheory.volume :=
                    hunion_eq_lowerHalfBox
          have hlowerHalfBoxRawDiv_eq_topFaceIntegral :
              ∫ q in lowerHalfBox, rawDiv (chartMap q) ∂MeasureTheory.volume =
                topFaceIntegral := by
            let flatDiv : EuclideanSpace ℝ (Fin n) × ℝ → ℝ := fun q ↦
              ∑ j : Fin (n + 1),
                fderiv ℝ (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ eSplit (flatField p)) q
                    (eSplit.symm (EuclideanSpace.single j (1 : ℝ))) j
            have hchartMap_mem_tsupport_imp_baseInterior :
                ∀ {q : EuclideanSpace ℝ (Fin n) × ℝ},
                  chartMap q ∈ tsupport ψloc →
                    q.1 ∈ interior (C a.1) := by
              intro q hq_support
              rcases hψloc_subset hq_support with ⟨p, hp, hp_eq⟩
              have hp_prod :
                  p ∈ interior (C a.1) ×ˢ interior (T a.1) := by
                simpa [interior_prod_eq] using hp
              have hp_eq_chart :
                  p = (q.1, ψ a.1 q.1 + σ a.1 * q.2) := by
                have hremoved := congrArg (removeCoordinateMap (i a.1)) hp_eq
                simpa [chartMap, removeCoordinateMap_insertCoordinateMap] using hremoved
              simpa [hp_eq_chart] using hp_prod.1
            let G : EuclideanSpace ℝ (Fin n) × ℝ → EuclideanSpace ℝ (Fin n) × ℝ :=
              fun p ↦ removeCoordinateMap (i a.1) (ψloc (insertCoordinateMap (i a.1) p))
            have hG_cont : ContDiff ℝ 1 G :=
              (removeCoordinateMap (i a.1)).contDiff.comp
                (hψloc_cont.comp (insertCoordinateMap (i a.1)).contDiff)
            have hflat_eq : flatField = GraphFlattening.field (ψ a.1) (σ a.1) G := by
              funext q
              dsimp [flatField, GraphFlattening.field, GraphFlattening.chart, chartMap, G]
              apply Prod.ext
              · rfl
              · have hderiv_apply :
                    fderiv ℝ (ψ a.1) q.1 (removeCoordinateMap (i a.1) (ψloc (chartMap q))).1 =
                      ∑ j : Fin n, (removeCoordinateMap (i a.1) (ψloc (chartMap q))).1 j *
                        fderiv ℝ (ψ a.1) q.1 (EuclideanSpace.single j (1 : ℝ)) := by
                  simpa only [smul_eq_mul] using
                    ContinuousLinearMap.apply_eq_sum_euclideanBasis
                      (fderiv ℝ (ψ a.1) q.1) (removeCoordinateMap (i a.1) (ψloc (chartMap q))).1
                change σ a.1 * ((ψloc (chartMap q)) (i a.1) -
                    ∑ j : Fin n, (ψloc (chartMap q)) ((i a.1).succAbove j) *
                      fderiv ℝ (ψ a.1) q.1 (EuclideanSpace.single j (1 : ℝ))) =
                  σ a.1 * ((removeCoordinateMap (i a.1) (ψloc (chartMap q))).2 -
                    fderiv ℝ (ψ a.1) q.1 (removeCoordinateMap (i a.1) (ψloc (chartMap q))).1)
                simp only [hderiv_apply, removeCoordinateMap_apply_self,
                  removeCoordinateMap_apply_succAbove]
            have heSplit_symm (x : EuclideanSpace ℝ (Fin (n + 1))) :
                eSplit.symm x = removeCoordinateMap (i a.1) x := by
              apply eSplit.injective
              rw [eSplit.apply_symm_apply]
              exact ((congrFun hsplitPull_eq _).trans (insertCoordinateMap_removeCoordinateMap _ _)).symm
            have hflat_zero_near
                (q : EuclideanSpace ℝ (Fin n) × ℝ)
                (hq_support : chartMap q ∉ tsupport ψloc) :
                flatField =ᶠ[nhds q] 0 := by
              have hzero : ∀ᶠ p in nhds q, ψloc (chartMap p) = 0 := by
                by_cases hbase : q.1 ∈ interior (C a.1)
                · have hψ_at : ContinuousAt (ψ a.1) q.1 :=
                    (hψ_cont a.1).continuousOn.continuousAt
                      (mem_interior_iff_mem_nhds.mp hbase)
                  have hchart_at : ContinuousAt chartMap q := by
                    exact (insertCoordinateMap (i a.1)).continuous.continuousAt.comp
                      (continuousAt_fst.prodMk
                        ((hψ_at.comp continuousAt_fst).add
                          (continuousAt_const.mul continuousAt_snd)))
                  exact hchart_at.eventually
                    (notMem_tsupport_iff_eventuallyEq.mp hq_support)
                · let P := Prod.fst '' (removeCoordinateMap (i a.1) '' tsupport ψloc)
                  have hP_closed : IsClosed P :=
                    ((hψloc_compact.isCompact.image
                      (removeCoordinateMap (i a.1)).continuous).image continuous_fst).isClosed
                  have hqP : q.1 ∉ P := by
                    rintro ⟨p, ⟨x, hx, rfl⟩, hp⟩
                    rcases hψloc_subset hx with ⟨y, hy, hyx⟩
                    have hxy : removeCoordinateMap (i a.1) x = y := by
                      rw [← hyx, removeCoordinateMap_insertCoordinateMap]
                    have hys : y ∈ interior (C a.1) ×ˢ interior (T a.1) := by
                      simpa only [interior_prod_eq] using hy
                    apply hbase
                    rw [← hp, hxy]
                    exact hys.1
                  filter_upwards [continuousAt_fst.eventually
                    (hP_closed.isOpen_compl.mem_nhds hqP)] with p hp
                  apply image_eq_zero_of_notMem_tsupport
                  intro hsupport
                  apply hp
                  refine ⟨removeCoordinateMap (i a.1) (chartMap p),
                    ⟨chartMap p, hsupport, rfl⟩, ?_⟩
                  simp [chartMap, removeCoordinateMap_insertCoordinateMap]
              filter_upwards [hzero] with p hp
              simp [flatField, hp]
            have hflat_cont : ContDiff ℝ 1 flatField := by
              apply contDiff_iff_contDiffAt.mpr
              intro q
              by_cases hq_support : chartMap q ∈ tsupport ψloc
              · have hq_baseInterior : q.1 ∈ interior (C a.1) :=
                  hchartMap_mem_tsupport_imp_baseInterior hq_support
                rw [hflat_eq]
                exact GraphFlattening.contDiffAt_field
                  ((hψ_c2 a.1).contDiffAt (mem_interior_iff_mem_nhds.mp hq_baseInterior))
                  hG_cont.contDiffAt
              · exact contDiffAt_const.congr_of_eventuallyEq (hflat_zero_near q hq_support)
            have hflat_support_box : Function.support flatField ⊆ flattenedBox := by
              intro q hq
              have hx_support : chartMap q ∈ tsupport ψloc := by
                by_contra hn
                apply hq
                have hz := image_eq_zero_of_notMem_tsupport hn
                simp [flatField, hz]
              apply interior_subset
              apply hflat_subset
              refine ⟨removeCoordinateMap (i a.1) (chartMap q),
                ⟨chartMap q, hx_support, rfl⟩, ?_⟩
              simp only [chartMap, removeCoordinateMap_insertCoordinateMap]
              apply Prod.ext
              · rfl
              · change σ a.1 * ((ψ a.1 q.1 + σ a.1 * q.2) - ψ a.1 q.1) = q.2
                rw [show σ a.1 * ((ψ a.1 q.1 + σ a.1 * q.2) - ψ a.1 q.1) =
                    (σ a.1 * σ a.1) * q.2 by ring]
                simp [hσ_sq]
            have hflat_compact : HasCompactSupport flatField :=
              HasCompactSupport.of_support_subset_isCompact
                ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) R).prod isCompact_Icc)
                hflat_support_box
            have hflat_tsupport_box : tsupport flatField ⊆ flattenedBox :=
              closure_minimal hflat_support_box (Metric.isClosed_closedBall.prod isClosed_Icc)
            have hflatDiv_eq_divProd (q : EuclideanSpace ℝ (Fin n) × ℝ) :
                flatDiv q = MeasureTheory.divProd flatField q := by
              dsimp only [flatDiv]
              simp only [heSplit_symm]
              have heq : (fun p ↦ eSplit (flatField p)) =
                  (fun p ↦ insertCoordinateMap (i a.1) (flatField p)) := by
                funext p
                exact congrFun hsplitPull_eq _
              rw [heq]
              exact divergence_insertCoordinateMap (i a.1) flatField q
                (hflat_cont.differentiable one_ne_zero q)
            have hflatDiv_eq_rawDivChartMap :
                ∀ q ∈ lowerHalfBox, flatDiv q = rawDiv (chartMap q) := by
              intro q hq
              by_cases hq_support : chartMap q ∈ tsupport ψloc
              · have hq_baseInterior : q.1 ∈ interior (C a.1) :=
                  hchartMap_mem_tsupport_imp_baseInterior hq_support
                have hψ_at : ContDiffAt ℝ 2 (ψ a.1) q.1 :=
                  (hψ_c2 a.1).contDiffAt (mem_interior_iff_mem_nhds.mp hq_baseInterior)
                have hF_at : ContDiffAt ℝ 1 flatField q := by
                  rw [hflat_eq]
                  exact GraphFlattening.contDiffAt_field hψ_at hG_cont.contDiffAt
                have hsplit : flatDiv q =
                    (∑ j : Fin n, (fderiv ℝ flatField q (EuclideanSpace.single j 1, 0)).1 j) +
                      (fderiv ℝ flatField q (0, 1)).2 := by
                  dsimp only [flatDiv]
                  simp only [heSplit_symm]
                  have heq : (fun p ↦ eSplit (flatField p)) =
                      (fun p ↦ insertCoordinateMap (i a.1) (flatField p)) := by
                    funext p
                    exact congrFun hsplitPull_eq _
                  rw [heq]
                  exact divergence_insertCoordinateMap (i a.1) flatField q
                    (hF_at.differentiableAt (by norm_num))
                rw [hsplit, hflat_eq]
                rw [GraphFlattening.divergence_eq hψ_at hσ_sq hG_cont.differentiable_one.differentiableAt]
                have hfd := ((removeCoordinateMap (i a.1)).hasFDerivAt.comp
                    (insertCoordinateMap (i a.1) (GraphFlattening.chart (ψ a.1) (σ a.1) q))
                    ((hψloc_cont.differentiable_one _).hasFDerivAt)).comp
                      (GraphFlattening.chart (ψ a.1) (σ a.1) q)
                      (insertCoordinateMap (i a.1)).hasFDerivAt
                have hfd_eq : fderiv ℝ G (GraphFlattening.chart (ψ a.1) (σ a.1) q) =
                    (removeCoordinateMap (i a.1)).comp
                      ((fderiv ℝ ψloc (chartMap q)).comp (insertCoordinateMap (i a.1))) := by
                  exact hfd.fderiv
                rw [hfd_eq]
                simpa only [ContinuousLinearMap.comp_apply, rawDiv] using
                  sum_removeCoordinateMap_trace (i a.1) (fderiv ℝ ψloc (chartMap q))
              · have hrawDiv_zero :
                    rawDiv (chartMap q) = 0 := by
                  -- Outside the ambient support, the original localized divergence already
                  -- vanishes.
                  exact rawDivergence_eq_zero_of_notMem_tsupport (φ := ψloc) hq_support
                rw [hrawDiv_zero]
                have hflat_zero :
                    (fun p ↦ eSplit (flatField p)) =ᶠ[nhds q] 0 := by
                  filter_upwards [hflat_zero_near q hq_support] with p hp
                  simp [hp]
                have hfd : fderiv ℝ (fun p ↦ eSplit (flatField p)) q = 0 := by
                  rw [hflat_zero.fderiv_eq]
                  simp
                simp only [flatDiv, hfd, zero_apply, PiLp.zero_apply,
                  Finset.sum_const_zero]
            have hlowerHalfBoxFlatDiv_eq_topFaceIntegral :
                ∫ q in lowerHalfBox, flatDiv q ∂MeasureTheory.volume =
                  topFaceIntegral := by
              calc
                ∫ q in lowerHalfBox, flatDiv q ∂MeasureTheory.volume =
                    ∫ q in lowerHalfBox, MeasureTheory.divProd flatField q := by
                      apply MeasureTheory.setIntegral_congr_fun hlowerHalfBox_meas
                      intro q _
                      exact hflatDiv_eq_divProd q
                _ = topFaceIntegral :=
                  MeasureTheory.integral_divProd_cylinder hflat_cont hflat_compact
                    hflat_tsupport_box
            calc
              ∫ q in lowerHalfBox, rawDiv (chartMap q) ∂MeasureTheory.volume
                  = ∫ q in lowerHalfBox, flatDiv q ∂MeasureTheory.volume := by
                      refine MeasureTheory.setIntegral_congr_fun hlowerHalfBox_meas ?_
                      intro q hq
                      rw [hflatDiv_eq_rawDivChartMap q hq]
              _ = topFaceIntegral := hlowerHalfBoxFlatDiv_eq_topFaceIntegral
          exact
            hlowerSourceIntegral_eq_lowerHalfBoxIntegral.trans
              hlowerHalfBoxRawDiv_eq_topFaceIntegral
        calc
          ∫ x in E,
              (∑ i' : Fin (n + 1), fderiv ℝ ψloc x (EuclideanSpace.single i' (1 : ℝ)) i')
              ∂(domainMeasure Ω)
            =
              ∫ x in chartMap '' lowerSource, rawDiv x ∂(domainMeasure Ω) :=
                hchartIntegral_eq_chartImage
          _ =
              ∫ q in shear '' lowerSource, rawDiv (splitPull q) ∂MeasureTheory.volume :=
                htransportToShear
          _ =
              ∫ q in lowerSource, rawDiv (chartMap q) ∂MeasureTheory.volume :=
                hshearImageIntegral_eq_lowerSourceIntegral
          _ = topFaceIntegral := hlowerSourceIntegral_eq_topFaceIntegral
      have hboundaryFlux_eq_topFaceIntegral :
          ∫ x in frontier E,
            inner ℝ (ψloc x) (h_boundary.outwardNormal x) ∂μb =
              topFaceIntegral := by
        have hboundaryFlux_eq_topImage :
            ∫ x in frontier E,
              inner ℝ (ψloc x) (h_boundary.outwardNormal x) ∂μb =
            ∫ x in chartMap ''
                {q : EuclideanSpace ℝ (Fin n) × ℝ |
                  (q.1, ψ a.1 q.1 + σ a.1 * q.2) ∈ C a.1 ×ˢ T a.1 ∧ q.2 = 0},
              inner ℝ (ψloc x) (h_boundary.outwardNormal x) ∂μb := by
          have hboundaryFlux_eq_boxImage :
              ∫ x in frontier E,
                inner ℝ (ψloc x) (h_boundary.outwardNormal x) ∂μb =
              ∫ x in insertCoordinateMap (i a.1) '' (C a.1 ×ˢ T a.1) ∩ frontier E,
                inner ℝ (ψloc x) (h_boundary.outwardNormal x) ∂μb := by
            refine MeasureTheory.setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
              isClosed_frontier.measurableSet ?_ ?_
            · intro x hx
              exact hx.2
            · intro x hx
              have hx_not_mem :
                  x ∉ insertCoordinateMap (i a.1) '' (C a.1 ×ˢ T a.1) := by
                intro hx_mem
                exact hx.2 ⟨hx_mem, hx.1⟩
              have hx_not_tsupport : x ∉ tsupport ψloc := by
                intro hx_support
                rcases hψloc_subset hx_support with ⟨p, hp, rfl⟩
                exact ⟨p, interior_subset hp, rfl⟩ |> hx_not_mem
              have hx_zero : ψloc x = 0 := image_eq_zero_of_notMem_tsupport hx_not_tsupport
              -- Outside the chart graph patch, the boundary pairing vanishes because `ψloc` does.
              simp [hx_zero]
          have hboxImage_eq_topImage :
              insertCoordinateMap (i a.1) '' (C a.1 ×ˢ T a.1) ∩ frontier E =
                chartMap ''
                  {q : EuclideanSpace ℝ (Fin n) × ℝ |
                    (q.1, ψ a.1 q.1 + σ a.1 * q.2) ∈ C a.1 ×ˢ T a.1 ∧ q.2 = 0} := by
            ext x
            exact (htopFaceImage (x := x)).symm
          -- The boundary pairing is now localized to the top-face chart image; only the
          -- codimension-`1` transport to the common density remains.
          calc
            ∫ x in frontier E,
                inner ℝ (ψloc x) (h_boundary.outwardNormal x) ∂μb
              =
                ∫ x in insertCoordinateMap (i a.1) '' (C a.1 ×ˢ T a.1) ∩ frontier E,
                  inner ℝ (ψloc x) (h_boundary.outwardNormal x) ∂μb := hboundaryFlux_eq_boxImage
            _ =
                ∫ x in chartMap ''
                    {q : EuclideanSpace ℝ (Fin n) × ℝ |
                      (q.1, ψ a.1 q.1 + σ a.1 * q.2) ∈ C a.1 ×ˢ T a.1 ∧ q.2 = 0},
                  inner ℝ (ψloc x) (h_boundary.outwardNormal x) ∂μb := by
                  rw [hboxImage_eq_topImage]
        -- Transport the surface measure through the graph area formula, then
        -- cancel the density against the normalized outward normal.
        let graphMap : EuclideanSpace ℝ (Fin n) →
            EuclideanSpace ℝ (Fin n) × ℝ := fun z ↦
          (z, ψ a.1 z)
        let topSource : Set (EuclideanSpace ℝ (Fin n) × ℝ) :=
          {q | (q.1, ψ a.1 q.1 + σ a.1 * q.2) ∈ C a.1 ×ˢ T a.1 ∧ q.2 = 0}
        have htopImage_eq_splitPullGraph :
            chartMap '' topSource = splitPull '' (graphMap '' C a.1) := by
          -- Normalize the localized top image to the explicit graph over the chart base.
          ext x
          constructor
          · rintro ⟨q, hq, rfl⟩
            refine ⟨(q.1, ψ a.1 q.1), ?_, ?_⟩
            · exact ⟨q.1, hq.1.1, rfl⟩
            · simp [splitPull, chartMap, hq.2]
          · rintro ⟨p, hp, rfl⟩
            rcases hp with ⟨z, hz, rfl⟩
            refine ⟨(z, 0), ?_, ?_⟩
            · constructor
              · simpa using ⟨hz, hψ_memT a.1 z hz⟩
              · simp
            · simp [graphMap, splitPull, chartMap]
        -- Apply the area formula directly in the ambient Euclidean space.
        -- This accounts for the graph slope and uses the actual source metric.
        have hchartTopImageIntegral_eq_baseWeightedIntegral :
            ∫ x in chartMap '' topSource,
              inner ℝ (ψloc x) (h_boundary.outwardNormal x) ∂μb =
                ∫ z in C a.1,
                  (‖gradient h_boundary.boundary.definingFunction (chartMap (z, 0))‖ /
                      (σ a.1 *
                        gradient h_boundary.boundary.definingFunction (chartMap (z, 0)) (i a.1))) *
                    inner ℝ
                      (ψloc (chartMap (z, 0)))
                      (h_boundary.outwardNormal (chartMap (z, 0))) ∂MeasureTheory.volume := by
          let γ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1)) := fun z ↦
            chartMap (z, 0)
          let weight : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦
            ‖gradient h_boundary.boundary.definingFunction (chartMap (z, 0))‖ /
              (σ a.1 * gradient h_boundary.boundary.definingFunction (chartMap (z, 0)) (i a.1))
          have htopImage_eq_gamma :
              chartMap '' topSource = γ '' C a.1 := by
            ext x
            constructor
            · rintro ⟨q, hq, rfl⟩
              refine ⟨q.1, hq.1.1, ?_⟩
              simpa [γ, chartMap, hq.2]
            · rintro ⟨z, hz, rfl⟩
              refine ⟨(z, 0), ?_, rfl⟩
              refine ⟨?_, by simp⟩
              simpa using ⟨hz, hψ_memT a.1 z hz⟩
          have hgamma_injective : Function.Injective γ := by
            intro z w hzw
            have hremoved := congrArg (removeCoordinateMap (i a.1)) hzw
            have hzws : (z, ψ a.1 z) = (w, ψ a.1 w) := by
              simpa [γ, chartMap, removeCoordinateMap_insertCoordinateMap] using hremoved
            exact congrArg Prod.fst hzws
          have hgammaImage_measure_ne_top :
              μb (γ '' C a.1) ≠ ⊤ := by
            simpa [μb, γ, chartMap] using
              graphImage_surfaceMeasure_ne_top (hC_convex a.1) (hC_compact a.1) (hψ_cont a.1)
          have hchartTopSurfaceMeasure_eq_mapWithDensity :
              Measure.map γ
                  ((MeasureTheory.volume.restrict (C a.1)).withDensity
                    (fun z ↦ ENNReal.ofReal (weight z))) =
                μb.restrict (γ '' C a.1) := by
            simpa only [γ, weight, μb, chartMap, mul_zero, add_zero, Function.comp_def] using
              fixedCoordinateGraph_surfaceMeasure h_boundary (i a.1)
                (hC_compact a.1) (hC_convex a.1) (hψ_cont a.1) hbox_subsetΩ
                (hψ_memT a.1) (hzero_graph a.1) (hσ_cases a.1) (hsign a.1)
          rw [htopImage_eq_gamma]
          let γC : C a.1 → EuclideanSpace ℝ (Fin (n + 1)) := fun z ↦ γ z
          let ν : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n)) :=
            (MeasureTheory.volume.restrict (C a.1)).withDensity
              (fun z ↦ ENNReal.ofReal (weight z))
          have hγ_cont : ContinuousOn γ (C a.1) := by
            -- The compact-base parameterization only uses the chart regularity already available
            -- on `C a.1`.
            have hgraph_cont :
                ContinuousOn
                  (fun z : EuclideanSpace ℝ (Fin n) ↦ (z, ψ a.1 z))
                  (C a.1) := by
              exact continuousOn_id.prodMk (hψ_cont a.1).continuousOn
            simpa only [γ, chartMap, mul_zero, add_zero, Function.comp_def] using
              (insertCoordinateMap (i a.1)).continuous.comp_continuousOn hgraph_cont
          have hγC_meas :
              MeasurableEmbedding γC := by
            -- Restrict to the compact base so the graph parameterization becomes a measurable
            -- embedding without asking for extra global regularity of `ψ a.1`.
            exact ContinuousOn.measurableEmbedding
              (s := C a.1)
              (hs := (hC_compact a.1).measurableSet)
              hγ_cont
              hgamma_injective.injOn
          have hν_restrict :
              ν.restrict (C a.1) = ν := by
            -- The weighted base measure is already supported on `C a.1`.
            dsimp [ν]
            rw [restrict_withDensity (hC_compact a.1).measurableSet]
            rw [Measure.restrict_restrict_of_subset (Set.Subset.refl _)]
          have hmap_gammaC :
              Measure.map γC
                  (Measure.comap ((↑) : C a.1 → EuclideanSpace ℝ (Fin n)) ν) =
                μb.restrict (γ '' C a.1) := by
            -- Repackage the ambient pushforward identity through the measurable embedding of the
            -- compact source chart.
            calc
              Measure.map γC
                  (Measure.comap ((↑) : C a.1 → EuclideanSpace ℝ (Fin n)) ν)
                  =
                    Measure.map γ
                      (Measure.map ((↑) : C a.1 → EuclideanSpace ℝ (Fin n))
                        (Measure.comap ((↑) : C a.1 → EuclideanSpace ℝ (Fin n)) ν)) := by
                          rw [show γC = γ ∘ ((↑) : C a.1 → EuclideanSpace ℝ (Fin n)) by
                                funext z
                                rfl]
                          apply (AEMeasurable.map_map_of_aemeasurable _
                            measurable_subtype_coe.aemeasurable).symm
                          rw [map_comap_subtype_coe (hC_compact a.1).measurableSet, hν_restrict]
                          exact (hγ_cont.aemeasurable (hC_compact a.1).measurableSet).mono_ac
                            (withDensity_absolutelyContinuous _ _)
              _ = Measure.map γ (ν.restrict (C a.1)) := by
                    rw [map_comap_subtype_coe (hC_compact a.1).measurableSet]
              _ = Measure.map γ ν := by rw [hν_restrict]
              _ = μb.restrict (γ '' C a.1) := hchartTopSurfaceMeasure_eq_mapWithDensity
          have htopImageIntegral_eq_baseWithDensity :
              ∫ x in γ '' C a.1,
                inner ℝ (ψloc x) (h_boundary.outwardNormal x) ∂μb =
                  ∫ z in C a.1,
                    inner ℝ
                      (ψloc (γ z))
                      (h_boundary.outwardNormal (γ z)) ∂ν := by
            calc
              _ = ∫ z : C a.1,
                    inner ℝ (ψloc (γC z)) (h_boundary.outwardNormal (γC z))
                      ∂Measure.comap ((↑) : C a.1 → EuclideanSpace ℝ (Fin n)) ν := by
                change (∫ x, inner ℝ (ψloc x) (h_boundary.outwardNormal x)
                  ∂μb.restrict (γ '' C a.1)) = _
                rw [← hmap_gammaC]
                exact hγC_meas.integral_map _
              _ = _ := by
                simpa only [γC] using!
                  (integral_subtype_comap (μ := ν) (hC_compact a.1).measurableSet
                    (fun z ↦ inner ℝ (ψloc (γ z)) (h_boundary.outwardNormal (γ z))))
          have hγ_memΩ :
              ∀ z ∈ C a.1, γ z ∈ (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) := by
            intro z hz
            exact hbox_subsetΩ ⟨(z, ψ a.1 z), ⟨hz, hψ_memT a.1 z hz⟩, by simp [γ, chartMap]⟩
          have hweight_cont : ContinuousOn weight (C a.1) := by
            have hgrad_cont :
                ContinuousOn
                  (fun z : EuclideanSpace ℝ (Fin n) ↦
                    gradient h_boundary.boundary.definingFunction (γ z))
                  (C a.1) := by
              exact
                ((h_boundary.contDiffOn_gradient Ω.isOpen (fun x hx ↦ hx)).continuousOn).comp
                  hγ_cont hγ_memΩ
            have hnorm_cont :
                ContinuousOn
                  (fun z : EuclideanSpace ℝ (Fin n) ↦
                    ‖gradient h_boundary.boundary.definingFunction (γ z)‖)
                  (C a.1) := by
              exact continuous_norm.comp_continuousOn hgrad_cont
            have hcoord_cont :
                ContinuousOn
                  (fun z : EuclideanSpace ℝ (Fin n) ↦
                    gradient h_boundary.boundary.definingFunction (γ z) (i a.1))
                  (C a.1) := by
              exact
                (PiLp.continuous_apply (p := 2) (β := fun _ : Fin (n + 1) => ℝ)
                  (i a.1)).comp_continuousOn hgrad_cont
            have hden_cont :
                ContinuousOn
                  (fun z : EuclideanSpace ℝ (Fin n) ↦
                    σ a.1 * gradient h_boundary.boundary.definingFunction (γ z) (i a.1))
                  (C a.1) := by
              exact continuous_const.continuousOn.mul hcoord_cont
            refine hnorm_cont.div hden_cont ?_
            intro z hz
            have hz_box : (z, ψ a.1 z) ∈ C a.1 ×ˢ T a.1 := ⟨hz, hψ_memT a.1 z hz⟩
            have hden_pos :
                0 <
                  σ a.1 * gradient h_boundary.boundary.definingFunction (γ z) (i a.1) := by
              simpa only [γ, chartMap, mul_zero, add_zero, Function.comp_def] using hsign a.1 (z, ψ a.1 z) hz_box
            exact hden_pos.ne'
          have hdensity_aemeas :
              AEMeasurable
                (fun z ↦ ENNReal.ofReal (weight z))
                (MeasureTheory.volume.restrict (C a.1)) := by
            exact
              (ENNReal.continuous_ofReal.comp_continuousOn hweight_cont).aemeasurable
                (hC_compact a.1).measurableSet
          have hdensity_lt_top :
              ∀ᵐ z ∂MeasureTheory.volume.restrict (C a.1),
                ENNReal.ofReal (weight z) < ∞ := by
            filter_upwards with z
            simp
          have hbaseWithDensity_eq_weighted :
              ∫ z in C a.1,
                inner ℝ
                  (ψloc (γ z))
                  (h_boundary.outwardNormal (γ z)) ∂ν
                =
                  ∫ z in C a.1,
                    weight z *
                      inner ℝ
                        (ψloc (γ z))
                        (h_boundary.outwardNormal (γ z)) ∂MeasureTheory.volume := by
            -- Then rewrite the `withDensity` source measure to the explicit scalar weight on `C`.
            change (∫ z, inner ℝ (ψloc (γ z)) (h_boundary.outwardNormal (γ z))
                ∂ν.restrict (C a.1)) = _
            rw [hν_restrict]
            change (∫ z, inner ℝ (ψloc (γ z)) (h_boundary.outwardNormal (γ z))
                ∂(volume.restrict (C a.1)).withDensity (fun z ↦ ENNReal.ofReal (weight z))) = _
            rw [integral_withDensity_eq_integral_toReal_smul₀ hdensity_aemeas hdensity_lt_top]
            refine MeasureTheory.setIntegral_congr_fun (hC_compact a.1).measurableSet ?_
            intro z hz
            have hz_box : (z, ψ a.1 z) ∈ C a.1 ×ˢ T a.1 := ⟨hz, hψ_memT a.1 z hz⟩
            have hden_pos :
                0 <
                  σ a.1 * gradient h_boundary.boundary.definingFunction (γ z) (i a.1) := by
              simpa only [γ, chartMap, mul_zero, add_zero, Function.comp_def] using hsign a.1 (z, ψ a.1 z) hz_box
            have hweight_nonneg : 0 ≤ weight z := by
              exact div_nonneg (norm_nonneg _) (le_of_lt hden_pos)
            simp [weight, hweight_nonneg, smul_eq_mul]
          calc
            ∫ x in γ '' C a.1,
                inner ℝ (ψloc x) (h_boundary.outwardNormal x) ∂μb
              =
                ∫ z in C a.1,
                  inner ℝ
                    (ψloc (γ z))
                    (h_boundary.outwardNormal (γ z)) ∂ν :=
                  htopImageIntegral_eq_baseWithDensity
            _ =
                ∫ z in C a.1,
                  weight z *
                    inner ℝ
                      (ψloc (γ z))
                      (h_boundary.outwardNormal (γ z)) ∂MeasureTheory.volume :=
                  hbaseWithDensity_eq_weighted
            _ =
                ∫ z in C a.1,
                  (‖gradient h_boundary.boundary.definingFunction (chartMap (z, 0))‖ /
                      (σ a.1 *
                        gradient h_boundary.boundary.definingFunction (chartMap (z, 0)) (i a.1))) *
                    inner ℝ
                      (ψloc (chartMap (z, 0)))
                      (h_boundary.outwardNormal (chartMap (z, 0))) ∂MeasureTheory.volume := by
                        simp [γ, weight]
        have hboundaryWeightedBaseIntegral_eq_topFaceIntegral :
            ∫ z in C a.1,
              (‖gradient h_boundary.boundary.definingFunction (chartMap (z, 0))‖ /
                  (σ a.1 *
                    gradient h_boundary.boundary.definingFunction (chartMap (z, 0)) (i a.1))) *
                inner ℝ
                  (ψloc (chartMap (z, 0)))
                  (h_boundary.outwardNormal (chartMap (z, 0))) ∂MeasureTheory.volume =
              topFaceIntegral := by
          let topWeight : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦
            (‖gradient h_boundary.boundary.definingFunction (chartMap (z, 0))‖ /
                (σ a.1 *
                  gradient h_boundary.boundary.definingFunction (chartMap (z, 0)) (i a.1))) *
              inner ℝ
                (ψloc (chartMap (z, 0)))
                (h_boundary.outwardNormal (chartMap (z, 0)))
          let topSecond : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦
            (flatField (z, 0)).2
          have htopWeight_eq_topSecond_ae :
              topWeight =ᵐ[MeasureTheory.volume.restrict (C a.1)] topSecond := by
            have hnot_frontier_ae :
                ∀ᵐ z ∂MeasureTheory.volume, z ∉ frontier (C a.1) := by
              rw [MeasureTheory.ae_iff]
              simpa using Convex.addHaar_frontier (μ := MeasureTheory.volume) (hC_convex a.1)
            rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' (hC_compact a.1).measurableSet]
            filter_upwards [hnot_frontier_ae] with z hz_not_front hzC
            have hz_int : z ∈ interior (C a.1) := by
              by_contra hz_not_int
              exact hz_not_front ⟨subset_closure hzC, hz_not_int⟩
            -- On the interior of the chart base, cancel the common boundary density by the
            -- distinguished positive gradient factor supplied by `hsign`.
            let A : ℝ :=
              ‖gradient h_boundary.boundary.definingFunction (chartMap (z, 0))‖ *
                inner ℝ
                  (ψloc (chartMap (z, 0)))
                  (h_boundary.outwardNormal (chartMap (z, 0)))
            let B : ℝ :=
              (gradient h_boundary.boundary.definingFunction (chartMap (z, 0))).ofLp (i a.1)
            let den : ℝ :=
              σ a.1 * B
            have hden_pos : 0 < den := by
              have hz_box : (z, ψ a.1 z) ∈ C a.1 ×ˢ T a.1 := by
                exact ⟨hzC, hψ_memT a.1 z hzC⟩
              simpa [den, B, chartMap] using hsign a.1 (z, ψ a.1 z) hz_box
            have hcommon :
                σ a.1 * A = B * topSecond z := by
              simpa [A, B, topSecond, mul_assoc] using
                hflatField_top_commonDensity (z := z) hz_int
            have hscaled :
                A = den * topSecond z := by
              calc
                A = (σ a.1 * σ a.1) * A := by
                  rw [hσ_sq]
                  ring
                _ = σ a.1 * (σ a.1 * A) := by
                  ring
                _ = σ a.1 * (B * topSecond z) := by
                  rw [hcommon]
                _ = (σ a.1 * B) * topSecond z := by
                  ring
                _ = den * topSecond z := by
                  rfl
            have hdiv :
                A / den =
                  topSecond z := by
              have hscaled' :
                  A = topSecond z * den := by
                calc
                  A = den * topSecond z := hscaled
                  _ = topSecond z * den := by
                    ring
              apply (div_eq_iff hden_pos.ne').2
              exact hscaled'
            have hweight :
                topWeight z = A / den := by
              dsimp [topWeight, A, B, den]
              rw [div_mul_eq_mul_div]
            calc
              topWeight z
                  = A / den := hweight
              _ = topSecond z := hdiv
          have hweighted_eq_topSecond :
              ∫ z in C a.1, topWeight z ∂MeasureTheory.volume =
                ∫ z in C a.1, topSecond z ∂MeasureTheory.volume := by
            exact MeasureTheory.integral_congr_ae htopWeight_eq_topSecond_ae
          have htopSecond_union_eq_C :
              ∫ z in C a.1 ∪ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R,
                topSecond z ∂MeasureTheory.volume =
                  ∫ z in C a.1, topSecond z ∂MeasureTheory.volume := by
            have hunion :
                C a.1 ∪ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R \ C a.1) =
                  C a.1 ∪ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R := by
              ext z
              by_cases hzC : z ∈ C a.1
              · simp [hzC]
              · simp [hzC, or_comm]
            rw [← hunion]
            exact
              MeasureTheory.integral_union_eq_left_of_forall
                ((Metric.isClosed_closedBall.measurableSet.diff (hC_compact a.1).measurableSet))
                (fun z hz ↦
                  hflatField_topSecond_zero_outside (by
                    intro hz_int
                    exact hz.2 (interior_subset hz_int)))
          have htopSecond_union_eq_ball :
              ∫ z in C a.1 ∪ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R,
                topSecond z ∂MeasureTheory.volume =
                  ∫ z in Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R,
                    topSecond z ∂MeasureTheory.volume := by
            have hunion :
                Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R ∪
                    (C a.1 \ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R) =
                  C a.1 ∪ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R := by
              ext z
              by_cases hzB : z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R
              · simp [hzB, or_comm]
              · simp [hzB, or_comm, and_left_comm, and_assoc]
            rw [← hunion]
            exact
              MeasureTheory.integral_union_eq_left_of_forall
                (s := Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R)
                (t := C a.1 \ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R)
                (μ := MeasureTheory.volume)
                (f := topSecond)
                ((hC_compact a.1).measurableSet.diff Metric.isClosed_closedBall.measurableSet)
                (fun z hz ↦
                  hflatField_topSecond_zero_outsideBall (by
                    intro hz_int
                    exact hz.2 (interior_subset hz_int)))
          calc
            ∫ z in C a.1, topWeight z ∂MeasureTheory.volume
                = ∫ z in C a.1, topSecond z ∂MeasureTheory.volume :=
                  hweighted_eq_topSecond
            _ =
                ∫ z in C a.1 ∪ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R,
                  topSecond z ∂MeasureTheory.volume := by
                    symm
                    exact htopSecond_union_eq_C
            _ =
                ∫ z in Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R,
                  topSecond z ∂MeasureTheory.volume :=
                    htopSecond_union_eq_ball
            _ = topFaceIntegral := by
                  simp [topFaceIntegral, topSecond]
        calc
          ∫ x in frontier E,
              inner ℝ (ψloc x) (h_boundary.outwardNormal x) ∂μb
            =
              ∫ x in chartMap '' topSource,
                inner ℝ (ψloc x) (h_boundary.outwardNormal x) ∂μb :=
                hboundaryFlux_eq_topImage
          _ =
              ∫ z in C a.1,
                (‖gradient h_boundary.boundary.definingFunction (chartMap (z, 0))‖ /
                    (σ a.1 *
                      gradient h_boundary.boundary.definingFunction (chartMap (z, 0)) (i a.1))) *
                  inner ℝ
                    (ψloc (chartMap (z, 0)))
                    (h_boundary.outwardNormal (chartMap (z, 0))) ∂MeasureTheory.volume :=
                hchartTopImageIntegral_eq_baseWeightedIntegral
          _ = topFaceIntegral := hboundaryWeightedBaseIntegral_eq_topFaceIntegral
      -- The chart-local theorem is now reduced to two explicit bridges meeting at one
      -- normalized top-face integral.
      exact hchartIntegral_eq_topFaceIntegral.trans hboundaryFlux_eq_topFaceIntegral.symm
    have nearFieldFlux_ofFiniteCutoffs :
        ∀ s : Finset {x : K // x ∈ t},
          let ρs : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun y ↦
            s.prod (fun b ↦ (1 - χ b y))
          let ψs : EuclideanSpace ℝ (Fin (n + 1)) →
              EuclideanSpace ℝ (Fin (n + 1)) := fun y ↦
            (1 - ρs y) • φ y
          ∫ x in E,
            (∑ i' : Fin (n + 1), fderiv ℝ ψs x (EuclideanSpace.single i' (1 : ℝ)) i')
            ∂(domainMeasure Ω) =
          ∫ x in frontier E,
            inner ℝ (ψs x) (h_boundary.outwardNormal x) ∂μb := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
          -- The empty cutoff family gives the zero near field on both sides.
          simp [μb]
      | @insert a s ha ih =>
          let ρs : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun y ↦
            s.prod (fun b ↦ (1 - χ b y))
          let ψs : EuclideanSpace ℝ (Fin (n + 1)) →
              EuclideanSpace ℝ (Fin (n + 1)) := fun y ↦
            (1 - ρs y) • φ y
          let ψpiece : EuclideanSpace ℝ (Fin (n + 1)) →
              EuclideanSpace ℝ (Fin (n + 1)) := fun y ↦
            (χ a y * ρs y) • φ y
          let ψinsert : EuclideanSpace ℝ (Fin (n + 1)) →
              EuclideanSpace ℝ (Fin (n + 1)) := fun y ↦
            (1 - (insert a s).prod (fun b ↦ (1 - χ b y))) • φ y
          have hinsert_split : ∀ y, ψinsert y = ψs y + ψpiece y := by
            intro y
            have hcoeff :=
              congrArg
                (fun r : ℝ ↦ r • φ y)
                (one_sub_cutoffProduct_insert (χ := χ) ha y)
            simpa [ρs, ψs, ψpiece, ψinsert, add_smul] using hcoeff
          have hρs_cont : ContDiff ℝ 1 ρs := by
            -- The old remainder coefficient stays `C¹` under finite products.
            simpa [ρs] using
              (contDiff_prod (t := s) (f := fun b y ↦ 1 - χ b y) fun b hb ↦
                contDiff_const.sub (hχ_cont b))
          have hψs_cont : ContDiff ℝ 1 ψs := by
            -- The accumulated near field remains `C¹`.
            change ContDiff ℝ 1 (((fun y ↦ 1 - ρs y)) • φ)
            simpa [ρs] using (contDiff_const.sub hρs_cont).smul hφ_cont
          have hψs_compact : HasCompactSupport ψs := by
            -- Compact support persists because the near field is still a scalar multiple of `φ`.
            change HasCompactSupport (((fun y ↦ 1 - ρs y)) • φ)
            simpa [ρs] using hφ_compact.smul_left (f := fun y ↦ 1 - ρs y)
          have hψpiece_data :
              ContDiff ℝ 1 ψpiece ∧
                HasCompactSupport ψpiece ∧
                tsupport ψpiece ⊆
                  insertCoordinateMap (i a.1) '' interior (C a.1 ×ˢ T a.1) := by
            -- Package the new chart piece once before the induction step uses it twice.
            simpa [ρs, ψpiece] using
              cutoffWeightedField_chartSupport hχ_cont hχ_compact hχ_subset hφ_cont a s
          rcases hψpiece_data with ⟨hψpiece_cont, hψpiece_compact, hψpiece_subset⟩
          have hψs_diff : Differentiable ℝ ψs := hψs_cont.differentiable_one
          have hψpiece_diff : Differentiable ℝ ψpiece := hψpiece_cont.differentiable_one
          have hdiv_insert_split :
              ∀ x,
                (∑ i' : Fin (n + 1),
                  fderiv ℝ ψinsert x (EuclideanSpace.single i' (1 : ℝ)) i') =
                (∑ i' : Fin (n + 1),
                  fderiv ℝ ψs x (EuclideanSpace.single i' (1 : ℝ)) i') +
                (∑ i' : Fin (n + 1),
                  fderiv ℝ ψpiece x (EuclideanSpace.single i' (1 : ℝ)) i') := by
            intro x
            have hfd :
                fderiv ℝ ψinsert x = fderiv ℝ ψs x + fderiv ℝ ψpiece x := by
              rw [show ψinsert = fun y ↦ ψs y + ψpiece y by
                    funext y
                    exact hinsert_split y]
              exact fderiv_add (hψs_diff x) (hψpiece_diff x)
            -- Rewrite the raw divergence through linearity of the Fréchet derivative.
            simpa [Finset.sum_add_distrib] using
              congrArg
                (fun A : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ]
                    EuclideanSpace ℝ (Fin (n + 1)) ↦
                  ∑ i' : Fin (n + 1), A (EuclideanSpace.single i' (1 : ℝ)) i')
                hfd
          have hdivs_integrable :
              MeasureTheory.Integrable
                (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦
                  ∑ i' : Fin (n + 1), fderiv ℝ ψs x (EuclideanSpace.single i' (1 : ℝ)) i')
                (domainMeasure Ω) := by
            -- Compact support keeps the old near-field divergence integrable.
            exact rawDivergenceIntegrable hψs_cont hψs_compact
          have hdivpiece_integrable :
              MeasureTheory.Integrable
                (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦
                  ∑ i' : Fin (n + 1), fderiv ℝ ψpiece x (EuclideanSpace.single i' (1 : ℝ)) i')
                (domainMeasure Ω) := by
            -- The new chart piece has the same compact-support divergence integrability.
            exact rawDivergenceIntegrable hψpiece_cont hψpiece_compact
          have hdivs_restrict :
              MeasureTheory.Integrable
                (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦
                  ∑ i' : Fin (n + 1), fderiv ℝ ψs x (EuclideanSpace.single i' (1 : ℝ)) i')
                ((domainMeasure Ω).restrict E) :=
            hdivs_integrable.restrict
          have hdivpiece_restrict :
              MeasureTheory.Integrable
                (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦
                  ∑ i' : Fin (n + 1), fderiv ℝ ψpiece x (EuclideanSpace.single i' (1 : ℝ)) i')
                ((domainMeasure Ω).restrict E) :=
            hdivpiece_integrable.restrict
          have hfluxs_integrable :
              MeasureTheory.IntegrableOn
                (fun x ↦ inner ℝ (ψs x) (h_boundary.outwardNormal x))
                (frontier E) μb := by
            -- The old boundary pairing is integrable on `frontier E`.
            exact boundaryFluxIntegrable_of_continuous_compactSupport
              h_boundary ψs hψs_cont.continuous hψs_compact
          have hfluxpiece_integrable :
              MeasureTheory.IntegrableOn
                (fun x ↦ inner ℝ (ψpiece x) (h_boundary.outwardNormal x))
                (frontier E) μb := by
            -- The new chart-supported piece is likewise integrable on the frontier.
            exact boundaryFluxIntegrable_of_continuous_compactSupport
              h_boundary ψpiece hψpiece_cont.continuous hψpiece_compact
          calc
            ∫ x in E,
                (∑ i' : Fin (n + 1),
                  fderiv ℝ ψinsert x (EuclideanSpace.single i' (1 : ℝ)) i')
                ∂(domainMeasure Ω)
              =
                ∫ x in E,
                  ((∑ i' : Fin (n + 1),
                      fderiv ℝ ψs x (EuclideanSpace.single i' (1 : ℝ)) i') +
                    ∑ i' : Fin (n + 1),
                      fderiv ℝ ψpiece x (EuclideanSpace.single i' (1 : ℝ)) i')
                  ∂(domainMeasure Ω) := by
                    refine MeasureTheory.integral_congr_ae ?_
                    filter_upwards with x
                    exact hdiv_insert_split x
            _ =
                (∫ x in E,
                  (∑ i' : Fin (n + 1),
                    fderiv ℝ ψs x (EuclideanSpace.single i' (1 : ℝ)) i')
                  ∂(domainMeasure Ω)) +
                ∫ x in E,
                  (∑ i' : Fin (n + 1),
                    fderiv ℝ ψpiece x (EuclideanSpace.single i' (1 : ℝ)) i')
                  ∂(domainMeasure Ω) := by
                    rw [MeasureTheory.integral_add hdivs_restrict hdivpiece_restrict]
            _ =
                (∫ x in frontier E,
                  inner ℝ (ψs x) (h_boundary.outwardNormal x) ∂μb) +
                ∫ x in frontier E,
                  inner ℝ (ψpiece x) (h_boundary.outwardNormal x) ∂μb := by
                    rw [show
                      (∫ x in E,
                        (∑ i' : Fin (n + 1),
                          fderiv ℝ ψs x (EuclideanSpace.single i' (1 : ℝ)) i')
                        ∂(domainMeasure Ω)) =
                        ∫ x in frontier E,
                          inner ℝ (ψs x) (h_boundary.outwardNormal x) ∂μb by
                        simpa [ρs, ψs, μb] using ih]
                    rw [localizedGraphBoxFlux_eq_boundary a ψpiece hψpiece_cont
                      hψpiece_compact hψpiece_subset]
            _ =
                ∫ x in frontier E,
                  (inner ℝ (ψs x) (h_boundary.outwardNormal x) +
                    inner ℝ (ψpiece x) (h_boundary.outwardNormal x)) ∂μb := by
                    rw [← MeasureTheory.integral_add hfluxs_integrable hfluxpiece_integrable]
            _ =
                ∫ x in frontier E,
                  inner ℝ (ψinsert x) (h_boundary.outwardNormal x) ∂μb := by
                    refine MeasureTheory.setIntegral_congr_fun isClosed_frontier.measurableSet ?_
                    intro x hx
                    calc
                      inner ℝ (ψs x) (h_boundary.outwardNormal x) +
                          inner ℝ (ψpiece x) (h_boundary.outwardNormal x)
                        = inner ℝ (ψs x + ψpiece x) (h_boundary.outwardNormal x) := by
                            rw [← inner_add_left]
                      _ = inner ℝ (ψinsert x) (h_boundary.outwardNormal x) := by
                            rw [← hinsert_split x]
    -- With the finset induction in place, the owned theorem now reduces to the current near field.
    change
      ∫ x in E,
        (∑ i' : Fin (n + 1),
          fderiv ℝ (fun y ↦ (1 - t.attach.prod (fun b ↦ (1 - χ b y))) • φ y) x
            (EuclideanSpace.single i' (1 : ℝ)) i')
        ∂(domainMeasure Ω) =
      ∫ x in frontier E,
        inner ℝ ((fun y ↦ (1 - t.attach.prod (fun b ↦ (1 - χ b y))) • φ y) x)
          (h_boundary.outwardNormal x) ∂μb
    simpa [μb] using nearFieldFlux_ofFiniteCutoffs t.attach
  calc
    ∫ x in E,
        (∑ i : Fin (n + 1), fderiv ℝ φ x (EuclideanSpace.single i (1 : ℝ)) i)
        ∂(domainMeasure Ω)
      =
        ∫ x in E,
          ((∑ i : Fin (n + 1), fderiv ℝ φFar x (EuclideanSpace.single i (1 : ℝ)) i) +
            ∑ i : Fin (n + 1), fderiv ℝ φNear x (EuclideanSpace.single i (1 : ℝ)) i)
          ∂(domainMeasure Ω) := by
            refine MeasureTheory.integral_congr_ae ?_
            filter_upwards with x
            exact hdiv_split x
    _ =
        (∫ x in E,
          (∑ i : Fin (n + 1), fderiv ℝ φFar x (EuclideanSpace.single i (1 : ℝ)) i)
          ∂(domainMeasure Ω)) +
        ∫ x in E,
          (∑ i : Fin (n + 1), fderiv ℝ φNear x (EuclideanSpace.single i (1 : ℝ)) i)
          ∂(domainMeasure Ω) := by
            rw [MeasureTheory.integral_add hdivFar_restrict hdivNear_restrict]
    _ =
        0 +
        ∫ x in frontier E,
          inner ℝ (φNear x) (h_boundary.outwardNormal x)
            ∂(MeasureTheory.Measure.euclideanHausdorffMeasure n) := by
            rw [offFrontierDivergence_eq_zero h_boundary φFar hφFar_cont hφFar_compact
              hφFar_subset hφFar_frontier_disjoint]
            rw [hnear]
    _ =
        ∫ x in frontier E,
          inner ℝ (φNear x) (h_boundary.outwardNormal x)
            ∂(MeasureTheory.Measure.euclideanHausdorffMeasure n) := by
            simp
    _ =
        ∫ x in frontier E,
          inner ℝ (φ x) (h_boundary.outwardNormal x)
            ∂(MeasureTheory.Measure.euclideanHausdorffMeasure n) := by
            exact hboundary_eq.symm

/-- In successor dimension, the divergence integral over E equals the outward
flux for C¹ compactly supported fields with support in Ω. -/
private theorem indicatorDivergence_eq_boundaryFluxSucc
    {n : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    {E : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (h_boundary : HasC2BoundaryIn Ω E)
    (ψ : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)))
    (hψ_cont : ContDiff ℝ 1 ψ)
    (hψ_compact : HasCompactSupport ψ)
    (hψ_subset : tsupport ψ ⊆ (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))) :
    ∫ x in E,
        (∑ i : Fin (n + 1), fderiv ℝ ψ x (EuclideanSpace.single i (1 : ℝ)) i)
        ∂(domainMeasure Ω) =
      ∫ x in frontier E,
        inner ℝ (ψ x) (h_boundary.outwardNormal x)
          ∂(MeasureTheory.Measure.euclideanHausdorffMeasure n) := by
  let K : Set (EuclideanSpace ℝ (Fin (n + 1))) := frontier E ∩ tsupport ψ
  have hK_compact : IsCompact K := by
    -- The frontier interaction set is compact because `ψ` has compact support.
    simpa [K, Set.inter_comm] using hψ_compact.isCompact.inter_right isClosed_frontier
  have hK_subset : K ⊆ frontier E := by
    -- The localization core really sits on the frontier.
    intro x hx
    exact hx.1
  obtain ⟨χ, U, L, hU_open, hL_compact, hKL, hχ_cont, hχ_compact, hχ_subsetU,
      hL_subsetU, hU_subset, hχ_one, hχ_range, hU_grad⟩ :=
    h_boundary.existsThickFrontierCutoffWithRegularSupport hK_compact hK_subset
  let ψNear : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) := χ • ψ
  let ψFar : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) :=
    (fun x ↦ 1 - χ x) • ψ
  have hsplit : ∀ x, ψ x = ψFar x + ψNear x := by
    -- Split `ψ` into the near-frontier piece and its complementary remainder.
    intro x
    simp [ψFar, ψNear, sub_eq_add_neg, add_smul]
  have hψNear_cont : ContDiff ℝ 1 ψNear := by
    -- Multiplying by the smooth cutoff keeps the near-frontier field `C¹`.
    simpa [ψNear] using hχ_cont.smul hψ_cont
  have hψFar_cont : ContDiff ℝ 1 ψFar := by
    -- The complementary field is also `C¹`.
    simpa [ψFar] using (contDiff_const.sub hχ_cont).smul hψ_cont
  have hψNear_compact : HasCompactSupport ψNear := by
    -- The cutoff support controls the near-frontier piece.
    simpa [ψNear] using hχ_compact.smul_right (f' := ψ)
  have hψFar_compact : HasCompactSupport ψFar := by
    -- Compact support of `ψ` controls the off-frontier remainder.
    simpa [ψFar] using hψ_compact.smul_left (f := fun x ↦ 1 - χ x)
  have hψNear_subsetU : tsupport ψNear ⊆ U := by
    -- The near-frontier piece is supported where the cutoff itself is supported.
    exact (tsupport_smul_subset_left χ ψ).trans hχ_subsetU
  have hψNear_subset :
      tsupport ψNear ⊆ (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) := by
    -- The regular neighborhood lies inside the ambient open set.
    exact hψNear_subsetU.trans hU_subset
  have hψFar_subset :
      tsupport ψFar ⊆ (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) := by
    -- The complementary piece still lives inside the original compact support of `ψ`.
    exact (tsupport_smul_subset_right (fun x ↦ 1 - χ x) ψ).trans hψ_subset
  have hψFar_notMem_tsupport : ∀ x ∈ frontier E, x ∉ tsupport ψFar := by
    intro x hx
    by_cases hxψ : x ∈ tsupport ψ
    · have hxL : x ∈ interior L := hKL ⟨hx, hxψ⟩
      rw [notMem_tsupport_iff_eventuallyEq]
      filter_upwards [isOpen_interior.mem_nhds hxL] with y hy
      have hχy : χ y = 1 := hχ_one (interior_subset hy)
      simp [ψFar, hχy]
    · rw [notMem_tsupport_iff_eventuallyEq] at hxψ
      rw [notMem_tsupport_iff_eventuallyEq]
      filter_upwards [hxψ] with y hy
      simp [ψFar, hy]
  have hψFar_frontier_disjoint : tsupport ψFar ∩ frontier E = ∅ := by
    -- The far piece is now genuinely support-disjoint from the frontier.
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    exact hψFar_notMem_tsupport x hx.2 hx.1
  have hψFar_closure_subsetInterior :
      closure (E ∩ tsupport ψFar) ⊆ interior E := by
    -- The support-separated far piece has a compact core contained entirely in the interior.
    simpa using
      h_boundary.closureInterTsupportSubsetInteriorOfFrontierDisjoint
        (φ := ψFar) hψFar_frontier_disjoint
  have hψFar_diff : Differentiable ℝ ψFar := hψFar_cont.differentiable_one
  have hψNear_diff : Differentiable ℝ ψNear := hψNear_cont.differentiable_one
  have hdiv_split :
      ∀ x,
        (∑ i : Fin (n + 1), fderiv ℝ ψ x (EuclideanSpace.single i (1 : ℝ)) i) =
          (∑ i : Fin (n + 1), fderiv ℝ ψFar x (EuclideanSpace.single i (1 : ℝ)) i) +
            (∑ i : Fin (n + 1), fderiv ℝ ψNear x (EuclideanSpace.single i (1 : ℝ)) i) := by
    intro x
    have hfd :
        fderiv ℝ ψ x = fderiv ℝ ψFar x + fderiv ℝ ψNear x := by
      rw [show ψ = fun y ↦ ψFar y + ψNear y by
            funext y
            exact hsplit y]
      exact fderiv_add (hψFar_diff x) (hψNear_diff x)
    -- Rewrite the divergence through the linearity of the Fréchet derivative.
    simpa [Finset.sum_add_distrib] using
      congrArg
        (fun A : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ]
            EuclideanSpace ℝ (Fin (n + 1)) ↦
          ∑ i : Fin (n + 1), A (EuclideanSpace.single i (1 : ℝ)) i)
        hfd
  have hdivFar_integrable :
      MeasureTheory.Integrable
        (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦
          ∑ i : Fin (n + 1), fderiv ℝ ψFar x (EuclideanSpace.single i (1 : ℝ)) i)
        (domainMeasure Ω) := by
    -- The far-piece divergence remains integrable because the field is `C¹` with compact support.
    exact rawDivergenceIntegrable hψFar_cont hψFar_compact
  have hdivNear_integrable :
      MeasureTheory.Integrable
        (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦
          ∑ i : Fin (n + 1), fderiv ℝ ψNear x (EuclideanSpace.single i (1 : ℝ)) i)
        (domainMeasure Ω) := by
    -- The same compact-support integrability applies to the near-piece divergence.
    exact rawDivergenceIntegrable hψNear_cont hψNear_compact
  have hdivFar_restrict :
      MeasureTheory.Integrable
        (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦
          ∑ i : Fin (n + 1), fderiv ℝ ψFar x (EuclideanSpace.single i (1 : ℝ)) i)
        ((domainMeasure Ω).restrict E) :=
    hdivFar_integrable.restrict
  have hdivNear_restrict :
      MeasureTheory.Integrable
        (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦
          ∑ i : Fin (n + 1), fderiv ℝ ψNear x (EuclideanSpace.single i (1 : ℝ)) i)
        ((domainMeasure Ω).restrict E) :=
    hdivNear_integrable.restrict
  have hboundary_eq :
      ∫ x in frontier E,
        inner ℝ (ψ x) (h_boundary.outwardNormal x)
          ∂(MeasureTheory.Measure.euclideanHausdorffMeasure n) =
      ∫ x in frontier E,
        inner ℝ (ψNear x) (h_boundary.outwardNormal x)
          ∂(MeasureTheory.Measure.euclideanHausdorffMeasure n) := by
    refine MeasureTheory.setIntegral_congr_fun isClosed_frontier.measurableSet ?_
    intro x hx
    have hψFar_zero : ψFar x = 0 := image_eq_zero_of_notMem_tsupport (hψFar_notMem_tsupport x hx)
    -- On the frontier the far piece vanishes, so only the near piece contributes.
    calc
      inner ℝ (ψ x) (h_boundary.outwardNormal x)
        = inner ℝ (ψFar x + ψNear x) (h_boundary.outwardNormal x) := by
            rw [hsplit x]
      _ = inner ℝ (ψNear x) (h_boundary.outwardNormal x) := by
            simp [hψFar_zero]
  calc
    ∫ x in E,
        (∑ i : Fin (n + 1), fderiv ℝ ψ x (EuclideanSpace.single i (1 : ℝ)) i)
        ∂(domainMeasure Ω)
      =
        ∫ x in E,
          ((∑ i : Fin (n + 1), fderiv ℝ ψFar x (EuclideanSpace.single i (1 : ℝ)) i) +
            ∑ i : Fin (n + 1), fderiv ℝ ψNear x (EuclideanSpace.single i (1 : ℝ)) i)
          ∂(domainMeasure Ω) := by
            refine MeasureTheory.integral_congr_ae ?_
            filter_upwards with x
            exact hdiv_split x
    _ =
        (∫ x in E,
          (∑ i : Fin (n + 1), fderiv ℝ ψFar x (EuclideanSpace.single i (1 : ℝ)) i)
          ∂(domainMeasure Ω)) +
        ∫ x in E,
          (∑ i : Fin (n + 1), fderiv ℝ ψNear x (EuclideanSpace.single i (1 : ℝ)) i)
          ∂(domainMeasure Ω) := by
            rw [MeasureTheory.integral_add hdivFar_restrict hdivNear_restrict]
    _ =
        0 +
        ∫ x in frontier E,
          inner ℝ (ψNear x) (h_boundary.outwardNormal x)
            ∂(MeasureTheory.Measure.euclideanHausdorffMeasure n) := by
            rw [offFrontierDivergence_eq_zero h_boundary ψFar hψFar_cont hψFar_compact
              hψFar_subset hψFar_frontier_disjoint]
            rw [regularNeighborhoodFlux_eq_boundary h_boundary hU_open hU_subset hU_grad
              ψNear hψNear_cont hψNear_compact hψNear_subsetU]
    _ =
        ∫ x in frontier E,
          inner ℝ (ψNear x) (h_boundary.outwardNormal x)
            ∂(MeasureTheory.Measure.euclideanHausdorffMeasure n) := by
            simp
    _ =
        ∫ x in frontier E,
          inner ℝ (ψ x) (h_boundary.outwardNormal x)
            ∂(MeasureTheory.Measure.euclideanHausdorffMeasure n) := by
            exact hboundary_eq.symm

/-- The divergence integral of a compactly supported C¹ field supported in Ω equals
its outward flux in codimension-one Euclidean Hausdorff measure. -/
theorem divergence_integral_eq_boundaryFlux
    {d : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    {E : Set (EuclideanSpace ℝ (Fin d))}
    (h_boundary : HasC2BoundaryIn Ω E)
    (ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hψ_cont : ContDiff ℝ 1 ψ)
    (hψ_compact : HasCompactSupport ψ)
    (hψ_subset : tsupport ψ ⊆ (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    ∫ x in E,
        (∑ i : Fin d, fderiv ℝ ψ x (EuclideanSpace.single i (1 : ℝ)) i)
        ∂(domainMeasure Ω) =
      ∫ x in frontier E,
        inner ℝ (ψ x) (h_boundary.outwardNormal x)
          ∂(MeasureTheory.Measure.euclideanHausdorffMeasure (d - 1)) := by
  cases d with
  | zero =>
      have hfrontier : frontier E = ∅ := frontier_eq_empty_of_zeroDim h_boundary
      -- In the degenerate zero-dimensional branch, the divergence sum is empty and the frontier vanishes.
      rw [hfrontier]
      simp
  | succ n =>
      simpa using
        HasC2BoundaryIn.indicatorDivergence_eq_boundaryFluxSucc
          h_boundary ψ hψ_cont hψ_compact hψ_subset

end HasC2BoundaryIn

end VariationalRegularization
