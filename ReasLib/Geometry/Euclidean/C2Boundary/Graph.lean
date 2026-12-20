/-
Integration reference: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, ReasBook, Yifan Bai, Wanli Ma, Zichen Wang
-/

module

public import ReasLib.Geometry.Euclidean.C2Boundary
public import ReasLib.Analysis.InnerProductSpace.EuclideanSpace.CoordinateSplit
public import ReasLib.Analysis.InnerProductSpace.GraphJacobian
public import ReasLib.MeasureTheory.Function.AreaFormula
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Local graphs of regular boundaries

Signed coordinate graphs describe the frontier where a distinguished gradient
coordinate is nonzero. Their surface densities give finite measure on compact frontier pieces.
-/

public section

noncomputable section

open MeasureTheory EuclideanSpace
open scoped ENNReal

namespace VariationalRegularization

/-- The image of a compact convex base set under a fixed-coordinate `C¹` graph map
in ambient dimension `n + 1` has finite `n`-dimensional Hausdorff measure. -/
private lemma graphImage_hausdorffMeasure_ne_top
    {n : ℕ}
    {i : Fin (n + 1)}
    {C : Set (EuclideanSpace ℝ (Fin n))}
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hC_convex : Convex ℝ C)
    (hC_compact : IsCompact C)
    (hψ_cont : ContDiffOn ℝ 1 ψ C) :
    (MeasureTheory.Measure.hausdorffMeasure (n : ℝ))
      ((fun z : EuclideanSpace ℝ (Fin n) ↦ EuclideanSpace.insertCoordinateMap i (z, ψ z)) '' C) ≠ ⊤ := by
  let graphMap : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) × ℝ := fun z ↦ (z, ψ z)
  obtain ⟨K, hψ_lipschitz⟩ :=
    hψ_cont.exists_lipschitzOnWith (by norm_num) hC_convex hC_compact
  have hgraph_lipschitz : LipschitzOnWith (max 1 K) graphMap C := by
    -- The product graph is Lipschitz because the identity and `ψ` are both Lipschitz on `C`.
    simpa [graphMap] using
      (LipschitzWith.id.lipschitzOnWith (s := C)).prodMk hψ_lipschitz
  have hbase_ne_top :
      (MeasureTheory.Measure.hausdorffMeasure (n : ℝ)) C ≠ ⊤ := by
    -- Compact subsets of Euclidean space have finite Hausdorff measure in the ambient dimension.
    exact hC_compact.measure_lt_top.ne
  have hgraphImage_ne_top :
      (MeasureTheory.Measure.hausdorffMeasure (n : ℝ)) (graphMap '' C) ≠ ⊤ := by
    have himage_le :=
      hgraph_lipschitz.hausdorffMeasure_image_le (d := (n : ℝ))
        (show 0 ≤ (n : ℝ) by exact_mod_cast Nat.zero_le n)
    refine ne_of_lt <| lt_of_le_of_lt himage_le ?_
    exact ENNReal.mul_lt_top
      (ENNReal.rpow_lt_top_of_nonneg (show 0 ≤ (n : ℝ) by exact_mod_cast Nat.zero_le n) (by simp))
      hbase_ne_top.lt_top
  have himage_eq :
      EuclideanSpace.insertCoordinateMap i '' (graphMap '' C) =
        ((fun z : EuclideanSpace ℝ (Fin n) ↦ EuclideanSpace.insertCoordinateMap i (z, ψ z)) '' C) := by
    -- Reassociate the graph image so the bundled insertion map acts on the outside once.
    simpa [graphMap, Function.comp] using
      (Set.image_image (EuclideanSpace.insertCoordinateMap i) graphMap C)
  set L := ‖EuclideanSpace.insertCoordinateMap i‖₊
  have himage_le :=
    (EuclideanSpace.insertCoordinateMap_lipschitz i).hausdorffMeasure_image_le
      (d := (n : ℝ))
      (show 0 ≤ (n : ℝ) by exact_mod_cast Nat.zero_le n)
      (graphMap '' C)
  have himage_le' :
      (MeasureTheory.Measure.hausdorffMeasure (n : ℝ))
          ((fun z : EuclideanSpace ℝ (Fin n) ↦ EuclideanSpace.insertCoordinateMap i (z, ψ z)) '' C) ≤
        ↑‖EuclideanSpace.insertCoordinateMap i‖₊ ^ (n : ℝ) *
          (MeasureTheory.Measure.hausdorffMeasure (n : ℝ)) (graphMap '' C) := by
    simpa [himage_eq] using himage_le
  refine ne_of_lt <| lt_of_le_of_lt himage_le' ?_
  simpa [L] using
    (ENNReal.mul_lt_top
      (ENNReal.rpow_lt_top_of_nonneg
        (show 0 ≤ (n : ℝ) by exact_mod_cast Nat.zero_le n)
        (by simp))
      hgraphImage_ne_top.lt_top)

/-- The image of a compact convex base set under a fixed-coordinate `C¹` graph map
in ambient dimension `n + 1` has finite normalized `n`-dimensional Euclidean
Hausdorff measure. -/
lemma graphImage_surfaceMeasure_ne_top
    {n : ℕ}
    {i : Fin (n + 1)}
    {C : Set (EuclideanSpace ℝ (Fin n))}
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hC_convex : Convex ℝ C)
    (hC_compact : IsCompact C)
    (hψ_cont : ContDiffOn ℝ 1 ψ C) :
    (MeasureTheory.Measure.euclideanHausdorffMeasure n)
      ((fun z : EuclideanSpace ℝ (Fin n) ↦ EuclideanSpace.insertCoordinateMap i (z, ψ z)) '' C) ≠ ⊤ := by
  have hhausdorff_ne_top :
      (MeasureTheory.Measure.hausdorffMeasure (n : ℝ))
        ((fun z : EuclideanSpace ℝ (Fin n) ↦ EuclideanSpace.insertCoordinateMap i (z, ψ z)) '' C) ≠ ⊤ :=
    graphImage_hausdorffMeasure_ne_top hC_convex hC_compact hψ_cont
  rw [MeasureTheory.Measure.euclideanHausdorffMeasure_def, MeasureTheory.Measure.smul_apply]
  exact ENNReal.nnreal_smul_ne_top hhausdorff_ne_top

namespace HasC2BoundaryIn

/-- Differentiating the defining function along the
inserted scalar direction reads off the distinguished gradient coordinate. -/
private lemma fderiv_definingFunction_insertCoordinateMap_zero
    {n : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    {E : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (h_boundary : HasC2BoundaryIn Ω E)
    (i : Fin (n + 1))
    (x : EuclideanSpace ℝ (Fin (n + 1)))
    (t : ℝ) :
    fderiv ℝ h_boundary.boundary.definingFunction x
        (EuclideanSpace.insertCoordinateMap i (0, t)) =
      gradient h_boundary.boundary.definingFunction x i * t := by
  -- Transport the inserted scalar direction to the ambient basis vector and then use linearity.
  rw [insertCoordinateMap_zero_eq_single i t]
  have hsingle_smul :
      EuclideanSpace.single i t = t • EuclideanSpace.single i (1 : ℝ) := by
    ext j
    by_cases hj : j = i
    · subst hj
      simp [EuclideanSpace.single]
    · simp [EuclideanSpace.single, hj]
  rw [hsingle_smul, map_smul]
  have hcoord :
      fderiv ℝ h_boundary.boundary.definingFunction x
          (EuclideanSpace.single i (1 : ℝ)) =
        gradient h_boundary.boundary.definingFunction x i := by
    -- Evaluating the Fréchet derivative on the `i`th basis vector extracts the `i`th gradient coordinate.
    rw [← toDual_gradient
      (𝕜 := ℝ) (F := EuclideanSpace ℝ (Fin (n + 1)))
      (f := h_boundary.boundary.definingFunction) (x := x)]
    simpa using
      (EuclideanSpace.inner_single_right i (1 : ℝ)
        (gradient h_boundary.boundary.definingFunction x))
  calc
    t •
        fderiv ℝ h_boundary.boundary.definingFunction x
          (EuclideanSpace.single i (1 : ℝ))
      = t • gradient h_boundary.boundary.definingFunction x i := by
          rw [hcoord]
    _ = gradient h_boundary.boundary.definingFunction x i * t := by
          simp [smul_eq_mul, mul_comm]

/-- Differentiating the defining function along an inserted
base direction reads off the corresponding ambient gradient coordinate. -/
private lemma fderiv_definingFunction_insertCoordinateMap_single_zero
    {n : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    {E : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (h_boundary : HasC2BoundaryIn Ω E)
    (i : Fin (n + 1))
    (x : EuclideanSpace ℝ (Fin (n + 1)))
    (j : Fin n)
    (t : ℝ) :
    fderiv ℝ h_boundary.boundary.definingFunction x
        (EuclideanSpace.insertCoordinateMap i
          ((EuclideanSpace.single j t : EuclideanSpace ℝ (Fin n)), 0)) =
      gradient h_boundary.boundary.definingFunction x (i.succAbove j) * t := by
  -- Transport the inserted base direction to the ambient basis vector and then use linearity.
  rw [insertCoordinateMap_single_zero_eq_single_succAbove i j t]
  have hsingle_smul :
      EuclideanSpace.single (i.succAbove j) t =
        t • EuclideanSpace.single (i.succAbove j) (1 : ℝ) := by
    ext k
    by_cases hk : k = i.succAbove j
    · subst hk
      simp [EuclideanSpace.single]
    · simp [EuclideanSpace.single, hk]
  rw [hsingle_smul, map_smul]
  have hcoord :
      fderiv ℝ h_boundary.boundary.definingFunction x
          (EuclideanSpace.single (i.succAbove j) (1 : ℝ)) =
        gradient h_boundary.boundary.definingFunction x (i.succAbove j) := by
    -- Evaluating on the ambient basis vector extracts the matching gradient coordinate.
    rw [← toDual_gradient
      (𝕜 := ℝ) (F := EuclideanSpace ℝ (Fin (n + 1)))
      (f := h_boundary.boundary.definingFunction) (x := x)]
    simpa using
      (EuclideanSpace.inner_single_right (i.succAbove j) (1 : ℝ)
        (gradient h_boundary.boundary.definingFunction x))
  calc
    t •
        fderiv ℝ h_boundary.boundary.definingFunction x
          (EuclideanSpace.single (i.succAbove j) (1 : ℝ))
      = t • gradient h_boundary.boundary.definingFunction x (i.succAbove j) := by
          rw [hcoord]
    _ = gradient h_boundary.boundary.definingFunction x (i.succAbove j) * t := by
          simp [smul_eq_mul, mul_comm]

/-- One fixed-coordinate regular frontier point admits
an ambient compact core whose frontier lies in a single `C¹` graph image over
the complementary coordinates. -/
lemma fixedCoordinateFrontierGraphCore
    {n : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    {E : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (h_boundary : HasC2BoundaryIn Ω E)
    (i : Fin (n + 1))
    {U : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hU_open : IsOpen U)
    (hU_subset : U ⊆ (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (hU_grad : ∀ x ∈ U, gradient h_boundary.boundary.definingFunction x i ≠ 0)
    {x₀ : EuclideanSpace ℝ (Fin (n + 1))}
    (hx₀ : x₀ ∈ frontier E ∩ U) :
    ∃ L : Set (EuclideanSpace ℝ (Fin (n + 1))),
      ∃ C : Set (EuclideanSpace ℝ (Fin n)),
      ∃ ψ : EuclideanSpace ℝ (Fin n) → ℝ,
        IsCompact L ∧
        x₀ ∈ interior L ∧
        L ⊆ U ∧
        IsCompact C ∧
        Convex ℝ C ∧
        ContDiffOn ℝ 1 ψ C ∧
        frontier E ∩ L ⊆
          ((fun z : EuclideanSpace ℝ (Fin n) ↦
              EuclideanSpace.insertCoordinateMap i (z, ψ z)) '' C) := by
  let f := h_boundary.boundary.definingFunction
  let u₀ := EuclideanSpace.removeCoordinateMap i x₀
  let F : EuclideanSpace ℝ (Fin n) × ℝ → ℝ :=
    f ∘ EuclideanSpace.insertCoordinateMap i
  have hx₀_front : x₀ ∈ frontier E := hx₀.1
  have hx₀Ω : x₀ ∈ (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) := hU_subset hx₀.2
  have hx₀_zero : f x₀ = 0 := by
    -- Frontier points are exactly the zero set of the defining function.
    have hx₀_front' : x₀ ∈ frontier E := hx₀.1
    rw [h_boundary.boundary.frontier_eq_zeroSet] at hx₀_front'
    exact hx₀_front'.2
  have hu₀_insert : EuclideanSpace.insertCoordinateMap i u₀ = x₀ := by
    -- The fixed-coordinate charts are inverse at the chosen frontier point.
    simpa [u₀] using EuclideanSpace.insertCoordinateMap_removeCoordinateMap i x₀
  have hF_u₀_zero : F u₀ = 0 := by
    -- The pulled-back defining function also vanishes at the frontier base point.
    simpa [F, hu₀_insert] using hx₀_zero
  have hF_contDiffAt : ContDiffAt ℝ 2 F u₀ := by
    have hf_contDiffAt : ContDiffAt ℝ 2 f x₀ := by
      -- Restrict the ambient `C²` defining function to the frontier base point.
      exact h_boundary.boundary.contDiffOn_definingFunction.contDiffAt (Ω.2.mem_nhds hx₀Ω)
    have hf_insert_contDiffAt : ContDiffAt ℝ 2 f (EuclideanSpace.insertCoordinateMap i u₀) := by
      simpa [hu₀_insert] using hf_contDiffAt
    -- Compose the defining function with the fixed-coordinate insertion chart.
    simpa [F, f] using
      hf_insert_contDiffAt.comp u₀ (EuclideanSpace.contDiff_insertCoordinateMap i).contDiffAt
  have hF_fderiv_eq :
      fderiv ℝ F u₀ = fderiv ℝ f x₀ ∘L EuclideanSpace.insertCoordinateMap i := by
    have hf_hasFDerivAt : HasFDerivAt f (fderiv ℝ f x₀) x₀ := by
      -- The defining function is differentiable at the frontier base point.
      exact ((h_boundary.boundary.contDiffOn_definingFunction.contDiffAt
        (Ω.2.mem_nhds hx₀Ω)).differentiableAt (by norm_num)).hasFDerivAt
    have hf_insert_hasFDerivAt :
        HasFDerivAt f (fderiv ℝ f x₀) (EuclideanSpace.insertCoordinateMap i u₀) := by
      simpa [hu₀_insert] using hf_hasFDerivAt
    have hcomp :
        HasFDerivAt F (fderiv ℝ f x₀ ∘L EuclideanSpace.insertCoordinateMap i) u₀ := by
      -- Chain the defining-function derivative with the linear chart insertion.
      simpa [F, f] using
        hf_insert_hasFDerivAt.comp u₀ (EuclideanSpace.insertCoordinateMap i).hasFDerivAt
    exact hcomp.fderiv
  have hF_inr_eq :
      fderiv ℝ F u₀ ∘L ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin n)) ℝ =
        ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (gradient f x₀ i) := by
    apply ContinuousLinearMap.ext
    intro t
    -- Evaluate the partial derivative in the scalar direction and rewrite it through the gradient.
    calc
      (fderiv ℝ F u₀ ∘L ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin n)) ℝ) t
        = fderiv ℝ f x₀ (EuclideanSpace.insertCoordinateMap i (0, t)) := by
            simp [hF_fderiv_eq]
      _ = gradient f x₀ i * t := by
            simpa [f] using
              HasC2BoundaryIn.fderiv_definingFunction_insertCoordinateMap_zero
                h_boundary i x₀ t
      _ =
          (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (gradient f x₀ i)) t := by
            simp [ContinuousLinearMap.smulRight_apply, mul_comm]
  have hgrad_ne : gradient f x₀ i ≠ 0 := hU_grad x₀ hx₀.2
  have hF_inr_invertible :
      (fderiv ℝ F u₀ ∘L ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin n)) ℝ).IsInvertible := by
    let g : ℝ →L[ℝ] ℝ :=
      ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) ((gradient f x₀ i)⁻¹)
    have hsmul_invertible :
        (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (gradient f x₀ i)).IsInvertible := by
      refine ContinuousLinearMap.IsInvertible.of_inverse (g := g) ?_ ?_
      · ext t
        simp [g, ContinuousLinearMap.smulRight_apply, mul_assoc, hgrad_ne, mul_comm, mul_left_comm]
      · ext t
        simp [g, ContinuousLinearMap.smulRight_apply, mul_assoc, hgrad_ne, mul_comm, mul_left_comm]
    simpa [hF_inr_eq] using hsmul_invertible
  let ψ := hF_contDiffAt.implicitFunction (pn := by norm_num) hF_inr_invertible
  have hψ_self : ψ u₀.1 = u₀.2 := by
    -- The implicit function passes through the original frontier point.
    simpa [ψ, u₀] using
      hF_contDiffAt.implicitFunction_apply_self (pn := by norm_num) hF_inr_invertible
  have hψ_contDiffAt : ContDiffAt ℝ 1 ψ u₀.1 := by
    -- The implicit chart inherits `C¹` regularity from the defining equation.
    exact
      (hF_contDiffAt.contDiffAt_implicitFunction (pn := by norm_num) hF_inr_invertible).of_le
        (by norm_num)
  obtain ⟨Bψ, hBψ_nhds, hψ_contDiffOn⟩ :=
    hψ_contDiffAt.contDiffOn (m := 1) le_rfl (by simp)
  have hgraphEq_nhds :
      {p : EuclideanSpace ℝ (Fin n) × ℝ | F p = 0 ↔ ψ p.1 = p.2} ∈ nhds u₀ := by
    -- Near `u₀`, the zero set of `F` is exactly the graph of the implicit function.
    filter_upwards
        [hF_contDiffAt.eventually_apply_eq_iff_implicitFunction
          (pn := by norm_num) hF_inr_invertible] with p hp
    simpa [hF_u₀_zero]
      using hp
  have hpreimageU_nhds :
      EuclideanSpace.insertCoordinateMap i ⁻¹' U ∈ nhds u₀ := by
    -- Keep the local graph patch inside the original regular neighborhood `U`.
    have hpreimageU_open :
        IsOpen (EuclideanSpace.insertCoordinateMap i ⁻¹' U) := by
      exact hU_open.preimage (EuclideanSpace.insertCoordinateMap i).continuous
    have hu₀_mem_preimageU : u₀ ∈ EuclideanSpace.insertCoordinateMap i ⁻¹' U := by
      change EuclideanSpace.insertCoordinateMap i u₀ ∈ U
      simpa [hu₀_insert] using hx₀.2
    exact hpreimageU_open.mem_nhds hu₀_mem_preimageU
  have hprod_nhds :
      ({p : EuclideanSpace ℝ (Fin n) × ℝ | F p = 0 ↔ ψ p.1 = p.2} ∩
        EuclideanSpace.insertCoordinateMap i ⁻¹' U) ∈ nhds u₀ := by
    exact Filter.inter_mem hgraphEq_nhds hpreimageU_nhds
  obtain ⟨s, hs_nhds, t, ht_nhds, hst_subset⟩ :=
    mem_nhds_prod_iff.mp hprod_nhds
  have hst_graph :
      s ×ˢ t ⊆ {p : EuclideanSpace ℝ (Fin n) × ℝ | F p = 0 ↔ ψ p.1 = p.2} := by
    intro p hp
    exact (hst_subset hp).1
  have hst_preimageU :
      s ×ˢ t ⊆ EuclideanSpace.insertCoordinateMap i ⁻¹' U := by
    intro p hp
    exact (hst_subset hp).2
  obtain ⟨r₁, hr₁_pos, hr₁_subset⟩ :=
    Metric.mem_nhds_iff.mp
      (show s ∩ Bψ ∈ nhds u₀.1 from Filter.inter_mem hs_nhds hBψ_nhds)
  obtain ⟨r₂, hr₂_pos, hr₂_subset⟩ := Metric.mem_nhds_iff.mp ht_nhds
  have hball_subset_s : Metric.ball u₀.1 r₁ ⊆ s := by
    intro z hz
    exact (hr₁_subset hz).1
  have hball_subset_Bψ : Metric.ball u₀.1 r₁ ⊆ Bψ := by
    intro z hz
    exact (hr₁_subset hz).2
  let C : Set (EuclideanSpace ℝ (Fin n)) := Metric.closedBall u₀.1 (r₁ / 2)
  let T : Set ℝ := Metric.closedBall u₀.2 (r₂ / 2)
  let L : Set (EuclideanSpace ℝ (Fin (n + 1))) :=
    EuclideanSpace.insertCoordinateMap i '' (C ×ˢ T)
  have hhalf_r₁ : r₁ / 2 < r₁ := by linarith
  have hhalf_r₂ : r₂ / 2 < r₂ := by linarith
  have hC_subset_s : C ⊆ s := by
    intro z hz
    exact hball_subset_s (Metric.closedBall_subset_ball hhalf_r₁ hz)
  have hC_subset_Bψ : C ⊆ Bψ := by
    intro z hz
    exact hball_subset_Bψ (Metric.closedBall_subset_ball hhalf_r₁ hz)
  have hT_subset_t : T ⊆ t := by
    intro τ hτ
    exact hr₂_subset (Metric.closedBall_subset_ball hhalf_r₂ hτ)
  have hCT_subset :
      C ×ˢ T ⊆ s ×ˢ t := Set.prod_mono hC_subset_s hT_subset_t
  have hL_compact : IsCompact L := by
    -- The ambient compact core is the image of a compact product box under a linear chart.
    exact (isCompact_closedBall u₀.1 (r₁ / 2)).prod (isCompact_closedBall u₀.2 (r₂ / 2))
      |>.image (EuclideanSpace.insertCoordinateMap i).continuous
  have hu₀_mem_interiorC : u₀.1 ∈ interior C := by
    -- The base point lies in the interior of the compact base closed ball.
    have hr₁_half_pos : 0 < r₁ / 2 := by linarith
    rw [mem_interior_iff_mem_nhds]
    exact Metric.closedBall_mem_nhds u₀.1 hr₁_half_pos
  have hu₀_mem_interiorT : u₀.2 ∈ interior T := by
    -- The scalar coordinate also lies in the interior of its compact closed interval.
    have hr₂_half_pos : 0 < r₂ / 2 := by linarith
    rw [mem_interior_iff_mem_nhds]
    exact Metric.closedBall_mem_nhds u₀.2 hr₂_half_pos
  have hu₀_mem_interiorProd : u₀ ∈ interior (C ×ˢ T) := by
    -- Product interiors split coordinatewise for the compact box.
    rw [interior_prod_eq]
    exact ⟨hu₀_mem_interiorC, hu₀_mem_interiorT⟩
  obtain ⟨e, he⟩ := EuclideanSpace.insertCoordinateMap_isInvertible i
  have he_fun :
      ∀ p : EuclideanSpace ℝ (Fin n) × ℝ,
        e p = EuclideanSpace.insertCoordinateMap i p := by
    intro p
    simpa using congrArg
      (fun m : EuclideanSpace ℝ (Fin n) × ℝ →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) => m p) he
  have hx₀_mem_openImage : x₀ ∈ e '' interior (C ×ˢ T) := by
    refine ⟨u₀, hu₀_mem_interiorProd, ?_⟩
    have he_u₀ : e u₀ = EuclideanSpace.insertCoordinateMap i u₀ := by
      exact he_fun u₀
    rw [he_u₀]
    simpa [u₀] using EuclideanSpace.insertCoordinateMap_removeCoordinateMap i x₀
  have hOpenImage_subset_L : e '' interior (C ×ˢ T) ⊆ L := by
    intro y hy
    rcases hy with ⟨p, hp, rfl⟩
    have he_p : e p = EuclideanSpace.insertCoordinateMap i p := by
      exact he_fun p
    exact ⟨p, interior_subset hp, he_p.symm⟩
  have hx₀_mem_interiorL : x₀ ∈ interior L := by
    -- Transport the interior product box through the linear equivalence to get interior in `L`.
    rw [mem_interior_iff_mem_nhds]
    exact Filter.mem_of_superset ((e.isOpenMap _ isOpen_interior).mem_nhds hx₀_mem_openImage)
      hOpenImage_subset_L
  have hL_subsetU : L ⊆ U := by
    intro y hy
    rcases hy with ⟨p, hp, rfl⟩
    exact hst_preimageU (hCT_subset hp)
  have hψ_contDiffOn_C : ContDiffOn ℝ 1 ψ C := hψ_contDiffOn.mono hC_subset_Bψ
  have hfrontier_graph :
      frontier E ∩ L ⊆
        ((fun z : EuclideanSpace ℝ (Fin n) ↦
            EuclideanSpace.insertCoordinateMap i (z, ψ z)) '' C) := by
    intro y hy
    rcases hy.2 with ⟨p, hp, rfl⟩
    have hp_graph : p ∈ {q : EuclideanSpace ℝ (Fin n) × ℝ | F q = 0 ↔ ψ q.1 = q.2} := by
      exact hst_graph (hCT_subset hp)
    have hp_zero : F p = 0 := by
      -- Frontier points on the local core still satisfy the defining equation `f = 0`.
      have hfront' :
          EuclideanSpace.insertCoordinateMap i p ∈
            {x | x ∈ (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) ∧ f x = 0} := by
        simpa [h_boundary.boundary.frontier_eq_zeroSet] using hy.1
      simpa [F, f] using hfront'.2
    refine ⟨p.1, hp.1, ?_⟩
    -- Replace the scalar coordinate by the implicit graph value on the zero set.
    simp [hp_graph.mp hp_zero]
  refine ⟨L, C, ψ, hL_compact, hx₀_mem_interiorL, hL_subsetU, ?_, ?_, hψ_contDiffOn_C,
    hfrontier_graph⟩
  · simpa [C] using isCompact_closedBall u₀.1 (r₁ / 2)
  · simpa [C] using convex_closedBall u₀.1 (r₁ / 2)

/-- At a point where a continuous scalar field is nonzero on
an open set, one can orient the field by a sign `σ ∈ {1, -1}` so that `σ * g`
stays strictly positive on a smaller open neighborhood. -/
private lemma existsSignedNeighborhood_mul_pos
    {d : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin d))}
    (hU_open : IsOpen U)
    {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg_cont : ContinuousOn g U)
    {x₀ : EuclideanSpace ℝ (Fin d)}
    (hx₀ : x₀ ∈ U)
    (hgx₀ : g x₀ ≠ 0) :
    ∃ σ : ℝ,
      (σ = 1 ∨ σ = -1) ∧
      ∃ W : Set (EuclideanSpace ℝ (Fin d)),
        IsOpen W ∧
        x₀ ∈ W ∧
        W ⊆ U ∧
        ∀ x ∈ W, 0 < σ * g x := by
  let σ : ℝ := if 0 < g x₀ then 1 else -1
  have hσ_cases : σ = 1 ∨ σ = -1 := by
    by_cases hpos : 0 < g x₀
    · left
      simp [σ, hpos]
    · right
      simp [σ, hpos]
  have hσ_mul_x₀ : 0 < σ * g x₀ := by
    by_cases hpos : 0 < g x₀
    · rw [show σ = 1 by simp [σ, hpos]]
      simpa using hpos
    · have hneg : g x₀ < 0 := by
        rcases lt_or_gt_of_ne hgx₀ with hlt | hgt
        · exact hlt
        · exact False.elim (hpos hgt)
      rw [show σ = -1 by simp [σ, hpos]]
      nlinarith
  have hσg_contAt : ContinuousAt (fun x : EuclideanSpace ℝ (Fin d) ↦ σ * g x) x₀ := by
    exact
      (continuousAt_const.mul
        (hg_cont.continuousAt (hU_open.mem_nhds hx₀)))
  let W : Set (EuclideanSpace ℝ (Fin d)) := U ∩ {x | 0 < σ * g x}
  have hW_mem : W ∈ nhds x₀ := by
    have hpos_mem :
        {x : EuclideanSpace ℝ (Fin d) | 0 < σ * g x} ∈ nhds x₀ := by
      exact hσg_contAt.preimage_mem_nhds (Ioi_mem_nhds hσ_mul_x₀)
    exact Filter.inter_mem (hU_open.mem_nhds hx₀) hpos_mem
  obtain ⟨W', hW'_subset, hW'_open, hx₀W'⟩ := mem_nhds_iff.mp hW_mem
  refine ⟨σ, hσ_cases, W', hW'_open, hx₀W', ?_, ?_⟩
  · intro x hx
    exact (hW'_subset hx).1
  · intro x hx
    exact (hW'_subset hx).2

/-- One fixed-coordinate regular frontier point admits a compact
graph core on which the distinguished gradient coordinate has a fixed positive sign after
choosing `σ ∈ {1, -1}`. -/
lemma fixedCoordinateSignedGraphCore
    {n : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    {E : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (h_boundary : HasC2BoundaryIn Ω E)
    (i : Fin (n + 1))
    {U : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hU_open : IsOpen U)
    (hU_subset : U ⊆ (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (hU_grad : ∀ x ∈ U, gradient h_boundary.boundary.definingFunction x i ≠ 0)
    {x₀ : EuclideanSpace ℝ (Fin (n + 1))}
    (hx₀ : x₀ ∈ frontier E ∩ U) :
    ∃ σ : ℝ,
      ∃ L : Set (EuclideanSpace ℝ (Fin (n + 1))),
      ∃ C : Set (EuclideanSpace ℝ (Fin n)),
      ∃ ψ : EuclideanSpace ℝ (Fin n) → ℝ,
        (σ = 1 ∨ σ = -1) ∧
        IsCompact L ∧
        x₀ ∈ interior L ∧
        L ⊆ U ∧
        IsCompact C ∧
        Convex ℝ C ∧
        ContDiffOn ℝ 1 ψ C ∧
        frontier E ∩ L ⊆
          ((fun z : EuclideanSpace ℝ (Fin n) ↦
              EuclideanSpace.insertCoordinateMap i (z, ψ z)) '' C) ∧
        ∀ x ∈ L, 0 < σ * gradient h_boundary.boundary.definingFunction x i := by
  obtain ⟨L₀, C, ψ, hL₀_compact, hx₀L₀, hL₀_subset, hC_compact, hC_convex, hψ_cont, hgraph⟩ :=
    fixedCoordinateFrontierGraphCore h_boundary i hU_open hU_subset hU_grad hx₀
  have hgrad_cont :
      ContinuousOn
        (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦
          gradient h_boundary.boundary.definingFunction x i)
        U := by
    -- The distinguished gradient coordinate is continuous on the regular patch `U`.
    exact
      (PiLp.continuous_apply (p := 2) (β := fun _ : Fin (n + 1) => ℝ) i).comp_continuousOn
        ((h_boundary.contDiffOn_gradient hU_open hU_subset).continuousOn)
  obtain ⟨σ, hσ_cases, W, hW_open, hx₀W, hW_subset, hW_pos⟩ :=
    existsSignedNeighborhood_mul_pos hU_open hgrad_cont hx₀.2 (hU_grad x₀ hx₀.2)
  let W' : Set (EuclideanSpace ℝ (Fin (n + 1))) := W ∩ interior L₀
  have hW'_open : IsOpen W' := hW_open.inter isOpen_interior
  have hx₀W' : x₀ ∈ W' := ⟨hx₀W, hx₀L₀⟩
  have hx₀_subsetW' :
      ({x₀} : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆ W' := by
    intro y hy
    have hy_eq : y = x₀ := by simpa using hy
    simpa [hy_eq] using hx₀W'
  obtain ⟨L, hL_compact, hx₀L, hLW'⟩ :=
    exists_compact_between isCompact_singleton hW'_open hx₀_subsetW'
  refine ⟨σ, L, C, ψ, hσ_cases, hL_compact, hx₀L (by simp), ?_, hC_compact, hC_convex,
    hψ_cont, ?_, ?_⟩
  · intro x hx
    exact hW_subset (hLW' hx).1
  · intro x hx
    exact hgraph ⟨hx.1, interior_subset (hLW' hx.2).2⟩
  · intro x hx
    exact hW_pos x (hLW' hx).1

/-- One fixed-coordinate regular frontier point admits a compact
product box in the split coordinates on which the zero set is exactly the graph of a `C¹`
function and the distinguished gradient coordinate has a fixed sign. -/
lemma fixedCoordinateSignedGraphBox
    {n : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    {E : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (h_boundary : HasC2BoundaryIn Ω E)
    (i : Fin (n + 1))
    {U : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hU_open : IsOpen U)
    (hU_subset : U ⊆ (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (hU_grad : ∀ x ∈ U, gradient h_boundary.boundary.definingFunction x i ≠ 0)
    {x₀ : EuclideanSpace ℝ (Fin (n + 1))}
    (hx₀ : x₀ ∈ frontier E ∩ U) :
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
        removeCoordinateMap i x₀ ∈ interior (C ×ˢ T) ∧
        insertCoordinateMap i '' (C ×ˢ T) ⊆ U ∧
        (∀ p ∈ C ×ˢ T,
          h_boundary.boundary.definingFunction (insertCoordinateMap i p) = 0 ↔
            ψ p.1 = p.2) ∧
        ∀ p ∈ C ×ˢ T,
          0 < σ * gradient h_boundary.boundary.definingFunction (insertCoordinateMap i p) i := by
  let f := h_boundary.boundary.definingFunction
  let u₀ := removeCoordinateMap i x₀
  let F : EuclideanSpace ℝ (Fin n) × ℝ → ℝ := f ∘ insertCoordinateMap i
  have hx₀Ω : x₀ ∈ (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) := hU_subset hx₀.2
  have hx₀_zero : f x₀ = 0 := by
    -- Frontier points lie on the zero set of the defining function.
    have hx₀_front' : x₀ ∈ frontier E := hx₀.1
    rw [h_boundary.boundary.frontier_eq_zeroSet] at hx₀_front'
    exact hx₀_front'.2
  have hu₀_insert : insertCoordinateMap i u₀ = x₀ := by
    -- The fixed-coordinate insertion chart recovers the original frontier point.
    simpa [u₀] using insertCoordinateMap_removeCoordinateMap i x₀
  have hF_u₀_zero : F u₀ = 0 := by
    -- The pulled-back defining function also vanishes at the base point.
    simpa [F, hu₀_insert] using hx₀_zero
  have hgrad_cont :
      ContinuousOn
        (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦
          gradient h_boundary.boundary.definingFunction x i)
        U := by
    -- The distinguished gradient coordinate is continuous on the regular patch.
    exact
      (PiLp.continuous_apply (p := 2) (β := fun _ : Fin (n + 1) => ℝ) i).comp_continuousOn
        ((h_boundary.contDiffOn_gradient hU_open hU_subset).continuousOn)
  obtain ⟨σ, hσ_cases, W, hW_open, hx₀W, hW_subset, hW_pos⟩ :=
    existsSignedNeighborhood_mul_pos hU_open hgrad_cont hx₀.2 (hU_grad x₀ hx₀.2)
  have hF_contDiffAt : ContDiffAt ℝ 2 F u₀ := by
    have hf_contDiffAt : ContDiffAt ℝ 2 f x₀ := by
      -- Restrict the ambient `C²` defining function to the chosen frontier point.
      exact h_boundary.boundary.contDiffOn_definingFunction.contDiffAt (Ω.2.mem_nhds hx₀Ω)
    have hf_insert_contDiffAt : ContDiffAt ℝ 2 f (insertCoordinateMap i u₀) := by
      simpa [hu₀_insert] using hf_contDiffAt
    -- Compose the defining function with the fixed-coordinate insertion chart.
    simpa [F, f] using
      hf_insert_contDiffAt.comp u₀ (contDiff_insertCoordinateMap i).contDiffAt
  have hF_fderiv_eq :
      fderiv ℝ F u₀ = fderiv ℝ f x₀ ∘L insertCoordinateMap i := by
    have hf_hasFDerivAt : HasFDerivAt f (fderiv ℝ f x₀) x₀ := by
      -- The defining function is differentiable at the frontier base point.
      exact ((h_boundary.boundary.contDiffOn_definingFunction.contDiffAt
        (Ω.2.mem_nhds hx₀Ω)).differentiableAt (by norm_num)).hasFDerivAt
    have hf_insert_hasFDerivAt :
        HasFDerivAt f (fderiv ℝ f x₀) (insertCoordinateMap i u₀) := by
      simpa [hu₀_insert] using hf_hasFDerivAt
    have hcomp :
        HasFDerivAt F (fderiv ℝ f x₀ ∘L insertCoordinateMap i) u₀ := by
      -- Chain the defining-function derivative with the linear chart insertion.
      simpa [F, f] using
        hf_insert_hasFDerivAt.comp u₀ (insertCoordinateMap i).hasFDerivAt
    exact hcomp.fderiv
  have hF_inr_eq :
      fderiv ℝ F u₀ ∘L ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin n)) ℝ =
        ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (gradient f x₀ i) := by
    apply ContinuousLinearMap.ext
    intro t
    -- Evaluate the vertical partial derivative through the distinguished gradient coordinate.
    calc
      (fderiv ℝ F u₀ ∘L ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin n)) ℝ) t
        = fderiv ℝ f x₀ (insertCoordinateMap i (0, t)) := by
            simp [hF_fderiv_eq]
      _ = gradient f x₀ i * t := by
            simpa [f] using
              fderiv_definingFunction_insertCoordinateMap_zero h_boundary i x₀ t
      _ =
          (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (gradient f x₀ i)) t := by
            simp [ContinuousLinearMap.smulRight_apply, mul_comm]
  have hgrad_ne : gradient f x₀ i ≠ 0 := hU_grad x₀ hx₀.2
  have hF_inr_invertible :
      (fderiv ℝ F u₀ ∘L ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin n)) ℝ).IsInvertible := by
    let g : ℝ →L[ℝ] ℝ :=
      ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) ((gradient f x₀ i)⁻¹)
    have hsmul_invertible :
        (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (gradient f x₀ i)).IsInvertible := by
      refine ContinuousLinearMap.IsInvertible.of_inverse (g := g) ?_ ?_
      · ext t
        simp [g, ContinuousLinearMap.smulRight_apply, mul_assoc, hgrad_ne, mul_comm, mul_left_comm]
      · ext t
        simp [g, ContinuousLinearMap.smulRight_apply, mul_assoc, hgrad_ne, mul_comm, mul_left_comm]
    simpa [hF_inr_eq] using hsmul_invertible
  let ψ := hF_contDiffAt.implicitFunction (pn := by norm_num) hF_inr_invertible
  have hψ_contDiffAt : ContDiffAt ℝ 2 ψ u₀.1 := by
    -- Retain the full `C²` implicit regularity; differentiating the flattened
    -- vector field later also differentiates the graph's first derivative.
    exact
      hF_contDiffAt.contDiffAt_implicitFunction (pn := by norm_num) hF_inr_invertible
  obtain ⟨Bψ, hBψ_nhds, hψ_contDiffOn⟩ :=
    hψ_contDiffAt.contDiffOn (m := 2) le_rfl (by simp)
  have hgraphEq_nhds :
      {p : EuclideanSpace ℝ (Fin n) × ℝ | F p = 0 ↔ ψ p.1 = p.2} ∈ nhds u₀ := by
    -- Near `u₀`, the zero set of `F` is exactly the graph of the implicit function.
    filter_upwards
        [hF_contDiffAt.eventually_apply_eq_iff_implicitFunction
          (pn := by norm_num) hF_inr_invertible] with p hp
    simpa [hF_u₀_zero]
      using hp
  have hψ_self : ψ u₀.1 = u₀.2 := by
    -- The implicit graph passes through the original frontier point.
    simpa [ψ, u₀] using
      hF_contDiffAt.implicitFunction_apply_self (pn := by norm_num) hF_inr_invertible
  have hpreimageW_nhds :
      insertCoordinateMap i ⁻¹' W ∈ nhds u₀ := by
    -- Shrink the product neighborhood so the signed gradient keeps the same orientation.
    have hpreimageW_open : IsOpen (insertCoordinateMap i ⁻¹' W) := by
      exact hW_open.preimage (insertCoordinateMap i).continuous
    have hu₀_mem_preimageW : u₀ ∈ insertCoordinateMap i ⁻¹' W := by
      change insertCoordinateMap i u₀ ∈ W
      simpa [hu₀_insert] using hx₀W
    exact hpreimageW_open.mem_nhds hu₀_mem_preimageW
  have hprod_nhds :
      ({p : EuclideanSpace ℝ (Fin n) × ℝ | F p = 0 ↔ ψ p.1 = p.2} ∩
        insertCoordinateMap i ⁻¹' W) ∈ nhds u₀ := by
    exact Filter.inter_mem hgraphEq_nhds hpreimageW_nhds
  obtain ⟨s, hs_nhds, t, ht_nhds, hst_subset⟩ :=
    mem_nhds_prod_iff.mp hprod_nhds
  have hst_graph :
      s ×ˢ t ⊆ {p : EuclideanSpace ℝ (Fin n) × ℝ | F p = 0 ↔ ψ p.1 = p.2} := by
    intro p hp
    exact (hst_subset hp).1
  have hst_preimageW :
      s ×ˢ t ⊆ insertCoordinateMap i ⁻¹' W := by
    intro p hp
    exact (hst_subset hp).2
  obtain ⟨r₁, hr₁_pos, hr₁_subset⟩ :=
    Metric.mem_nhds_iff.mp
      (show s ∩ Bψ ∈ nhds u₀.1 from Filter.inter_mem hs_nhds hBψ_nhds)
  obtain ⟨r₂, hr₂_pos, hr₂_subset⟩ := Metric.mem_nhds_iff.mp ht_nhds
  have hψ_contAt : ContinuousAt ψ u₀.1 := hψ_contDiffAt.continuousAt
  have hr₂_half_pos : 0 < r₂ / 2 := by linarith
  have hψ_preimageBall :
      ψ ⁻¹' Metric.ball u₀.2 (r₂ / 2) ∈ nhds u₀.1 := by
    -- Shrink the horizontal neighborhood so the graph height stays inside the vertical interval.
    simpa [hψ_self] using
      hψ_contAt.preimage_mem_nhds (Metric.ball_mem_nhds (ψ u₀.1) hr₂_half_pos)
  obtain ⟨r₃, hr₃_pos, hr₃_subset⟩ := Metric.mem_nhds_iff.mp hψ_preimageBall
  have hball_subset_s : Metric.ball u₀.1 r₁ ⊆ s := by
    intro z hz
    exact (hr₁_subset hz).1
  have hball_subset_Bψ : Metric.ball u₀.1 r₁ ⊆ Bψ := by
    intro z hz
    exact (hr₁_subset hz).2
  let C : Set (EuclideanSpace ℝ (Fin n)) := Metric.closedBall u₀.1 (min r₁ r₃ / 2)
  let T : Set ℝ := Metric.closedBall u₀.2 (r₂ / 2)
  have hrmin_pos : 0 < min r₁ r₃ := lt_min hr₁_pos hr₃_pos
  have hhalf_r₁ : min r₁ r₃ / 2 < r₁ := by
    have hhalf_lt_min : min r₁ r₃ / 2 < min r₁ r₃ := by linarith
    exact lt_of_lt_of_le hhalf_lt_min (min_le_left _ _)
  have hhalf_r₃ : min r₁ r₃ / 2 < r₃ := by
    have hhalf_lt_min : min r₁ r₃ / 2 < min r₁ r₃ := by linarith
    exact lt_of_lt_of_le hhalf_lt_min (min_le_right _ _)
  have hhalf_r₂ : r₂ / 2 < r₂ := by linarith
  have hC_subset_s : C ⊆ s := by
    intro z hz
    exact hball_subset_s (Metric.closedBall_subset_ball hhalf_r₁ hz)
  have hC_subset_Bψ : C ⊆ Bψ := by
    intro z hz
    exact hball_subset_Bψ (Metric.closedBall_subset_ball hhalf_r₁ hz)
  have hψ_memT : ∀ z ∈ C, ψ z ∈ T := by
    intro z hz
    have hz_ball : z ∈ Metric.ball u₀.1 r₃ := Metric.closedBall_subset_ball hhalf_r₃ hz
    have hzψ_lt : dist (ψ z) u₀.2 < r₂ / 2 := by
      simpa [Metric.mem_ball] using hr₃_subset hz_ball
    exact Metric.mem_closedBall.2 (le_of_lt hzψ_lt)
  have hT_subset_t : T ⊆ t := by
    intro τ hτ
    exact hr₂_subset (Metric.closedBall_subset_ball hhalf_r₂ hτ)
  have hCT_subset :
      C ×ˢ T ⊆ s ×ˢ t := Set.prod_mono hC_subset_s hT_subset_t
  have hu₀_mem_interiorC : u₀.1 ∈ interior C := by
    -- The base coordinate lies in the interior of the compact closed ball.
    have hr₁_half_pos : 0 < min r₁ r₃ / 2 := by linarith
    rw [mem_interior_iff_mem_nhds]
    exact Metric.closedBall_mem_nhds u₀.1 hr₁_half_pos
  have hu₀_mem_interiorT : u₀.2 ∈ interior T := by
    -- The vertical coordinate also lies in the interior of its compact interval.
    have hr₂_half_pos : 0 < r₂ / 2 := by linarith
    rw [mem_interior_iff_mem_nhds]
    exact Metric.closedBall_mem_nhds u₀.2 hr₂_half_pos
  have hu₀_mem_interiorProd : u₀ ∈ interior (C ×ˢ T) := by
    -- Product interiors split coordinatewise for the compact box.
    rw [interior_prod_eq]
    exact ⟨hu₀_mem_interiorC, hu₀_mem_interiorT⟩
  refine ⟨σ, C, T, ψ, hσ_cases, ?_, ?_, ?_, ?_, hψ_contDiffOn.mono hC_subset_Bψ, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [C] using isCompact_closedBall u₀.1 (min r₁ r₃ / 2)
  · simpa [C] using convex_closedBall u₀.1 (min r₁ r₃ / 2)
  · simpa [T] using isCompact_closedBall u₀.2 (r₂ / 2)
  · simpa [T] using convex_closedBall u₀.2 (r₂ / 2)
  · exact hψ_memT
  · simpa [u₀] using hu₀_mem_interiorProd
  · intro y hy
    rcases hy with ⟨p, hp, rfl⟩
    exact hW_subset (hst_preimageW (hCT_subset hp))
  · intro p hp
    exact hst_graph (hCT_subset hp)
  · intro p hp
    exact hW_pos _ (hst_preimageW (hCT_subset hp))

/-- On a signed graph box, frontier membership is exactly the
graph equation `t = ψ z`. -/
lemma memFrontier_insertCoordinateMap_iff_eq_of_graphBox
    {n : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    {E : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (h_boundary : HasC2BoundaryIn Ω E)
    (i : Fin (n + 1))
    {U : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hU_subset : U ⊆ (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    {C : Set (EuclideanSpace ℝ (Fin n))}
    {T : Set ℝ}
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hbox_subsetU : insertCoordinateMap i '' (C ×ˢ T) ⊆ U)
    (hzero_graph :
      ∀ p ∈ C ×ˢ T,
        h_boundary.boundary.definingFunction (insertCoordinateMap i p) = 0 ↔
          ψ p.1 = p.2)
    {p : EuclideanSpace ℝ (Fin n) × ℝ}
    (hp : p ∈ C ×ˢ T) :
    insertCoordinateMap i p ∈ frontier E ↔ ψ p.1 = p.2 := by
  have hpΩ : insertCoordinateMap i p ∈ (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) := by
    -- The whole graph box stays inside the ambient domain `Ω`.
    exact hU_subset (hbox_subsetU ⟨p, hp, rfl⟩)
  constructor
  · intro hp_frontier
    -- Frontier points lie on the zero set, which is exactly the local graph.
    have hp_zero : h_boundary.boundary.definingFunction (insertCoordinateMap i p) = 0 := by
      rw [h_boundary.boundary.frontier_eq_zeroSet] at hp_frontier
      exact hp_frontier.2
    exact (hzero_graph p hp).mp hp_zero
  · intro hp_graph
    -- Conversely, the graph equation gives a zero of the defining function inside `Ω`.
    rw [h_boundary.boundary.frontier_eq_zeroSet]
    exact ⟨hpΩ, (hzero_graph p hp).mpr hp_graph⟩

/-- The vertical slice through fixed split coordinates
has the stable ambient derivative spelling needed for later chain rules. -/
private lemma fixedCoordinateVerticalSlice_hasDerivAt
    {n : ℕ}
    (i : Fin (n + 1))
    (z : EuclideanSpace ℝ (Fin n))
    (τ : ℝ) :
    HasDerivAt (fun s : ℝ ↦ insertCoordinateMap i (z, s))
      (insertCoordinateMap i ((0 : EuclideanSpace ℝ (Fin n)), (1 : ℝ))) τ := by
  have hpair_deriv :
      HasDerivAt (fun s : ℝ ↦ (z, s))
        ((0 : EuclideanSpace ℝ (Fin n)), (1 : ℝ)) τ := by
    -- The split-coordinate path is affine with constant horizontal part and unit vertical speed.
    have hconst : HasDerivAt (fun _ : ℝ ↦ z) (0 : EuclideanSpace ℝ (Fin n)) τ :=
      hasDerivAt_const τ z
    simpa using HasDerivAt.prodMk hconst (hasDerivAt_id τ)
  change HasDerivAt ((insertCoordinateMap i) ∘ fun s : ℝ ↦ (z, s))
    (insertCoordinateMap i ((0 : EuclideanSpace ℝ (Fin n)), (1 : ℝ))) τ
  simpa [Function.comp] using (insertCoordinateMap i).hasFDerivAt.comp_hasDerivAt τ hpair_deriv

/-- Along a fixed vertical slice, differentiating the
defining function reads off the distinguished gradient coordinate. -/
private lemma fixedCoordinateDefiningFunctionSlice_hasDerivAt
    {n : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    {E : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (h_boundary : HasC2BoundaryIn Ω E)
    (i : Fin (n + 1))
    {z : EuclideanSpace ℝ (Fin n)}
    {τ : ℝ}
    (hτΩ : insertCoordinateMap i (z, τ) ∈ (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))) :
    HasDerivAt
      (fun s : ℝ ↦ h_boundary.boundary.definingFunction (insertCoordinateMap i (z, s)))
      (gradient h_boundary.boundary.definingFunction (insertCoordinateMap i (z, τ)) i) τ := by
  let f := h_boundary.boundary.definingFunction
  have hslice_base :
      HasDerivAt (fun s : ℝ ↦ f (insertCoordinateMap i (z, s)))
        (gradient f (insertCoordinateMap i (z, τ)) i) τ := by
    have hf_hasFDerivAt :
        HasFDerivAt f (fderiv ℝ f (insertCoordinateMap i (z, τ)))
          (insertCoordinateMap i (z, τ)) := by
      -- The ambient defining function is differentiable at every point of `Ω`.
      exact
        ((h_boundary.boundary.contDiffOn_definingFunction.contDiffAt
          (Ω.2.mem_nhds hτΩ)).differentiableAt (by norm_num)).hasFDerivAt
    have hraw :
        HasDerivAt (fun s : ℝ ↦ f (insertCoordinateMap i (z, s)))
          ((fderiv ℝ f (insertCoordinateMap i (z, τ)))
            (insertCoordinateMap i ((0 : EuclideanSpace ℝ (Fin n)), (1 : ℝ)))) τ := by
      exact
        hf_hasFDerivAt.comp_hasDerivAt τ
          (fixedCoordinateVerticalSlice_hasDerivAt i z τ)
    have hcoord :
        (fderiv ℝ f (insertCoordinateMap i (z, τ)))
            (insertCoordinateMap i ((0 : EuclideanSpace ℝ (Fin n)), (1 : ℝ))) =
          gradient f (insertCoordinateMap i (z, τ)) i := by
      simpa [f] using
        fderiv_definingFunction_insertCoordinateMap_zero h_boundary i
          (insertCoordinateMap i (z, τ)) (1 : ℝ)
    simpa [hcoord] using hraw
  have hf_hasFDerivAt :
      HasDerivAt (fun s : ℝ ↦ f (insertCoordinateMap i (z, s)))
        (gradient f (insertCoordinateMap i (z, τ)) i) τ := hslice_base
  simpa [f] using hf_hasFDerivAt

/-- Positive signed distinguished gradient on one
vertical fiber makes the signed defining-function slice strictly monotone. -/
private lemma fixedCoordinateSignedSliceStrictMono
    {n : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    {E : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (h_boundary : HasC2BoundaryIn Ω E)
    (i : Fin (n + 1))
    {U : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hU_subset : U ⊆ (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    {σ : ℝ}
    {C : Set (EuclideanSpace ℝ (Fin n))}
    {T : Set ℝ}
    (hT_convex : Convex ℝ T)
    (hbox_subsetU : insertCoordinateMap i '' (C ×ˢ T) ⊆ U)
    (hsign :
      ∀ p ∈ C ×ˢ T,
        0 < σ * gradient h_boundary.boundary.definingFunction (insertCoordinateMap i p) i)
    {z : EuclideanSpace ℝ (Fin n)}
    (hz : z ∈ C) :
    StrictMonoOn
      (fun τ : ℝ ↦
        σ * h_boundary.boundary.definingFunction (insertCoordinateMap i (z, τ)))
      T := by
  let f := h_boundary.boundary.definingFunction
  let g : ℝ → ℝ := fun τ ↦ σ * f (insertCoordinateMap i (z, τ))
  have hslice_deriv :
      ∀ τ ∈ T,
        HasDerivAt g (σ * gradient f (insertCoordinateMap i (z, τ)) i) τ := by
    intro τ hτ
    have hτΩ : insertCoordinateMap i (z, τ) ∈ (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) := by
      exact hU_subset (hbox_subsetU ⟨(z, τ), ⟨hz, hτ⟩, rfl⟩)
    have hbase :=
      fixedCoordinateDefiningFunctionSlice_hasDerivAt
        (h_boundary := h_boundary) (i := i) (z := z) (τ := τ) hτΩ
    -- Differentiate the pulled-back defining function first, then scale by `σ`.
    simpa [g] using hbase.const_mul σ
  have hg_cont : ContinuousOn g T := by
    -- The signed slice is continuous because it is differentiable at every point of `T`.
    intro τ hτ
    exact (hslice_deriv τ hτ).continuousAt.continuousWithinAt
  refine strictMonoOn_of_deriv_pos hT_convex hg_cont ?_
  intro τ hτ
  change 0 < deriv g τ
  have hτ_deriv :
      deriv g τ = σ * gradient f (insertCoordinateMap i (z, τ)) i := by
    exact (hslice_deriv τ (interior_subset hτ)).deriv
  simpa [hτ_deriv] using hsign (z, τ) ⟨hz, interior_subset hτ⟩

/-- On a signed graph box, membership in `E` is
equivalent to the signed subgraph inequality. -/
private lemma fixedCoordinateSignComparison
    {n : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    {E : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (h_boundary : HasC2BoundaryIn Ω E)
    (i : Fin (n + 1))
    {U : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hU_subset : U ⊆ (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    {σ : ℝ}
    {C : Set (EuclideanSpace ℝ (Fin n))}
    {T : Set ℝ}
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hσ_cases : σ = 1 ∨ σ = -1)
    (hT_convex : Convex ℝ T)
    (hbox_subsetU : insertCoordinateMap i '' (C ×ˢ T) ⊆ U)
    (hψ_memT : ∀ z ∈ C, ψ z ∈ T)
    (hzero_graph :
      ∀ p ∈ C ×ˢ T,
        h_boundary.boundary.definingFunction (insertCoordinateMap i p) = 0 ↔
          ψ p.1 = p.2)
    (hsign :
      ∀ p ∈ C ×ˢ T,
        0 < σ * gradient h_boundary.boundary.definingFunction (insertCoordinateMap i p) i)
    {p : EuclideanSpace ℝ (Fin n) × ℝ}
    (hp : p ∈ C ×ˢ T) :
    insertCoordinateMap i p ∈ E ↔ σ * (p.2 - ψ p.1) ≤ 0 := by
  let f := h_boundary.boundary.definingFunction
  let g : ℝ → ℝ := fun τ ↦ σ * f (insertCoordinateMap i (p.1, τ))
  have hpC : p.1 ∈ C := hp.1
  have hpT : p.2 ∈ T := hp.2
  have hgraph_mem : (p.1, ψ p.1) ∈ C ×ˢ T := ⟨hpC, hψ_memT p.1 hpC⟩
  have hpΩ : insertCoordinateMap i p ∈ (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) := by
    -- The signed graph box stays inside the ambient open set `Ω`.
    exact hU_subset (hbox_subsetU ⟨p, hp, rfl⟩)
  have hg_strict : StrictMonoOn g T := by
    simpa [g, f] using
      fixedCoordinateSignedSliceStrictMono h_boundary i hU_subset hT_convex hbox_subsetU hsign hpC
  have hg_monotone : MonotoneOn g T := hg_strict.monotoneOn
  have hgraph_zero : f (insertCoordinateMap i (p.1, ψ p.1)) = 0 := by
    exact (hzero_graph (p.1, ψ p.1) hgraph_mem).mpr rfl
  have hroot : g (ψ p.1) = 0 := by
    -- The graph height is the unique zero of the signed slice on the box.
    simp [g, hgraph_zero]
  have hmemE :
      insertCoordinateMap i p ∈ E ↔ f (insertCoordinateMap i p) ≤ 0 := by
    -- On the box, `E` is exactly the nonpositive sublevel set of the defining function.
    rw [h_boundary.boundary.interior_eq_nonpos]
    exact and_iff_right hpΩ
  rcases hσ_cases with hσ | hσ
  · constructor
    · intro hpE
      subst σ
      have hf_nonpos : f (insertCoordinateMap i p) ≤ 0 := hmemE.mp hpE
      by_contra hside
      have hlt : ψ p.1 < p.2 := by linarith
      have hpos : 0 < g p.2 := by
        simpa [hroot] using hg_strict (hψ_memT p.1 hpC) hpT hlt
      have hf_pos : 0 < f (insertCoordinateMap i p) := by simpa [g] using hpos
      linarith
    · intro hside
      subst σ
      have hle : p.2 ≤ ψ p.1 := by linarith
      have hgle : g p.2 ≤ g (ψ p.1) := hg_monotone hpT (hψ_memT p.1 hpC) hle
      have hf_nonpos : f (insertCoordinateMap i p) ≤ 0 := by
        simpa [g, hgraph_zero] using hgle
      exact hmemE.mpr hf_nonpos
  · constructor
    · intro hpE
      subst σ
      have hf_nonpos : f (insertCoordinateMap i p) ≤ 0 := hmemE.mp hpE
      have hg_nonneg : 0 ≤ g p.2 := by simpa [g] using neg_nonneg.mpr hf_nonpos
      by_contra hside
      have hlt : p.2 < ψ p.1 := by linarith
      have hneg : g p.2 < 0 := by simpa [hroot] using hg_strict hpT (hψ_memT p.1 hpC) hlt
      linarith
    · intro hside
      subst σ
      have hle : ψ p.1 ≤ p.2 := by linarith
      have hgle : g (ψ p.1) ≤ g p.2 := hg_monotone (hψ_memT p.1 hpC) hpT hle
      have hg_nonneg : 0 ≤ g p.2 := by simpa [hroot] using hgle
      have hf_nonpos : f (insertCoordinateMap i p) ≤ 0 := by
        simpa [g] using hg_nonneg
      exact hmemE.mpr hf_nonpos

/-- On a signed graph box, the chart shear rewrites membership in `E`
to the lower-half condition on the extra coordinate. -/
lemma memE_insertCoordinateMap_graphShear_iff
    {n : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    {E : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (h_boundary : HasC2BoundaryIn Ω E)
    (i : Fin (n + 1))
    {U : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hU_subset : U ⊆ (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    {σ : ℝ}
    {C : Set (EuclideanSpace ℝ (Fin n))}
    {T : Set ℝ}
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hσ_cases : σ = 1 ∨ σ = -1)
    (hT_convex : Convex ℝ T)
    (hbox_subsetU : insertCoordinateMap i '' (C ×ˢ T) ⊆ U)
    (hψ_memT : ∀ z ∈ C, ψ z ∈ T)
    (hzero_graph :
      ∀ p ∈ C ×ˢ T,
        h_boundary.boundary.definingFunction (insertCoordinateMap i p) = 0 ↔
          ψ p.1 = p.2)
    (hsign :
      ∀ p ∈ C ×ˢ T,
        0 < σ * gradient h_boundary.boundary.definingFunction (insertCoordinateMap i p) i)
    {q : EuclideanSpace ℝ (Fin n) × ℝ}
    (hq : (q.1, ψ q.1 + σ * q.2) ∈ C ×ˢ T) :
    insertCoordinateMap i (q.1, ψ q.1 + σ * q.2) ∈ E ↔ q.2 ≤ 0 := by
  have hcomparison :
      insertCoordinateMap i (q.1, ψ q.1 + σ * q.2) ∈ E ↔
        σ * ((ψ q.1 + σ * q.2) - ψ q.1) ≤ 0 := by
    -- Apply the signed graph-box membership test at the sheared coordinates.
    simpa using
      (fixedCoordinateSignComparison h_boundary i hU_subset hσ_cases hT_convex
        hbox_subsetU hψ_memT hzero_graph hsign
        (p := (q.1, ψ q.1 + σ * q.2)) hq)
  -- The signed height test is exactly the lower-half-space condition in flattened coordinates.
  rcases hσ_cases with hσ | hσ
  · subst σ
    simpa using hcomparison
  · subst σ
    simpa using hcomparison

/-- On a signed graph box, the chart shear lands on `frontier E`
exactly on the top face `s = 0`. -/
lemma memFrontier_insertCoordinateMap_graphShear_iff
    {n : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    {E : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (h_boundary : HasC2BoundaryIn Ω E)
    (i : Fin (n + 1))
    {U : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hU_subset : U ⊆ (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    {σ : ℝ}
    {C : Set (EuclideanSpace ℝ (Fin n))}
    {T : Set ℝ}
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hσ_cases : σ = 1 ∨ σ = -1)
    (hbox_subsetU : insertCoordinateMap i '' (C ×ˢ T) ⊆ U)
    (hzero_graph :
      ∀ p ∈ C ×ˢ T,
        h_boundary.boundary.definingFunction (insertCoordinateMap i p) = 0 ↔
          ψ p.1 = p.2)
    {q : EuclideanSpace ℝ (Fin n) × ℝ}
    (hq : (q.1, ψ q.1 + σ * q.2) ∈ C ×ˢ T) :
    insertCoordinateMap i (q.1, ψ q.1 + σ * q.2) ∈ frontier E ↔ q.2 = 0 := by
  constructor
  · intro hfront
    have hgraph :
        ψ q.1 = ψ q.1 + σ * q.2 := by
      exact
        (memFrontier_insertCoordinateMap_iff_eq_of_graphBox h_boundary i hU_subset
          hbox_subsetU hzero_graph hq).1 hfront
    -- The graph equation forces the flattened coordinate to vanish.
    rcases hσ_cases with hσ | hσ
    · subst σ
      linarith
    · subst σ
      linarith
  · intro hq_zero
    -- At height `0`, the sheared chart point lies on the graph frontier.
    exact
      (memFrontier_insertCoordinateMap_iff_eq_of_graphBox h_boundary i hU_subset
        hbox_subsetU hzero_graph hq).2 (by simpa [hq_zero])

/-- The signed graph shear identifies its lower-half
preimage exactly with the part of the chart box lying in `E`. -/
lemma memImage_insertCoordinateMap_graphShear_lowerHalf_iff
    {n : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    {E : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (h_boundary : HasC2BoundaryIn Ω E)
    (i : Fin (n + 1))
    {U : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hU_subset : U ⊆ (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    {σ : ℝ}
    {C : Set (EuclideanSpace ℝ (Fin n))}
    {T : Set ℝ}
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hσ_cases : σ = 1 ∨ σ = -1)
    (hT_convex : Convex ℝ T)
    (hbox_subsetU : insertCoordinateMap i '' (C ×ˢ T) ⊆ U)
    (hψ_memT : ∀ z ∈ C, ψ z ∈ T)
    (hzero_graph :
      ∀ p ∈ C ×ˢ T,
        h_boundary.boundary.definingFunction (insertCoordinateMap i p) = 0 ↔
          ψ p.1 = p.2)
    (hsign :
      ∀ p ∈ C ×ˢ T,
        0 < σ * gradient h_boundary.boundary.definingFunction (insertCoordinateMap i p) i)
    {x : EuclideanSpace ℝ (Fin (n + 1))} :
    x ∈
        (fun q : EuclideanSpace ℝ (Fin n) × ℝ ↦
          insertCoordinateMap i (q.1, ψ q.1 + σ * q.2)) ''
          {q : EuclideanSpace ℝ (Fin n) × ℝ |
            (q.1, ψ q.1 + σ * q.2) ∈ C ×ˢ T ∧ q.2 ≤ 0} ↔
      x ∈ insertCoordinateMap i '' (C ×ˢ T) ∩ E := by
  have hσ_sq : σ * σ = 1 := by
    -- The sign normalization gives the explicit inverse to the graph shear.
    rcases hσ_cases with hσ | hσ <;> simp [hσ]
  constructor
  · rintro ⟨q, hq, rfl⟩
    refine ⟨⟨(q.1, ψ q.1 + σ * q.2), hq.1, rfl⟩, ?_⟩
    -- On the lower half of the sheared chart, `memE` is exactly the sign test `q.2 ≤ 0`.
    exact
      (memE_insertCoordinateMap_graphShear_iff h_boundary i hU_subset hσ_cases hT_convex
        hbox_subsetU hψ_memT hzero_graph hsign hq.1).2 hq.2
  · rintro ⟨⟨p, hp, rfl⟩, hpE⟩
    let q : EuclideanSpace ℝ (Fin n) × ℝ := (p.1, σ * (p.2 - ψ p.1))
    have hq_eq :
        ψ p.1 + σ * (σ * (p.2 - ψ p.1)) = p.2 := by
      -- Apply the inverse shear once and collapse the resulting `σ²` factor.
      calc
        ψ p.1 + σ * (σ * (p.2 - ψ p.1))
            = ψ p.1 + (σ * σ) * (p.2 - ψ p.1) := by ring
        _ = ψ p.1 + (p.2 - ψ p.1) := by simp [hσ_sq]
        _ = p.2 := by ring
    have hq_mem : (q.1, ψ q.1 + σ * q.2) ∈ C ×ˢ T := by
      -- Reconstruct the original chart point before reading off the lower-half condition.
      change (p.1, ψ p.1 + σ * (σ * (p.2 - ψ p.1))) ∈ C ×ˢ T
      rw [hq_eq]
      exact hp
    have hq_memE :
        insertCoordinateMap i (q.1, ψ q.1 + σ * q.2) ∈ E := by
      -- The inverse shear does not change the ambient chart point.
      change insertCoordinateMap i (p.1, ψ p.1 + σ * (σ * (p.2 - ψ p.1))) ∈ E
      rw [hq_eq]
      simpa using hpE
    refine ⟨q, ⟨hq_mem, ?_⟩, ?_⟩
    · -- The membership test on `E` recovers the lower-half inequality for the inverse shear.
      exact
        (memE_insertCoordinateMap_graphShear_iff h_boundary i hU_subset hσ_cases hT_convex
          hbox_subsetU hψ_memT hzero_graph hsign hq_mem).1 hq_memE
    · -- Finish by rewriting the recovered inverse-shear point back to `p`.
      change insertCoordinateMap i (p.1, ψ p.1 + σ * (σ * (p.2 - ψ p.1))) =
        insertCoordinateMap i p
      rw [hq_eq]

/-- The signed graph shear identifies its top face with
the frontier slice of the chart box. -/
lemma memImage_insertCoordinateMap_graphShear_topFace_iff
    {n : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    {E : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (h_boundary : HasC2BoundaryIn Ω E)
    (i : Fin (n + 1))
    {U : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hU_subset : U ⊆ (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    {σ : ℝ}
    {C : Set (EuclideanSpace ℝ (Fin n))}
    {T : Set ℝ}
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hσ_cases : σ = 1 ∨ σ = -1)
    (hbox_subsetU : insertCoordinateMap i '' (C ×ˢ T) ⊆ U)
    (hzero_graph :
      ∀ p ∈ C ×ˢ T,
        h_boundary.boundary.definingFunction (insertCoordinateMap i p) = 0 ↔
          ψ p.1 = p.2)
    {x : EuclideanSpace ℝ (Fin (n + 1))} :
    x ∈
        (fun q : EuclideanSpace ℝ (Fin n) × ℝ ↦
          insertCoordinateMap i (q.1, ψ q.1 + σ * q.2)) ''
          {q : EuclideanSpace ℝ (Fin n) × ℝ |
            (q.1, ψ q.1 + σ * q.2) ∈ C ×ˢ T ∧ q.2 = 0} ↔
      x ∈ insertCoordinateMap i '' (C ×ˢ T) ∩ frontier E := by
  have hσ_sq : σ * σ = 1 := by
    -- The same sign normalization gives the inverse shear used for the frontier slice.
    rcases hσ_cases with hσ | hσ <;> simp [hσ]
  constructor
  · rintro ⟨q, hq, rfl⟩
    refine ⟨⟨(q.1, ψ q.1 + σ * q.2), hq.1, rfl⟩, ?_⟩
    -- On the top face, the sheared chart point lies on `frontier E`.
    exact
      (memFrontier_insertCoordinateMap_graphShear_iff h_boundary i hU_subset hσ_cases
        hbox_subsetU hzero_graph hq.1).2 hq.2
  · rintro ⟨⟨p, hp, rfl⟩, hpFrontier⟩
    let q : EuclideanSpace ℝ (Fin n) × ℝ := (p.1, σ * (p.2 - ψ p.1))
    have hq_eq :
        ψ p.1 + σ * (σ * (p.2 - ψ p.1)) = p.2 := by
      -- Apply the inverse shear once and collapse the resulting `σ²` factor.
      calc
        ψ p.1 + σ * (σ * (p.2 - ψ p.1))
            = ψ p.1 + (σ * σ) * (p.2 - ψ p.1) := by ring
        _ = ψ p.1 + (p.2 - ψ p.1) := by simp [hσ_sq]
        _ = p.2 := by ring
    have hq_mem : (q.1, ψ q.1 + σ * q.2) ∈ C ×ˢ T := by
      -- Reconstruct the original chart point before reading off the top-face condition.
      change (p.1, ψ p.1 + σ * (σ * (p.2 - ψ p.1))) ∈ C ×ˢ T
      rw [hq_eq]
      exact hp
    have hq_frontier :
        insertCoordinateMap i (q.1, ψ q.1 + σ * q.2) ∈ frontier E := by
      -- The inverse shear preserves the ambient chart point on the frontier as well.
      change insertCoordinateMap i (p.1, ψ p.1 + σ * (σ * (p.2 - ψ p.1))) ∈ frontier E
      rw [hq_eq]
      simpa using hpFrontier
    refine ⟨q, ⟨hq_mem, ?_⟩, ?_⟩
    · -- The frontier membership now reduces exactly to the top-face equation `q.2 = 0`.
      exact
        (memFrontier_insertCoordinateMap_graphShear_iff h_boundary i hU_subset hσ_cases
          hbox_subsetU hzero_graph hq_mem).1 hq_frontier
    · -- Rewrite the inverse-shear witness back to the original chart point.
      change insertCoordinateMap i (p.1, ψ p.1 + σ * (σ * (p.2 - ψ p.1))) =
        insertCoordinateMap i p
      rw [hq_eq]

/-- Differentiating the local graph equation identifies the
base-coordinate tangent relation satisfied by `gradient h_boundary.boundary.definingFunction`
along the graph `z ↦ insertCoordinateMap i (z, ψ z)`. -/
private lemma fixedCoordinateGraphTangentIdentity
    {n : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    {E : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (h_boundary : HasC2BoundaryIn Ω E)
    (i : Fin (n + 1))
    {U : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hU_subset : U ⊆ (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    {C : Set (EuclideanSpace ℝ (Fin n))}
    {T : Set ℝ}
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hψ_cont : ContDiffOn ℝ 1 ψ C)
    (hbox_subsetU : insertCoordinateMap i '' (C ×ˢ T) ⊆ U)
    (hψ_memT : ∀ z ∈ C, ψ z ∈ T)
    (hzero_graph :
      ∀ p ∈ C ×ˢ T,
        h_boundary.boundary.definingFunction (insertCoordinateMap i p) = 0 ↔
          ψ p.1 = p.2)
    {z : EuclideanSpace ℝ (Fin n)}
    (hz : z ∈ interior C)
    (j : Fin n) :
    gradient h_boundary.boundary.definingFunction (insertCoordinateMap i (z, ψ z)) (i.succAbove j) +
        gradient h_boundary.boundary.definingFunction (insertCoordinateMap i (z, ψ z)) i *
          fderiv ℝ ψ z (EuclideanSpace.single j (1 : ℝ)) =
      0 := by
  let f := h_boundary.boundary.definingFunction
  let graph : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1)) :=
    fun w ↦ insertCoordinateMap i (w, ψ w)
  let point : EuclideanSpace ℝ (Fin (n + 1)) := insertCoordinateMap i (z, ψ z)
  let e : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single j (1 : ℝ)
  let slope : ℝ := fderiv ℝ ψ z (EuclideanSpace.single j (1 : ℝ))
  have hzC : z ∈ C := interior_subset hz
  have hpoint_mem_box : (z, ψ z) ∈ C ×ˢ T := ⟨hzC, hψ_memT z hzC⟩
  have hpointΩ : point ∈ (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) := by
    -- The graph point stays inside the ambient regular neighborhood.
    exact hU_subset (hbox_subsetU ⟨(z, ψ z), hpoint_mem_box, rfl⟩)
  have hC_mem_nhds : C ∈ nhds z := by
    exact Filter.mem_of_superset (isOpen_interior.mem_nhds hz) interior_subset
  have hψ_hasFDerivAt : HasFDerivAt ψ (fderiv ℝ ψ z) z := by
    -- The graph height function is differentiable at interior points of the base box.
    exact ((hψ_cont.contDiffAt hC_mem_nhds).differentiableAt (by norm_num)).hasFDerivAt
  have hpair_hasFDerivAt :
      HasFDerivAt
        (fun w : EuclideanSpace ℝ (Fin n) ↦ (w, ψ w))
        ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))).prod (fderiv ℝ ψ z))
        z := by
    -- Differentiate the product graph map before inserting it back into the ambient space.
    simpa using (hasFDerivAt_id z).prodMk hψ_hasFDerivAt
  have hgraph_hasFDerivAt :
      HasFDerivAt
        graph
        ((insertCoordinateMap i).comp
          ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))).prod (fderiv ℝ ψ z)))
        z := by
    -- The ambient graph map is the linear insertion composed with the product graph data.
    change
      HasFDerivAt
        ((insertCoordinateMap i) ∘ fun w : EuclideanSpace ℝ (Fin n) ↦ (w, ψ w))
        ((insertCoordinateMap i).comp
          ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))).prod (fderiv ℝ ψ z)))
        z
    exact (insertCoordinateMap i).hasFDerivAt.comp z hpair_hasFDerivAt
  have hf_hasFDerivAt :
      HasFDerivAt f (fderiv ℝ f point) point := by
    -- The defining function is differentiable at the graph point because the whole box lies in `Ω`.
    exact ((h_boundary.boundary.contDiffOn_definingFunction.contDiffAt
      (Ω.2.mem_nhds hpointΩ)).differentiableAt (by norm_num)).hasFDerivAt
  have hgraphZero :
      (fun w : EuclideanSpace ℝ (Fin n) ↦ f (graph w)) =ᶠ[nhds z] fun _ ↦ 0 := by
    -- On the graph, the defining function vanishes identically near interior base points.
    filter_upwards [isOpen_interior.mem_nhds hz] with w hw
    exact (hzero_graph (w, ψ w) ⟨interior_subset hw, hψ_memT w (interior_subset hw)⟩).mpr rfl
  have hzero_hasFDerivAt :
      HasFDerivAt
        (fun w : EuclideanSpace ℝ (Fin n) ↦ f (graph w))
        (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
        z := by
    -- Replace the composite by the locally constant-zero graph equation before differentiating.
    have hconst :
        HasFDerivAt
          (fun _ : EuclideanSpace ℝ (Fin n) ↦ (0 : ℝ))
          (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
          z := by
      exact
        (hasFDerivAt_const (0 : ℝ) z :
          HasFDerivAt
            (fun _ : EuclideanSpace ℝ (Fin n) ↦ (0 : ℝ))
            (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
            z)
    exact hconst.congr_of_eventuallyEq hgraphZero
  have hcomp_hasFDerivAt :
      HasFDerivAt
        (fun w : EuclideanSpace ℝ (Fin n) ↦ f (graph w))
        ((fderiv ℝ f point).comp
          ((insertCoordinateMap i).comp
            ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))).prod (fderiv ℝ ψ z))))
        z := by
    -- Differentiate the defining function along the local graph parameterization.
    exact hf_hasFDerivAt.comp z hgraph_hasFDerivAt
  have hcomp_zero :
      (fderiv ℝ f point).comp
          ((insertCoordinateMap i).comp
            ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))).prod (fderiv ℝ ψ z))) =
        (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) := by
    -- The composite derivative vanishes because the graph equation is locally constant.
    exact hcomp_hasFDerivAt.fderiv.symm.trans hzero_hasFDerivAt.fderiv
  have happly :
      fderiv ℝ f point
          (insertCoordinateMap i (e, slope)) =
        0 := by
    -- Evaluate the vanishing composite derivative on the `j`th base basis vector.
    have happly_map :=
      congrArg
        (fun A : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ ↦
          A e)
        hcomp_zero
    simpa [slope] using happly_map
  -- Expand the inserted tangent vector into its horizontal and vertical parts.
  calc
    gradient f point (i.succAbove j) + gradient f point i * slope
      =
        fderiv ℝ f point (insertCoordinateMap i (e, 0)) +
          fderiv ℝ f point (insertCoordinateMap i (0, slope)) := by
            rw [fderiv_definingFunction_insertCoordinateMap_single_zero h_boundary i point j,
              fderiv_definingFunction_insertCoordinateMap_zero h_boundary i point]
            simpa [f]
    _ =
        fderiv ℝ f point
          (insertCoordinateMap i (e, 0) +
            insertCoordinateMap i (0, slope)) := by
              symm
              exact map_add _ _ _
    _ =
        fderiv ℝ f point
          (insertCoordinateMap i
            ((e, 0) + (0, slope))) := by
              rw [(insertCoordinateMap i).map_add]
    _ = fderiv ℝ f point (insertCoordinateMap i (e, slope)) := by
          simp [slope]
    _ = 0 := happly

/-- The surface measure of a regular graph patch is the pushforward of its
base volume with the normal-coordinate area density. -/
theorem fixedCoordinateGraph_surfaceMeasure
    {n : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    {E : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (h_boundary : HasC2BoundaryIn Ω E) (i : Fin (n + 1))
    {C : Set (EuclideanSpace ℝ (Fin n))} {T : Set ℝ}
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ} {σ : ℝ}
    (hC : IsCompact C) (hconv : Convex ℝ C) (hψ : ContDiffOn ℝ 1 ψ C)
    (hbox : insertCoordinateMap i '' (C ×ˢ T) ⊆ (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (hψT : ∀ z ∈ C, ψ z ∈ T)
    (hzero : ∀ p ∈ C ×ˢ T,
      h_boundary.boundary.definingFunction (insertCoordinateMap i p) = 0 ↔ ψ p.1 = p.2)
    (hσ : σ = 1 ∨ σ = -1)
    (hsign : ∀ p ∈ C ×ˢ T,
      0 < σ * gradient h_boundary.boundary.definingFunction (insertCoordinateMap i p) i) :
    Measure.map (fun z ↦ insertCoordinateMap i (z, ψ z))
        ((volume.restrict C).withDensity (fun z ↦ ENNReal.ofReal
          (‖gradient h_boundary.boundary.definingFunction (insertCoordinateMap i (z, ψ z))‖ /
            (σ * gradient h_boundary.boundary.definingFunction (insertCoordinateMap i (z, ψ z)) i)))) =
      (Measure.euclideanHausdorffMeasure n).restrict
        ((fun z ↦ insertCoordinateMap i (z, ψ z)) '' C) := by
  let g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1)) :=
    fun z ↦ insertCoordinateMap i (z, ψ z)
  let w : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦
    ‖gradient h_boundary.boundary.definingFunction (g z)‖ /
      (σ * gradient h_boundary.boundary.definingFunction (g z) i)
  let A : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) := fun z ↦
    (insertCoordinateMap i).comp
      ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))).prod (fderiv ℝ ψ z))
  have hg : Function.Injective g := by
    intro z y h
    have h' := congrArg (removeCoordinateMap i) h
    have hp : (z, ψ z) = (y, ψ y) := by
      simpa only [g, removeCoordinateMap_insertCoordinateMap] using h'
    exact congrArg Prod.fst hp
  have hgc : ContinuousOn g C :=
    (insertCoordinateMap i).continuous.comp_continuousOn
      (continuousOn_id.prodMk hψ.continuousOn)
  obtain ⟨K, hK⟩ := hψ.exists_lipschitzOnWith (by norm_num) hconv hC
  have hpair : LipschitzOnWith (max 1 K)
      (fun z : EuclideanSpace ℝ (Fin n) ↦ (z, ψ z)) C :=
    (LipschitzWith.id.lipschitzOnWith (s := C)).prodMk hK
  have hglip : LipschitzOnWith (‖insertCoordinateMap i‖₊ * max 1 K) g C :=
    (insertCoordinateMap_lipschitz i).comp_lipschitzOnWith hpair
  have hpoint : ∀ z ∈ C, g z ∈ (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) := by
    intro z hz
    exact hbox ⟨(z, ψ z), ⟨hz, hψT z hz⟩, rfl⟩
  have hden : ∀ z ∈ C, 0 < σ * gradient h_boundary.boundary.definingFunction (g z) i := by
    intro z hz
    exact hsign (z, ψ z) ⟨hz, hψT z hz⟩
  have hgrad : ContinuousOn (fun z ↦ gradient h_boundary.boundary.definingFunction (g z)) C :=
    (h_boundary.contDiffOn_gradient Ω.isOpen (fun _ hx ↦ hx)).continuousOn.comp hgc hpoint
  have hw : ContinuousOn w C := by
    apply hgrad.norm.div (continuousOn_const.mul
      ((PiLp.continuous_apply (p := 2) (β := fun _ : Fin (n + 1) => ℝ) i).comp_continuousOn hgrad))
    exact fun z hz ↦ (hden z hz).ne'
  have hwpos : ∀ z ∈ C, 0 < w z := by
    intro z hz
    apply div_pos _ (hden z hz)
    apply norm_pos_iff.mpr
    intro h
    have hd := hden z hz
    rw [h] at hd
    simp at hd
  have hstrict : ∀ z ∈ interior C, HasStrictFDerivAt g (A z) z := by
    intro z hz
    have hψstrict := (hψ.contDiffAt
      (Filter.mem_of_superset (isOpen_interior.mem_nhds hz) interior_subset)).hasStrictFDerivAt
        (by norm_num)
    exact (insertCoordinateMap i).hasStrictFDerivAt.comp z
      ((hasStrictFDerivAt_id z).prodMk hψstrict)
  have hfd : ∀ z ∈ interior C, fderiv ℝ g z = A z :=
    fun z hz ↦ (hstrict z hz).hasFDerivAt.fderiv
  have hcoords : ∀ z v j, A z v (i.succAbove j) = v j := by
    intro z v j
    exact insertCoordinateMap_apply_succAbove i (v, fderiv ℝ ψ z v) j
  have hvertical : ∀ z v, A z v i = fderiv ℝ ψ z v := by
    intro z v
    exact insertCoordinateMap_apply_self i (v, fderiv ℝ ψ z v)
  have hnorm : ∀ z ∈ interior C, (fderiv ℝ g z).normDet = w z := by
    intro z hz
    rw [hfd z hz]
    apply ContinuousLinearMap.normDet_eq_normal_ratio (A z) i
      (gradient h_boundary.boundary.definingFunction (g z)) σ (hcoords z)
    · intro j
      rw [hvertical]
      exact fixedCoordinateGraphTangentIdentity h_boundary i (fun _ hx ↦ hx)
        hψ hbox hψT hzero hz j
    · rcases hσ with rfl | rfl <;> norm_num
    · exact hden z (interior_subset hz)
  exact MeasureTheory.map_withDensity_area_of_compact_convex hC hconv hg.injOn hgc hglip
    (hw.mono interior_subset) (fun z hz ↦ hwpos z (interior_subset hz))
    (fun z hz ↦ by rw [hfd z hz]; exact hstrict z hz)
    (fun z hz v ↦ by rw [hfd z hz]; exact ContinuousLinearMap.norm_le_of_graph_coordinates (A z) i (hcoords z) v)
    hnorm

/-- On the local graph boundary, multiplying the outward-normal
pairing by `‖∇f‖` removes the normalization and leaves the tangent-corrected ambient
gradient density. -/
private lemma graphBoundaryPairing_mul_norm_eq_tangentDensity
    {n : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    {E : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (h_boundary : HasC2BoundaryIn Ω E)
    (i : Fin (n + 1))
    {U : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hU_subset : U ⊆ (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    {C : Set (EuclideanSpace ℝ (Fin n))}
    {T : Set ℝ}
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hψ_cont : ContDiffOn ℝ 1 ψ C)
    (hbox_subsetU : insertCoordinateMap i '' (C ×ˢ T) ⊆ U)
    (hψ_memT : ∀ z ∈ C, ψ z ∈ T)
    (hzero_graph :
      ∀ p ∈ C ×ˢ T,
        h_boundary.boundary.definingFunction (insertCoordinateMap i p) = 0 ↔
          ψ p.1 = p.2)
    (φ : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)))
    {z : EuclideanSpace ℝ (Fin n)}
    (hz : z ∈ interior C) :
    ‖gradient h_boundary.boundary.definingFunction (insertCoordinateMap i (z, ψ z))‖ *
        inner ℝ
          (φ (insertCoordinateMap i (z, ψ z)))
          (h_boundary.outwardNormal (insertCoordinateMap i (z, ψ z))) =
      gradient h_boundary.boundary.definingFunction (insertCoordinateMap i (z, ψ z)) i *
        ((φ (insertCoordinateMap i (z, ψ z))) i -
          ∑ j : Fin n,
            (φ (insertCoordinateMap i (z, ψ z))) (i.succAbove j) *
              fderiv ℝ ψ z (EuclideanSpace.single j (1 : ℝ))) := by
  let f := h_boundary.boundary.definingFunction
  let point : EuclideanSpace ℝ (Fin (n + 1)) := insertCoordinateMap i (z, ψ z)
  have hzC : z ∈ C := interior_subset hz
  have hpoint_mem_box : (z, ψ z) ∈ C ×ˢ T := ⟨hzC, hψ_memT z hzC⟩
  have hpoint_frontier : point ∈ frontier E := by
    -- The graph equation puts the distinguished graph point on the frontier.
    exact
      (memFrontier_insertCoordinateMap_iff_eq_of_graphBox
        h_boundary i hU_subset hbox_subsetU hzero_graph hpoint_mem_box).2 rfl
  have hgrad_ne : gradient f point ≠ 0 := by
    -- Frontier regularity first gives `fderiv ≠ 0`, and `toDual_gradient` transports this to
    -- the gradient spelling used by the boundary density.
    intro hgrad_zero
    have hfderiv_zero : fderiv ℝ f point = 0 := by
      rw [← toDual_gradient (𝕜 := ℝ) (F := EuclideanSpace ℝ (Fin (n + 1))) (f := f) (x := point),
        hgrad_zero]
      simp
    exact h_boundary.boundary.regular_on_frontier point hpoint_frontier hfderiv_zero
  have hnormalize :
      ‖gradient f point‖ * inner ℝ (φ point) (h_boundary.outwardNormal point) =
        inner ℝ (φ point) (gradient f point) := by
    -- Replace the outward normal by the normalized gradient and cancel the scalar factor.
    have hnormal :
        h_boundary.outwardNormal point =
          ((‖gradient f point‖)⁻¹ : ℝ) • gradient f point := by
      symm
      simpa [f] using
        normalizedGradient_eq_outwardNormal_onFrontier h_boundary hpoint_frontier
    calc
      ‖gradient f point‖ * inner ℝ (φ point) (h_boundary.outwardNormal point)
        = ‖gradient f point‖ * (‖gradient f point‖⁻¹ * inner ℝ (φ point) (gradient f point)) := by
            rw [hnormal, real_inner_smul_right]
      _ = (‖gradient f point‖ * ‖gradient f point‖⁻¹) * inner ℝ (φ point) (gradient f point) := by
            ring
      _ = inner ℝ (φ point) (gradient f point) := by
            rw [mul_inv_cancel₀ (norm_ne_zero_iff.mpr hgrad_ne), one_mul]
  have hsplit :
      inner ℝ (φ point) (gradient f point) =
        (φ point) i * gradient f point i +
          ∑ j : Fin n, (φ point) (i.succAbove j) * gradient f point (i.succAbove j) := by
    -- Split the Euclidean inner product into the distinguished coordinate and the remaining
    -- `succAbove` coordinates.
    rw [PiLp.inner_apply]
    calc
      ∑ k : Fin (n + 1), gradient f point k * φ point k
        = ∑ k : Fin (n + 1), φ point k * gradient f point k := by
            refine Finset.sum_congr rfl ?_
            intro k _hk
            ring
      _ =
          (φ point) i * gradient f point i +
            ∑ j : Fin n, (φ point) (i.succAbove j) * gradient f point (i.succAbove j) := by
              rw [Fin.sum_univ_succAbove]
  have htangent :
      ∀ j : Fin n,
        gradient f point (i.succAbove j) =
          -(gradient f point i * fderiv ℝ ψ z (EuclideanSpace.single j (1 : ℝ))) := by
    intro j
    -- The graph tangent identity rewrites each complementary gradient coordinate into the
    -- distinguished gradient coordinate times the corresponding graph slope.
    exact eq_neg_of_add_eq_zero_left <|
      fixedCoordinateGraphTangentIdentity h_boundary i hU_subset hψ_cont
        hbox_subsetU hψ_memT hzero_graph hz j
  have hfactor :
      ∑ j : Fin n,
          (φ point) (i.succAbove j) *
            (gradient f point i * fderiv ℝ ψ z (EuclideanSpace.single j (1 : ℝ))) =
        gradient f point i *
          ∑ j : Fin n,
            (φ point) (i.succAbove j) * fderiv ℝ ψ z (EuclideanSpace.single j (1 : ℝ)) := by
    -- Factor the distinguished gradient coordinate out of the tangential correction sum.
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro j _hj
    ring
  calc
    ‖gradient f point‖ * inner ℝ (φ point) (h_boundary.outwardNormal point)
      = inner ℝ (φ point) (gradient f point) := hnormalize
    _ =
        (φ point) i * gradient f point i +
          ∑ j : Fin n, (φ point) (i.succAbove j) * gradient f point (i.succAbove j) := hsplit
    _ =
        (φ point) i * gradient f point i -
          ∑ j : Fin n,
            (φ point) (i.succAbove j) *
              (gradient f point i * fderiv ℝ ψ z (EuclideanSpace.single j (1 : ℝ))) := by
            -- Rewrite the complementary gradient coordinates through the graph tangent relation.
            simp_rw [htangent, mul_neg]
            rw [Finset.sum_neg_distrib]
            ring
    _ =
        gradient f point i *
          ((φ point) i -
            ∑ j : Fin n,
              (φ point) (i.succAbove j) * fderiv ℝ ψ z (EuclideanSpace.single j (1 : ℝ))) := by
            -- Collect the common distinguished gradient coordinate into the explicit density.
            rw [show (φ point) i * gradient f point i = gradient f point i * (φ point) i by ring,
              hfactor]
            ring

/-- On a signed graph box, the outward-normal pairing times the gradient norm
is the tangent density times the signed distinguished gradient component. -/
lemma graphBoxBoundaryDensity_mul_norm_eq_commonDensity
    {n : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    {E : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (h_boundary : HasC2BoundaryIn Ω E)
    (i : Fin (n + 1))
    {U : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hU_subset : U ⊆ (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    {σ : ℝ}
    {C : Set (EuclideanSpace ℝ (Fin n))}
    {T : Set ℝ}
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hψ_cont : ContDiffOn ℝ 1 ψ C)
    (hbox_subsetU : insertCoordinateMap i '' (C ×ˢ T) ⊆ U)
    (hψ_memT : ∀ z ∈ C, ψ z ∈ T)
    (hzero_graph :
      ∀ p ∈ C ×ˢ T,
        h_boundary.boundary.definingFunction (insertCoordinateMap i p) = 0 ↔
          ψ p.1 = p.2)
    (φ : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)))
    {z : EuclideanSpace ℝ (Fin n)}
    (hz : z ∈ interior C) :
    σ * ‖gradient h_boundary.boundary.definingFunction (insertCoordinateMap i (z, ψ z))‖ *
        inner ℝ
          (φ (insertCoordinateMap i (z, ψ z)))
          (h_boundary.outwardNormal (insertCoordinateMap i (z, ψ z))) =
      (σ * gradient h_boundary.boundary.definingFunction (insertCoordinateMap i (z, ψ z)) i) *
        ((φ (insertCoordinateMap i (z, ψ z))) i -
          ∑ j : Fin n,
            (φ (insertCoordinateMap i (z, ψ z))) (i.succAbove j) *
              fderiv ℝ ψ z (EuclideanSpace.single j (1 : ℝ))) := by
  -- Multiply the unsigned graph density identity by the chosen chart sign `σ`.
  rw [mul_assoc,
    graphBoundaryPairing_mul_norm_eq_tangentDensity h_boundary i hU_subset hψ_cont
      hbox_subsetU hψ_memT hzero_graph φ hz]
  ring

/-- On a neighborhood where one fixed gradient
coordinate never vanishes, compact frontier pieces have finite codimension-`1`
Euclidean Hausdorff measure. -/
private lemma compactFrontierSurfaceMeasure_ne_top_of_fixedCoordinate
    {n : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    {E : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (h_boundary : HasC2BoundaryIn Ω E)
    (i : Fin (n + 1))
    {U : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hU_open : IsOpen U)
    (hU_subset : U ⊆ (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (hU_grad : ∀ x ∈ U, gradient h_boundary.boundary.definingFunction x i ≠ 0)
    {K : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hK_compact : IsCompact K)
    (hK_subset : K ⊆ frontier E ∩ U) :
    (MeasureTheory.Measure.euclideanHausdorffMeasure n) K ≠ ⊤ := by
  let μ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin (n + 1))) :=
    MeasureTheory.Measure.euclideanHausdorffMeasure n
  have hlocalCore :
      ∀ x : K,
        ∃ L : Set (EuclideanSpace ℝ (Fin (n + 1))),
          ∃ C : Set (EuclideanSpace ℝ (Fin n)),
          ∃ ψ : EuclideanSpace ℝ (Fin n) → ℝ,
            IsCompact L ∧
            (x : EuclideanSpace ℝ (Fin (n + 1))) ∈ interior L ∧
            L ⊆ U ∧
            IsCompact C ∧
            Convex ℝ C ∧
            ContDiffOn ℝ 1 ψ C ∧
            frontier E ∩ L ⊆
              ((fun z : EuclideanSpace ℝ (Fin n) ↦
                  EuclideanSpace.insertCoordinateMap i (z, ψ z)) '' C) := by
    intro x
    -- Each compact frontier point sits in one local graph core with the same fixed coordinate.
    exact fixedCoordinateFrontierGraphCore h_boundary i hU_open hU_subset hU_grad (hK_subset x.2)
  classical
  choose L C ψ hL_compact hxL hLU hC_compact hC_convex hψ_cont hgraph using hlocalCore
  have hcompactCore_cover :
      K ⊆ ⋃ x : K, interior (L x) := by
    intro x hx
    exact Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hxL ⟨x, hx⟩⟩
  obtain ⟨t, ht_cover⟩ :=
    hK_compact.elim_finite_subcover (fun x : K ↦ interior (L x))
      (fun _ ↦ isOpen_interior) hcompactCore_cover
  have hpiece_ne_top :
      ∀ x ∈ t, μ (K ∩ L x) ≠ ⊤ := by
    intro x hx
    have hpiece_subset_graph :
        K ∩ L x ⊆
          ((fun z : EuclideanSpace ℝ (Fin n) ↦
              EuclideanSpace.insertCoordinateMap i (z, ψ x z)) '' C x) := by
      intro y hy
      exact hgraph x ⟨(hK_subset hy.1).1, hy.2⟩
    have hgraph_ne_top :
        μ ((fun z : EuclideanSpace ℝ (Fin n) ↦
            EuclideanSpace.insertCoordinateMap i (z, ψ x z)) '' C x) ≠ ⊤ := by
      simpa [μ] using graphImage_surfaceMeasure_ne_top (hC_convex x) (hC_compact x) (hψ_cont x)
    have hpiece_le :
        μ (K ∩ L x) ≤
          μ ((fun z : EuclideanSpace ℝ (Fin n) ↦
              EuclideanSpace.insertCoordinateMap i (z, ψ x z)) '' C x) := by
      exact MeasureTheory.measure_mono hpiece_subset_graph
    exact ne_of_lt <| lt_of_le_of_lt hpiece_le hgraph_ne_top.lt_top
  have hmeasure_cover_le :
      μ K ≤ t.sum (fun x ↦ μ (K ∩ L x)) := by
    have hsubset_union :
        K ⊆ ⋃ x ∈ t, K ∩ L x := by
      intro y hy
      rcases Set.mem_iUnion₂.mp (ht_cover hy) with ⟨x, hxt, hyL⟩
      exact Set.mem_iUnion₂.mpr ⟨x, hxt, ⟨hy, interior_subset hyL⟩⟩
    calc
      μ K ≤ μ (⋃ x ∈ t, K ∩ L x) := by
        exact MeasureTheory.measure_mono hsubset_union
      _ ≤ t.sum (fun x ↦ μ (K ∩ L x)) := by
        simpa using
          (MeasureTheory.measure_biUnion_finset_le (μ := μ) t
            (fun x : K ↦ K ∩ L x))
  have hsum_ne_top : t.sum (fun x ↦ μ (K ∩ L x)) ≠ ⊤ := by
    exact ENNReal.sum_ne_top.2 hpiece_ne_top
  exact ne_of_lt <| lt_of_le_of_lt hmeasure_cover_le hsum_ne_top.lt_top

/-- A compact frontier piece of a `C²` boundary has
finite codimension-`1` Euclidean Hausdorff measure. -/
lemma compactFrontierSurfaceMeasure_ne_top
    {d : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    {E : Set (EuclideanSpace ℝ (Fin d))}
    (h_boundary : HasC2BoundaryIn Ω E)
    {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK_compact : IsCompact K)
    (hK_subset : K ⊆ frontier E) :
    (MeasureTheory.Measure.euclideanHausdorffMeasure (d - 1)) K ≠ ⊤ := by
  cases d with
  | zero =>
      have hfrontier : frontier E = ∅ := h_boundary.frontier_eq_empty_of_zeroDim
      have hK_empty : K = ∅ := by
        -- In dimension `0`, the regular boundary is empty, so every compact frontier piece is empty.
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro x hx
        simpa [hfrontier] using hK_subset hx
      simpa [hK_empty]
  | succ d =>
      obtain ⟨V, hV_open, hV_subsetΩ, hK_cover, hV_grad⟩ :=
        h_boundary.existsFiniteCoordinateGradientCoverOnCompact hK_compact hK_subset
      let μ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin (d + 1))) :=
        MeasureTheory.Measure.euclideanHausdorffMeasure d
      have hlocalCore :
          ∀ x : K,
            ∃ i : Fin (d + 1),
              ∃ L : Set (EuclideanSpace ℝ (Fin (d + 1))),
                IsCompact L ∧
                (x : EuclideanSpace ℝ (Fin (d + 1))) ∈ interior L ∧
                L ⊆ V i := by
        intro x
        rcases Set.mem_iUnion.mp (hK_cover x.2) with ⟨i, hxi⟩
        have hx_subset : ({(x : EuclideanSpace ℝ (Fin (d + 1)))} :
            Set (EuclideanSpace ℝ (Fin (d + 1)))) ⊆ V i := by
          intro y hy
          have hy_eq : y = (x : EuclideanSpace ℝ (Fin (d + 1))) := by
            simpa using hy
          simpa [hy_eq] using hxi
        obtain ⟨L, hL_compact, hxL, hLV⟩ :=
          exists_compact_between isCompact_singleton (hV_open i) hx_subset
        refine ⟨i, L, hL_compact, ?_, hLV⟩
        exact hxL (by simp)
      classical
      choose i L hL_compact hxL hLV using hlocalCore
      have hcompactCore_cover :
          K ⊆ ⋃ x : K, interior (L x) := by
        intro x hx
        exact Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hxL ⟨x, hx⟩⟩
      obtain ⟨t, ht_cover⟩ :=
        hK_compact.elim_finite_subcover (fun x : K ↦ interior (L x))
          (fun _ ↦ isOpen_interior) hcompactCore_cover
      have hpiece_ne_top :
          ∀ x ∈ t, μ (K ∩ L x) ≠ ⊤ := by
        intro x hx
        have hpiece_compact : IsCompact (K ∩ L x) := by
          exact hK_compact.inter_right (hL_compact x).isClosed
        have hpiece_subset :
            K ∩ L x ⊆ frontier E ∩ V (i x) := by
          intro y hy
          refine ⟨hK_subset hy.1, hLV x hy.2⟩
        exact
          compactFrontierSurfaceMeasure_ne_top_of_fixedCoordinate h_boundary (i x)
            (hV_open (i x)) (hV_subsetΩ (i x))
            (fun y hy ↦ hV_grad (i x) y hy) hpiece_compact hpiece_subset
      have hmeasure_cover_le :
          μ K ≤ t.sum (fun x ↦ μ (K ∩ L x)) := by
        have hsubset_union :
            K ⊆ ⋃ x ∈ t, K ∩ L x := by
          intro y hy
          rcases Set.mem_iUnion₂.mp (ht_cover hy) with ⟨x, hxt, hyL⟩
          exact Set.mem_iUnion₂.mpr ⟨x, hxt, ⟨hy, interior_subset hyL⟩⟩
        calc
          μ K ≤ μ (⋃ x ∈ t, K ∩ L x) := by
            exact MeasureTheory.measure_mono hsubset_union
          _ ≤ t.sum (fun x ↦ μ (K ∩ L x)) := by
            simpa using
              (MeasureTheory.measure_biUnion_finset_le (μ := μ) t
                (fun x : K ↦ K ∩ L x))
      have hsum_ne_top : t.sum (fun x ↦ μ (K ∩ L x)) ≠ ⊤ := by
        exact ENNReal.sum_ne_top.2 hpiece_ne_top
      exact ne_of_lt <|
        lt_of_le_of_lt hmeasure_cover_le hsum_ne_top.lt_top

/-- The boundary pairing of a continuous compactly
supported field is integrable along `frontier E`. -/
lemma boundaryFluxIntegrable_of_continuous_compactSupport
    {d : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    {E : Set (EuclideanSpace ℝ (Fin d))}
    (h_boundary : HasC2BoundaryIn Ω E)
    (φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hφ_cont : Continuous φ)
    (hφ_compact : HasCompactSupport φ) :
    MeasureTheory.IntegrableOn
      (fun x ↦ inner ℝ (φ x) (h_boundary.outwardNormal x))
      (frontier E)
      (MeasureTheory.Measure.euclideanHausdorffMeasure (d - 1)) := by
  let μ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin d)) :=
    MeasureTheory.Measure.euclideanHausdorffMeasure (d - 1)
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦
    inner ℝ (φ x) (h_boundary.outwardNormal x)
  have hg_cont : ContinuousOn g (frontier E) := by
    -- Both factors in the boundary pairing are continuous along `frontier E`.
    simpa [g] using
      hφ_cont.continuousOn.inner h_boundary.isOutwardNormal.contDiffOn_normal.continuousOn
  have hcore_compact : IsCompact (frontier E ∩ tsupport φ) := by
    -- The field only contributes on the compact frontier-support core.
    simpa [Set.inter_comm] using hφ_compact.isCompact.inter_right isClosed_frontier
  have hg_support_subset : Function.support g ⊆ tsupport φ := by
    intro x hx
    have hφ_nonzero : φ x ≠ 0 := by
      intro hφ_zero
      exact hx <| by simpa [g, hφ_zero]
    exact subset_tsupport φ hφ_nonzero
  have hcore_subset : frontier E ∩ tsupport φ ⊆ frontier E := by
    intro x hx
    exact hx.1
  have hμ_core_ne_top : μ (frontier E ∩ tsupport φ) ≠ ⊤ := by
    -- The regular boundary structure supplies finite surface measure on compact frontier patches.
    simpa [μ] using
      compactFrontierSurfaceMeasure_ne_top h_boundary hcore_compact hcore_subset
  have hg_integrable_core : MeasureTheory.IntegrableOn g (frontier E ∩ tsupport φ) μ := by
    -- Continuity on the compact core gives integrability once the surface measure is finite.
    exact
      (hg_cont.mono fun x hx ↦ hx.1).integrableOn_of_subset_isCompact
        hcore_compact hcore_compact.isClosed.measurableSet subset_rfl hμ_core_ne_top
  have hg_integrable_support :
      MeasureTheory.IntegrableOn g (frontier E ∩ Function.support g) μ := by
    -- Shrink from the field support to the actual support of the boundary integrand.
    refine hg_integrable_core.mono_set ?_
    intro x hx
    exact ⟨hx.1, hg_support_subset hx.2⟩
  exact MeasureTheory.IntegrableOn.of_inter_support
    isClosed_frontier.measurableSet hg_integrable_support

end HasC2BoundaryIn

end VariationalRegularization
