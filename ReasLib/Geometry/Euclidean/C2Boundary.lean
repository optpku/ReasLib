/-
Integration reference: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, ReasBook, Yifan Bai, Wanli Ma, Zichen Wang
-/

module

public import ReasLib.Analysis.Calculus.SmoothCutoff
public import Mathlib.Analysis.Complex.Tietze
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Basic.Real.Sign
public import Mathlib.Topology.ShrinkingLemma

/-!
# Regular Euclidean boundaries

A regular twice continuously differentiable defining function describes a sublevel
set and its frontier, with a prescribed outward unit normal on the frontier.
-/

public section

noncomputable section

open scoped ENNReal

namespace VariationalRegularization

/-- A C² defining function presents E as the nonpositive sublevel in Ω and its
frontier as the zero set there, with nonvanishing derivative on the frontier. -/
structure C2BoundaryIn
    {d : ℕ}
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
    (E : Set (EuclideanSpace ℝ (Fin d))) where
  definingFunction : EuclideanSpace ℝ (Fin d) → ℝ
  contDiffOn_definingFunction : ContDiffOn ℝ 2 definingFunction (Ω : Set (EuclideanSpace ℝ (Fin d)))
  frontier_eq_zeroSet :
    frontier E =
      {x | x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))) ∧ definingFunction x = 0}
  /-- The set E itself is the nonpositive sublevel in Ω. -/
  interior_eq_nonpos :
    E = {x | x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))) ∧ definingFunction x ≤ 0}
  regular_on_frontier :
    ∀ x ∈ frontier E, fderiv ℝ definingFunction x ≠ 0

/-- `IsOutwardUnitNormalIn Ω E h_boundary n` records that `n` is the outward
unit normal field attached to the `C²` boundary datum `h_boundary`. -/
structure IsOutwardUnitNormalIn
    {d : ℕ}
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
    (E : Set (EuclideanSpace ℝ (Fin d)))
    (h_boundary : C2BoundaryIn Ω E)
    (n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : Prop where
  contDiffOn_normal : ContDiffOn ℝ 1 n (frontier E)
  norm_eq_one : ∀ x ∈ frontier E, ‖n x‖ = 1
  gradient_eq_pos_smul :
    ∀ x ∈ frontier E, ∃ c : ℝ, 0 < c ∧ gradient h_boundary.definingFunction x = c • n x

/-- A regular C² boundary equipped with an outward unit normal positively aligned
with the defining-function gradient on the frontier. -/
structure HasC2BoundaryIn
    {d : ℕ}
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
    (E : Set (EuclideanSpace ℝ (Fin d))) where
  boundary : C2BoundaryIn Ω E
  outwardNormal : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)
  isOutwardNormal : IsOutwardUnitNormalIn Ω E boundary outwardNormal

/-- Package a `C²` boundary datum together with its outward unit normal field. -/
@[expose] def HasC2BoundaryIn.ofBoundaryAndNormal
    {d : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    {E : Set (EuclideanSpace ℝ (Fin d))}
    (boundary : C2BoundaryIn Ω E)
    (outwardNormal : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (isOutwardNormal : IsOutwardUnitNormalIn Ω E boundary outwardNormal) :
    HasC2BoundaryIn Ω E :=
  ⟨boundary, outwardNormal, isOutwardNormal⟩

namespace HasC2BoundaryIn

/-- A packaged `C²` boundary presentation forces `E` to lie inside `Ω`. -/
theorem subset
    {d : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    {E : Set (EuclideanSpace ℝ (Fin d))}
    (h_boundary : HasC2BoundaryIn Ω E) :
    E ⊆ (Ω : Set (EuclideanSpace ℝ (Fin d))) := by
  intro x hx
  rw [h_boundary.boundary.interior_eq_nonpos] at hx
  exact hx.1

/-- A packaged `C²` boundary presentation forces `frontier E` to lie inside `Ω`. -/
theorem frontier_subset
    {d : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    {E : Set (EuclideanSpace ℝ (Fin d))}
    (h_boundary : HasC2BoundaryIn Ω E) :
    frontier E ⊆ (Ω : Set (EuclideanSpace ℝ (Fin d))) := by
  intro x hx
  rw [h_boundary.boundary.frontier_eq_zeroSet] at hx
  exact hx.1

/-- In dimension `0`, the regularity clause forces the
frontier to be empty. -/
lemma frontier_eq_empty_of_zeroDim
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 0))}
    {E : Set (EuclideanSpace ℝ (Fin 0))}
    (h_boundary : HasC2BoundaryIn Ω E) :
    frontier E = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro x hx
  have hgrad : gradient h_boundary.boundary.definingFunction x = 0 := by
    -- The zero-dimensional ambient space is subsingleton, so every vector is `0`.
    exact Subsingleton.elim _ _
  have hfderiv : fderiv ℝ h_boundary.boundary.definingFunction x = 0 := by
    -- Transport the zero-gradient statement back to the Fréchet derivative.
    rw [← toDual_gradient (𝕜 := ℝ) (F := EuclideanSpace ℝ (Fin 0))
      (f := h_boundary.boundary.definingFunction) (x := x), hgrad]
    simp
  exact (h_boundary.boundary.regular_on_frontier x hx) hfderiv

/-- The signed outward normal on `frontier E` extends
continuously to the closed unit ball of the ambient Euclidean space. -/
theorem continuousNormalExtension
    {d : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    {E : Set (EuclideanSpace ℝ (Fin d))}
    (h_boundary : HasC2BoundaryIn Ω E)
    (f₀ : ℝ) :
    ∃ g : C(EuclideanSpace ℝ (Fin d), EuclideanSpace ℝ (Fin d)),
      (∀ x, ‖g x‖ ≤ 1) ∧
      ∀ x ∈ frontier E, g x = Real.sign f₀ • h_boundary.outwardNormal x := by
  let nFront :
      C(frontier E, EuclideanSpace ℝ (Fin d)) :=
    ⟨fun x ↦ Real.sign f₀ • h_boundary.outwardNormal x, by
      -- Restrict the boundary `C¹` normal field to a continuous map on `frontier E`.
      exact continuousOn_iff_continuous_domRestrict.mp
        (h_boundary.isOutwardNormal.contDiffOn_normal.continuousOn.const_smul (Real.sign f₀))⟩
  have hFront_mem :
      ∀ x : frontier E, nFront x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 := by
    intro x
    -- The outward normal has unit norm on `frontier E`, and `|sign f₀| ≤ 1`.
    have hnorm : ‖nFront x‖ ≤ 1 := by
      change ‖Real.sign f₀ • h_boundary.outwardNormal x‖ ≤ 1
      rw [norm_smul, h_boundary.isOutwardNormal.norm_eq_one x x.2, mul_one]
      rcases lt_trichotomy f₀ 0 with hf₀ | rfl | hf₀
      · simp [Real.sign_of_neg hf₀]
      · simp
      · simp [Real.sign_of_pos hf₀]
    simpa [Metric.mem_closedBall, dist_zero_right] using hnorm
  obtain ⟨g, hg_mem, hg_restrict⟩ :=
    ContinuousMap.exists_forall_mem_restrict_eq isClosed_frontier nFront hFront_mem
  refine ⟨g, ?_, ?_⟩
  · intro x
    simpa [Metric.mem_closedBall, dist_zero_right] using hg_mem x
  · intro x hx
    have hrestrict :=
      congrArg
        (fun f : C(frontier E, EuclideanSpace ℝ (Fin d)) => f ⟨x, hx⟩)
        hg_restrict
    change g x = f₀.sign • h_boundary.outwardNormal x at hrestrict
    exact hrestrict

/-- A compact piece of `frontier E` has an ambient open
neighborhood whose closure stays in `Ω` and on which the defining-function
gradient never vanishes. -/
lemma existsFrontierNeighborhoodGradientNeZeroOnCompact
    {d : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    {E : Set (EuclideanSpace ℝ (Fin d))}
    (h_boundary : HasC2BoundaryIn Ω E)
    {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK_compact : IsCompact K)
    (hK_subset : K ⊆ frontier E) :
    ∃ U : Set (EuclideanSpace ℝ (Fin d)),
      IsOpen U ∧
      K ⊆ U ∧
      closure U ⊆ (Ω : Set (EuclideanSpace ℝ (Fin d))) ∧
      ∀ x ∈ U, gradient h_boundary.boundary.definingFunction x ≠ 0 := by
  let f := h_boundary.boundary.definingFunction
  let U₀ : Set (EuclideanSpace ℝ (Fin d)) :=
    (Ω : Set (EuclideanSpace ℝ (Fin d))) ∩
      {x | fderiv ℝ f x ≠ 0}
  have hU₀_open : IsOpen U₀ := by
    -- The `C²` defining function has continuous derivative on the open ambient domain `Ω`.
    refine
      (h_boundary.boundary.contDiffOn_definingFunction.continuousOn_fderiv_of_isOpen
        Ω.2 (by norm_num)).isOpen_inter_preimage Ω.2
        (isClosed_singleton : IsClosed
          ({0} : Set ((EuclideanSpace ℝ (Fin d)) →L[ℝ] ℝ))).isOpen_compl
  have hK_subset_U₀ : K ⊆ U₀ := by
    intro x hx
    refine ⟨h_boundary.frontier_subset (hK_subset hx), ?_⟩
    exact h_boundary.boundary.regular_on_frontier x (hK_subset hx)
  obtain ⟨U, hU_open, hKU, hUclosure⟩ :=
    normal_exists_closure_subset hK_compact.isClosed hU₀_open hK_subset_U₀
  refine ⟨U, hU_open, hKU, ?_, ?_⟩
  · -- The refined neighborhood still has compact closure inside `Ω`.
    exact fun x hx ↦ (hUclosure hx).1
  · intro x hxU
    have hxU₀ : x ∈ U₀ := hUclosure (subset_closure hxU)
    intro hgrad_zero
    have hfderiv_zero : fderiv ℝ f x = 0 := by
      rw [← toDual_gradient (𝕜 := ℝ) (F := EuclideanSpace ℝ (Fin d)) (f := f) (x := x), hgrad_zero]
      simp
    exact hxU₀.2 hfderiv_zero

/-- On an open subset of `Ω`, the defining-function
gradient is `C¹`. -/
lemma contDiffOn_gradient
    {d : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    {E : Set (EuclideanSpace ℝ (Fin d))}
    (h_boundary : HasC2BoundaryIn Ω E)
    {U : Set (EuclideanSpace ℝ (Fin d))}
    (hU_open : IsOpen U)
    (hU_subset : U ⊆ (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    ContDiffOn ℝ 1 (gradient h_boundary.boundary.definingFunction) U := by
  let f := h_boundary.boundary.definingFunction
  have hfderiv : ContDiffOn ℝ 1 (fderiv ℝ f) U := by
    -- Restrict the ambient `C²` regularity to the open patch `U` and differentiate once.
    simpa [f] using
      (h_boundary.boundary.contDiffOn_definingFunction.mono hU_subset).fderiv_of_isOpen
        (m := 1) hU_open (by norm_num)
  have hgrad' :
      ContDiffOn ℝ 1
        (fun x : EuclideanSpace ℝ (Fin d) =>
          (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm (fderiv ℝ f x))
        U := by
    -- The gradient is the inverse Riesz transform applied to the Fréchet derivative.
    exact
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.contDiff.comp_contDiffOn
        hfderiv
  have hEq :
      (fun x : EuclideanSpace ℝ (Fin d) =>
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm (fderiv ℝ f x)) =
      gradient f := by
    funext x
    apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).injective
    simp [f]
  simpa [hEq] using hgrad'

/-- A compact frontier piece can be covered by the
finitely many coordinate patches on which one fixed gradient component is
nonzero. -/
lemma existsFiniteCoordinateGradientCoverOnCompact
    {d : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    {E : Set (EuclideanSpace ℝ (Fin d))}
    (h_boundary : HasC2BoundaryIn Ω E)
    {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK_compact : IsCompact K)
    (hK_subset : K ⊆ frontier E) :
    ∃ V : Fin d → Set (EuclideanSpace ℝ (Fin d)),
      (∀ i, IsOpen (V i)) ∧
      (∀ i, V i ⊆ (Ω : Set (EuclideanSpace ℝ (Fin d)))) ∧
      K ⊆ ⋃ i, V i ∧
      ∀ i x, x ∈ V i →
        gradient h_boundary.boundary.definingFunction x i ≠ 0 := by
  obtain ⟨U, hU_open, hKU, hUclosure, hU_grad⟩ :=
    h_boundary.existsFrontierNeighborhoodGradientNeZeroOnCompact hK_compact hK_subset
  have hU_subset : U ⊆ (Ω : Set (EuclideanSpace ℝ (Fin d))) := by
    -- The refined neighborhood stays inside `Ω` because it is contained in its closure.
    exact subset_closure.trans hUclosure
  have hgrad_cont :
      ContinuousOn (gradient h_boundary.boundary.definingFunction) U := by
    -- We only need continuity of the gradient to make the coordinate-nonzero patches open.
    exact (h_boundary.contDiffOn_gradient hU_open hU_subset).continuousOn
  let V : Fin d → Set (EuclideanSpace ℝ (Fin d)) := fun i =>
    U ∩ (fun x : EuclideanSpace ℝ (Fin d) =>
      gradient h_boundary.boundary.definingFunction x i) ⁻¹' ({0} : Set ℝ)ᶜ
  refine ⟨V, ?_, ?_, ?_, ?_⟩
  · intro i
    have hcoord_cont :
        ContinuousOn
          (fun x : EuclideanSpace ℝ (Fin d) =>
            gradient h_boundary.boundary.definingFunction x i)
          U := by
      exact
        (PiLp.continuous_apply (p := 2) (β := fun _ : Fin d => ℝ) i).comp_continuousOn hgrad_cont
    -- Each coordinate-nonzero patch is open inside the regular neighborhood `U`.
    simpa [V] using
      hcoord_cont.isOpen_inter_preimage hU_open
        (isClosed_singleton : IsClosed ({0} : Set ℝ)).isOpen_compl
  · intro i x hx
    exact hU_subset hx.1
  · intro x hxK
    have hxU : x ∈ U := hKU hxK
    have hxCoord :
        ∃ i : Fin d, gradient h_boundary.boundary.definingFunction x i ≠ 0 := by
      by_contra hCoord
      apply hU_grad x hxU
      ext i
      have hi : ¬ gradient h_boundary.boundary.definingFunction x i ≠ 0 := by
        exact fun hi ↦ hCoord ⟨i, hi⟩
      simpa using hi
    rcases hxCoord with ⟨i, hi⟩
    refine Set.mem_iUnion.mpr ⟨i, ?_⟩
    exact ⟨hxU, hi⟩
  · intro i x hx
    exact hx.2

/-- On the frontier, the normalized defining-function
gradient recovers the packaged outward unit normal. -/
lemma normalizedGradient_eq_outwardNormal_onFrontier
    {d : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    {E : Set (EuclideanSpace ℝ (Fin d))}
    (h_boundary : HasC2BoundaryIn Ω E)
    {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ frontier E) :
    ((‖gradient h_boundary.boundary.definingFunction x‖)⁻¹ : ℝ) •
        gradient h_boundary.boundary.definingFunction x =
      h_boundary.outwardNormal x := by
  -- Rewrite the gradient as a positive scalar multiple of the unit normal and normalize it.
  rcases h_boundary.isOutwardNormal.gradient_eq_pos_smul x hx with ⟨c, hc_pos, hgrad⟩
  rw [hgrad, norm_smul, Real.norm_eq_abs, h_boundary.isOutwardNormal.norm_eq_one x hx, mul_one,
    abs_of_pos hc_pos, smul_smul, inv_mul_cancel₀ hc_pos.ne', one_smul]

end HasC2BoundaryIn

/-- On an open regular neighborhood, the normalized
defining-function gradient is `C¹`. -/
lemma contDiffOn_normalizedGradient
    {d : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    {E : Set (EuclideanSpace ℝ (Fin d))}
    (h_boundary : HasC2BoundaryIn Ω E)
    {U : Set (EuclideanSpace ℝ (Fin d))}
    (hU_open : IsOpen U)
    (hU_subset : U ⊆ (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hU_grad : ∀ x ∈ U, gradient h_boundary.boundary.definingFunction x ≠ 0) :
    ContDiffOn ℝ 1
      (fun x =>
        ((‖gradient h_boundary.boundary.definingFunction x‖)⁻¹ : ℝ) •
          gradient h_boundary.boundary.definingFunction x)
      U := by
  let f := h_boundary.boundary.definingFunction
  have hfderiv : ContDiffOn ℝ 1 (fderiv ℝ f) U := by
    -- A `C²` defining function has a `C¹` Fréchet derivative on every open subdomain.
    simpa [f] using
      (h_boundary.boundary.contDiffOn_definingFunction.mono hU_subset).fderiv_of_isOpen
        (m := 1) hU_open (by norm_num)
  have hgrad : ContDiffOn ℝ 1 (gradient f) U := by
    -- The gradient is just the inverse Riesz map applied to the Fréchet derivative.
    have hgrad' :
        ContDiffOn ℝ 1
          (fun x : EuclideanSpace ℝ (Fin d) =>
            (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm (fderiv ℝ f x))
          U := by
      exact
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.contDiff.comp_contDiffOn
          hfderiv
    have hEq :
        (fun x : EuclideanSpace ℝ (Fin d) =>
          (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm (fderiv ℝ f x)) =
        gradient f := by
      funext x
      apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).injective
      simp [f]
    simpa [hEq]
      using hgrad'
  have hnorm :
      ContDiffOn ℝ 1 (fun x => ‖gradient f x‖) U := by
    -- The norm is smooth away from the zero gradient locus.
    exact ContDiffOn.norm ℝ hgrad fun x hx => hU_grad x hx
  have hinv :
      ContDiffOn ℝ 1 (fun x => ((‖gradient f x‖)⁻¹ : ℝ)) U := by
    -- Invert the norm only on the regular neighborhood where it never vanishes.
    exact hnorm.inv fun x hx => norm_ne_zero_iff.mpr (hU_grad x hx)
  -- Multiply the scalar reciprocal by the gradient to obtain the normalized field.
  exact hinv.smul hgrad

namespace HasC2BoundaryIn

/-- A compact frontier piece admits a `C¹` cutoff whose
support stays inside a neighborhood where the defining-function gradient never
vanishes. -/
lemma existsFrontierCutoffWithRegularSupport
    {d : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    {E : Set (EuclideanSpace ℝ (Fin d))}
    (h_boundary : HasC2BoundaryIn Ω E)
    {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK_compact : IsCompact K)
    (hK_subset : K ⊆ frontier E) :
    ∃ χ : EuclideanSpace ℝ (Fin d) → ℝ,
      ∃ U : Set (EuclideanSpace ℝ (Fin d)),
      IsOpen U ∧
      ContDiff ℝ 1 χ ∧
      HasCompactSupport χ ∧
      tsupport χ ⊆ U ∧
      U ⊆ (Ω : Set (EuclideanSpace ℝ (Fin d))) ∧
      Set.EqOn χ 1 K ∧
      (∀ x, χ x ∈ Set.Icc (0 : ℝ) 1) ∧
      ∀ x ∈ U, gradient h_boundary.boundary.definingFunction x ≠ 0 := by
  obtain ⟨U, hU_open, hKU, hUclosure, hU_grad⟩ :=
    h_boundary.existsFrontierNeighborhoodGradientNeZeroOnCompact hK_compact hK_subset
  obtain ⟨χ, hχ_smooth, hχ_compact, hχ_subsetU, hχ_one, hχ_range⟩ :=
    SmoothCutoff.exists_compact_contDiff_one_on (Ω := ⟨U, hU_open⟩) hK_compact hKU
  have hχ_cont : ContDiff ℝ 1 χ := hχ_smooth.of_le (by simp)
  refine ⟨χ, U, hU_open, hχ_cont, hχ_compact, hχ_subsetU, ?_, hχ_one, hχ_range, hU_grad⟩
  exact subset_closure.trans hUclosure

/-- A compact frontier piece admits a thicker compact
core inside the regular neighborhood on which the cutoff is identically `1`. -/
lemma existsThickFrontierCutoffWithRegularSupport
    {d : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    {E : Set (EuclideanSpace ℝ (Fin d))}
    (h_boundary : HasC2BoundaryIn Ω E)
    {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK_compact : IsCompact K)
    (hK_subset : K ⊆ frontier E) :
    ∃ χ : EuclideanSpace ℝ (Fin d) → ℝ,
      ∃ U L : Set (EuclideanSpace ℝ (Fin d)),
      IsOpen U ∧
      IsCompact L ∧
      K ⊆ interior L ∧
      ContDiff ℝ 1 χ ∧
      HasCompactSupport χ ∧
      tsupport χ ⊆ U ∧
      L ⊆ U ∧
      U ⊆ (Ω : Set (EuclideanSpace ℝ (Fin d))) ∧
      Set.EqOn χ 1 L ∧
      (∀ x, χ x ∈ Set.Icc (0 : ℝ) 1) ∧
      ∀ x ∈ U, gradient h_boundary.boundary.definingFunction x ≠ 0 := by
  obtain ⟨U, hU_open, hKU, hUclosure, hU_grad⟩ :=
    h_boundary.existsFrontierNeighborhoodGradientNeZeroOnCompact hK_compact hK_subset
  obtain ⟨L, hL_compact, hKL, hLU⟩ :=
    exists_compact_between hK_compact hU_open hKU
  obtain ⟨χ, hχ_smooth, hχ_compact, hχ_subsetU, hχ_one, hχ_range⟩ :=
    SmoothCutoff.exists_compact_contDiff_one_on (Ω := ⟨U, hU_open⟩) hL_compact hLU
  have hχ_cont : ContDiff ℝ 1 χ := hχ_smooth.of_le (by simp)
  refine ⟨χ, U, L, hU_open, hL_compact, hKL, hχ_cont, hχ_compact, hχ_subsetU, hLU, ?_,
    hχ_one, hχ_range, hU_grad⟩
  -- The regular neighborhood still sits inside the ambient open set `Ω`.
  exact subset_closure.trans hUclosure

/-- If the support of a field avoids `frontier E`,
then the closure of the part of its support lying in `E` already sits inside
`interior E`. -/
lemma closureInterTsupportSubsetInteriorOfFrontierDisjoint
    {d : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    {E : Set (EuclideanSpace ℝ (Fin d))}
    (_h_boundary : HasC2BoundaryIn Ω E)
    {φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hφ_frontier_disjoint : tsupport φ ∩ frontier E = ∅) :
    closure (E ∩ tsupport φ) ⊆ interior E := by
  intro x hx
  have hxClosureE : x ∈ closure E := closure_mono Set.inter_subset_left hx
  have hxSupport : x ∈ tsupport φ := by
    simpa only [IsClosed.closure_eq (isClosed_tsupport φ)] using
      (closure_mono Set.inter_subset_right hx)
  have hxNotFrontier : x ∉ frontier E := by
    have hnotMem : x ∉ tsupport φ ∩ frontier E := by
      simpa [hφ_frontier_disjoint]
    exact fun hxFrontier ↦ hnotMem ⟨hxSupport, hxFrontier⟩
  have hxInteriorOrFrontier : x ∈ interior E ∪ frontier E := by
    simpa [closure_eq_interior_union_frontier] using hxClosureE
  -- A closure point of `E` outside the frontier must already lie in the interior.
  exact hxInteriorOrFrontier.resolve_right hxNotFrontier

end HasC2BoundaryIn

end VariationalRegularization
