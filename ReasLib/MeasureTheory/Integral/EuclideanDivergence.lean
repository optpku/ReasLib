/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, ReasBook, Yifan Bai, Wanli Ma, Zichen Wang
Integration reference: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.DivergenceTheorem

/-!
# Divergence on Euclidean space

The divergence is the sum of the diagonal derivatives. For a compactly supported C¹
field its whole-space volume integral vanishes, by applying the divergence theorem on
a box containing the support in its interior.
-/

public section

noncomputable section

open scoped ContDiff

namespace EuclideanSpace

variable {d : ℕ}

/-- The divergence of a Euclidean vector field is the sum of its diagonal derivatives. -/
@[expose]
def divergence (φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin d, fderiv ℝ φ x (EuclideanSpace.single i (1 : ℝ)) i

/-- At each point, the divergence is the sum of the coordinate derivatives along the
corresponding coordinate directions. -/
theorem divergence_apply
    (φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    divergence φ x = ∑ i : Fin d, fderiv ℝ φ x (EuclideanSpace.single i (1 : ℝ)) i := rfl

/-- Each diagonal derivative in the coordinate divergence of a C¹ field is continuous. -/
lemma continuous_divergence_summand
    {φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hφ_cont : ContDiff ℝ 1 φ)
    (i : Fin d) :
    Continuous
      (fun x ↦
        (fderiv ℝ φ x (EuclideanSpace.single i (1 : ℝ))) i) := by
  -- Keep the derivative evaluation in the `PiLp` normal form that Lean already uses for
  -- Euclidean coordinates, then project to one scalar coordinate.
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

/-- The divergence of a C¹ Euclidean vector field is continuous. -/
lemma continuous_divergence
    {φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hφ_cont : ContDiff ℝ 1 φ) :
    Continuous (divergence φ) := by
  exact continuous_finsetSum Finset.univ fun i _ ↦
    continuous_divergence_summand hφ_cont i

/-- The divergence of a Euclidean vector field vanishes outside its topological support. -/
lemma divergence_eq_zero_of_notMem_tsupport
    {φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∉ tsupport φ) :
    divergence φ x = 0 := by
  -- Each coordinate derivative vanishes once the field is locally zero.
  simp [divergence_apply, fderiv_of_notMem_tsupport (𝕜 := ℝ) hx]

/-- In positive dimension, the volume integral of the divergence of a compactly
supported C¹ field vanishes. -/
private lemma integral_divergence_eq_zero_of_succ
    {n : ℕ}
    (φ : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)))
    (hφ_cont : ContDiff ℝ 1 φ)
    (hφ_compact : HasCompactSupport φ) :
    ∫ x, divergence φ x ∂MeasureTheory.volume = 0 := by
  let divφ := divergence φ
  have hdiv_cont : Continuous divφ := by
    -- The divergence is continuous because `φ` is `C¹`.
    simpa [divφ] using continuous_divergence hφ_cont
  have hdiv_support_subset : Function.support divφ ⊆ tsupport φ := by
    -- Outside the topological support of `φ`, every divergence summand vanishes.
    intro x hx
    by_contra hxφ
    exact hx <| by
      simpa [divφ] using divergence_eq_zero_of_notMem_tsupport (φ := φ) hxφ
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
  -- The box theorem uses the coordinatewise preorder transported along the equivalence.
  let coordOrder : Preorder (EuclideanSpace ℝ (Fin (n + 1))) := Preorder.lift eL
  let a : EuclideanSpace ℝ (Fin (n + 1)) :=
    show EuclideanSpace ℝ (Fin (n + 1)) from
      WithLp.toLp 2 (fun _ : Fin (n + 1) ↦ -R)
  let b : EuclideanSpace ℝ (Fin (n + 1)) :=
    show EuclideanSpace ℝ (Fin (n + 1)) from
      WithLp.toLp 2 (fun _ : Fin (n + 1) ↦ R)
  let box := @Set.Icc _ coordOrder a b
  have hab : eL a ≤ eL b := by
    intro i
    change eL a i ≤ eL b i
    simp [eL, a, b, hR_pos.le]
  have hball_subset_box :
      Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) R ⊆ box := by
    -- A point of norm `< R` has every coordinate between `-R` and `R`.
    intro x hx
    change eL a ≤ eL x ∧ eL x ≤ eL b
    constructor
    · intro i
      have hcoord :
          |x i| < R := by
        calc
          |x i| = ‖x i‖ := by rw [Real.norm_eq_abs]
          _ ≤ ‖x‖ := PiLp.norm_apply_le x i
          _ < R := by simpa [Metric.mem_ball, dist_zero_right] using hx
      have hcoord' := (abs_lt.mp hcoord).1
      change eL a i ≤ eL x i
      exact le_of_lt (by simpa [eL, a] using hcoord')
    · intro i
      have hcoord :
          |x i| < R := by
        calc
          |x i| = ‖x i‖ := by rw [Real.norm_eq_abs]
          _ ≤ ‖x‖ := PiLp.norm_apply_le x i
          _ < R := by simpa [Metric.mem_ball, dist_zero_right] using hx
      have hcoord' := (abs_lt.mp hcoord).2
      change eL x i ≤ eL b i
      exact le_of_lt (by simpa [eL, b] using hcoord')
  have hdiv_zero_outsideBox : ∀ x ∉ box, divφ x = 0 := by
    -- The divergence vanishes outside the enclosing cube because `φ` itself does.
    intro x hxBox
    exact image_eq_zero_of_notMem_tsupport <| fun hxdiv ↦
      hxBox (hball_subset_box (htsupport_ball (hdiv_tsupport_subset_tsupport hxdiv)))
  let coord : Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun i x ↦ φ x i
  let coordDeriv :
      Fin (n + 1) →
        EuclideanSpace ℝ (Fin (n + 1)) →
          EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ :=
    fun i x ↦ (EuclideanSpace.proj (𝕜 := ℝ) i).comp (fderiv ℝ φ x)
  have hIcc_compact : IsCompact box := by
    change IsCompact (eL ⁻¹' Set.Icc (eL a) (eL b))
    exact (eL.toHomeomorph.isCompact_preimage).2
      (isCompact_Icc : IsCompact (Set.Icc (eL a) (eL b)))
  have hbox_integral :
      ∫ x in box, divφ x ∂(MeasureTheory.volume) = 0 := by
    have hcube :
        ∫ x in box, divφ x ∂(MeasureTheory.volume) =
          ∑ i : Fin (n + 1),
            ((∫ x in Set.Icc (eL a ∘ i.succAbove) (eL b ∘ i.succAbove),
                coord i (eL.symm <| i.insertNth (eL b i) x) ∂MeasureTheory.volume) -
              ∫ x in Set.Icc (eL a ∘ i.succAbove) (eL b ∘ i.succAbove),
                coord i (eL.symm <| i.insertNth (eL a i) x) ∂MeasureTheory.volume) := by
      -- Transport the field to coordinate space and apply the box divergence theorem there.
      refine @MeasureTheory.integral_divergence_of_hasFDerivAt_off_countable_of_equiv
        ℝ _ _ n (EuclideanSpace ℝ (Fin (n + 1))) _ _ coordOrder _ _
        eL (fun _ _ ↦ Iff.rfl)
        (by
          change MeasureTheory.MeasurePreserving
            (@WithLp.ofLp 2 (Fin (n + 1) → ℝ))
          exact PiLp.volume_preserving_ofLp (Fin (n + 1)))
        coord coordDeriv ∅ (by simp) a b hab ?_ ?_ divφ ?_ ?_
      · intro i
        exact ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp hφ_cont.continuous).continuousOn
      · intro x _ i
        -- Differentiate the `i`th coordinate by composing with the continuous linear projection.
        exact ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x
          ((hφ_cont.differentiable_one x).hasFDerivAt))
      · intro x
        -- This identifies the theorem's packaged divergence with the coordinate divergence.
        simp [divφ, divergence_apply, coordDeriv, eL, PiLp.toLp_single]
      · -- Continuity on the compact cube gives integrability of the divergence there.
        exact hdiv_cont.continuousOn.integrableOn_compact hIcc_compact
    have hfront_zero :
        ∀ i : Fin (n + 1),
          ∫ x in Set.Icc (eL a ∘ i.succAbove) (eL b ∘ i.succAbove),
            coord i (eL.symm <| i.insertNth (eL b i) x) ∂MeasureTheory.volume = 0 := by
      intro i
      refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero ?_
      intro x hx
      have hy_norm :
          R ≤ ‖eL.symm <| i.insertNth (eL b i) x‖ := by
        calc
          R = ‖(eL.symm <| i.insertNth (eL b i) x) i‖ := by
            rw [Real.norm_eq_abs]
            simp [abs_of_nonneg hR_pos.le, eL, b]
          _ ≤ ‖eL.symm <| i.insertNth (eL b i) x‖ := PiLp.norm_apply_le _ i
      have hy_not_mem : eL.symm (i.insertNth (eL b i) x) ∉ tsupport φ := by
        intro hy_mem
        have hy_ball : eL.symm (i.insertNth (eL b i) x) ∈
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
          ∫ x in Set.Icc (eL a ∘ i.succAbove) (eL b ∘ i.succAbove),
            coord i (eL.symm <| i.insertNth (eL a i) x) ∂MeasureTheory.volume = 0 := by
      intro i
      refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero ?_
      intro x hx
      have hy_norm :
          R ≤ ‖eL.symm <| i.insertNth (eL a i) x‖ := by
        calc
          R = ‖(eL.symm <| i.insertNth (eL a i) x) i‖ := by
            rw [Real.norm_eq_abs]
            simp [abs_of_nonneg hR_pos.le, eL, a]
          _ ≤ ‖eL.symm <| i.insertNth (eL a i) x‖ := PiLp.norm_apply_le _ i
      have hy_not_mem : eL.symm (i.insertNth (eL a i) x) ∉ tsupport φ := by
        intro hy_mem
        have hy_ball : eL.symm (i.insertNth (eL a i) x) ∈
            Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) R :=
          htsupport_ball hy_mem
        exact (not_lt_of_ge hy_norm) <| by
          simpa [Metric.mem_ball, dist_zero_right] using hy_ball
      -- The same support argument kills every back-face contribution.
      simpa [coord] using
        congrArg (fun z : EuclideanSpace ℝ (Fin (n + 1)) => z i)
          (image_eq_zero_of_notMem_tsupport hy_not_mem)
    calc
      ∫ x in box, divφ x ∂(MeasureTheory.volume)
        = ∑ i : Fin (n + 1),
            ((∫ x in Set.Icc (eL a ∘ i.succAbove) (eL b ∘ i.succAbove),
                coord i (eL.symm <| i.insertNth (eL b i) x) ∂MeasureTheory.volume) -
              ∫ x in Set.Icc (eL a ∘ i.succAbove) (eL b ∘ i.succAbove),
                coord i (eL.symm <| i.insertNth (eL a i) x) ∂MeasureTheory.volume) := hcube
      _ = 0 := by
        refine Finset.sum_eq_zero ?_
        intro i hi
        simp [hfront_zero i, hback_zero i]
  calc
    ∫ x, divφ x ∂(MeasureTheory.volume) = ∫ x in box, divφ x ∂(MeasureTheory.volume) := by
      symm
      exact MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero hdiv_zero_outsideBox
    _ = 0 := hbox_integral

/-- The volume integral of the divergence of a compactly supported C¹ Euclidean vector
field is zero in every finite dimension. -/
lemma integral_divergence_eq_zero
    (ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hψ_cont : ContDiff ℝ 1 ψ)
    (hψ_compact : HasCompactSupport ψ) :
    ∫ x, divergence ψ x ∂MeasureTheory.volume = 0 := by
  cases d with
  | zero =>
      simp [divergence_apply]
  | succ n =>
      simpa using
        integral_divergence_eq_zero_of_succ (n := n) ψ hψ_cont hψ_compact

end EuclideanSpace
