/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import ReasLib.Analysis.Calculus.LSmooth.GradientBounds
public import ReasLib.Analysis.Calculus.Subdifferential.Limiting.InnerProduct.EReal
public import ReasLib.Data.NNReal.Bounds
public import ReasLib.Optimization.Algorithms.BlockCoordinateDescent.PALM
public import ReasLib.Optimization.Problems.TwoBlockObjective
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import ReasLib.Analysis.Calculus.Gradient.ProdL2
import ReasLib.Analysis.Calculus.Subdifferential.Frechet.InnerProduct.WithTop
import ReasLib.Optimization.Proximal.WithTop.Optimality

/-!
# Limiting-subgradient residuals for PALM

The residual of a two-block PALM step combines the scaled block
displacements with changes in the partial gradients. It gives an
explicit limiting subgradient of the composite objective at the new
iterate in the Euclidean product geometry. Along a bounded run with
the stated Lipschitz and modulus bounds, the norm of this subgradient
is bounded by a uniform constant times the norm of the step.
-/

public section

namespace PALM

variable {n m : ℕ}
  (H : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → ℝ)
  (L₁ : EuclideanSpace ℝ (Fin m) → NNReal) (L₂ : EuclideanSpace ℝ (Fin n) → NNReal)
  (γ₁ γ₂ : ℝ)
  (previous current : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))

/-- The two block residuals of a PALM transition from `previous` to `current`.
The second proximal update already uses the first block of `current`. -/
@[expose] noncomputable def stepResidual :
    EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) :=
  let c : ℝ := γ₁ * L₁ previous.2
  let d : ℝ := γ₂ * L₂ current.1
  (c • (previous.1 - current.1) + gradient (fun x ↦ H (x, current.2)) current.1 -
      gradient (fun x ↦ H (x, previous.2)) previous.1,
    d • (previous.2 - current.2) + gradient (fun y ↦ H (current.1, y)) current.2 -
      gradient (fun y ↦ H (current.1, y)) previous.2)

/-- The first residual adds the change in the first partial gradient to the scaled step. -/
theorem stepResidual_fst :
    (stepResidual H L₁ L₂ γ₁ γ₂ previous current).1 =
      ((γ₁ * L₁ previous.2 : ℝ) • (previous.1 - current.1)) +
        gradient (fun x ↦ H (x, current.2)) current.1 -
        gradient (fun x ↦ H (x, previous.2)) previous.1 := by
  -- The first projection substitutes the coefficient at the previous second block.
  rfl

/-- The second residual compares partial gradients with the new first block held fixed. -/
theorem stepResidual_snd :
    (stepResidual H L₁ L₂ γ₁ γ₂ previous current).2 =
      ((γ₂ * L₂ current.1 : ℝ) • (previous.2 - current.2)) +
        gradient (fun y ↦ H (current.1, y)) current.2 -
        gradient (fun y ↦ H (current.1, y)) previous.2 := by
  -- The second projection uses the updated first block in both gradient terms.
  rfl

end PALM

open Filter Subdifferential
open scoped RealInnerProductSpace Topology

namespace PALM

/-- An inverse-scaled gradient shift contributes the negative
gradient to the slope of the proximal lower support. -/
private lemma shiftedProxSlope {E : Type*} [AddCommGroup E] [Module ℝ E]
    {t : ℝ} (ht : t ≠ 0) (previous current grad : E) :
    t • ((previous - t⁻¹ • grad) - current) = t • (previous - current) - grad := by
  -- Commute the two subtractions, then cancel the inverse coefficient.
  rw [sub_right_comm, smul_sub, smul_smul, mul_inv_cancel₀ ht, one_smul]

/-- A finite Fréchet support in `WithTop ℝ` gives a limiting
subgradient of the domain-guarded objective. -/
private lemma limitingOnDomain_of_eventuallySupport {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {σ : E → WithTop ℝ} {x v : E} (hx : σ x < ⊤)
    (hs : ∀ ε : ℝ, 0 < ε → ∀ᶠ w in 𝓝 x,
      σ x + ↑(⟪v, w - x⟫ - ε * ‖w - x‖) ≤ σ w) : v ∈ limitingOnDomain σ x := by
  -- Use the Fréchet subgradient and its base point as constant sequences.
  have hFrechet := mem_frechet_withTop_iff.mpr ⟨hx, hs⟩
  exact mem_limitingOnDomain_iff.mpr ⟨hx, mem_limiting_iff.mpr
    ⟨fun _ ↦ x, fun _ ↦ v, fun _ ↦ hFrechet, tendsto_const_nhds,
      tendsto_const_nhds, tendsto_const_nhds⟩⟩

section

variable {n m : ℕ}
  {f : EuclideanSpace ℝ (Fin n) → WithTop ℝ} {g : EuclideanSpace ℝ (Fin m) → WithTop ℝ}
  {H : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → ℝ}

/-- Quadratic supports for the two blocks and a differentiable
coupling give a joint limiting subgradient by adding the coupling gradient. -/
private lemma limitingObjectiveOfBlockSupports
    {p : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))}
    {u : EuclideanSpace ℝ (Fin n)} {v : EuclideanSpace ℝ (Fin m)} {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hf : f p.fst < ⊤) (hg : g p.snd < ⊤)
    (hsf : ∀ x, f p.fst + ↑(⟪u, x - p.fst⟫ - a * ‖x - p.fst‖ ^ 2) ≤ f x)
    (hsg : ∀ y, g p.snd + ↑(⟪v, y - p.snd⟫ - b * ‖y - p.snd‖ ^ 2) ≤ g y)
    (hH : DifferentiableAt ℝ (H ∘ WithLp.ofLp) p) :
    gradient (H ∘ WithLp.ofLp) p + WithLp.toLp 2 (u, v) ∈
      limitingOnDomain (objective f g H ∘ WithLp.ofLp) p := by
  -- Combine the two proximal supports and the derivative remainder into one Fréchet support.
  let F := H ∘ WithLp.ofLp (p := 2)
  have hObj (w : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))) :
      (objective f g H ∘ WithLp.ofLp) w = f w.fst + g w.snd + (F w : WithTop ℝ) := rfl
  refine limitingOnDomain_of_eventuallySupport ?_ ?_
  · rw [hObj, WithTop.add_lt_top, WithTop.add_lt_top]
    exact ⟨⟨hf, hg⟩, WithTop.coe_lt_top _⟩
  -- Split the error budget between the derivative and the two quadratic errors.
  intro ε hε
  have hrem := hH.hasGradientAt.hasFDerivAt.isLittleO.bound (half_pos hε)
  have hSquared := Asymptotics.isLittleO_pow_sub_sub p (m := 2) (by decide)
  filter_upwards [hrem, (hSquared.const_mul_left (a + b)).bound (half_pos hε)] with w hw hq
  have hquad : (a + b) * ‖w - p‖ ^ 2 ≤ ε / 2 * ‖w - p‖ := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (add_nonneg ha hb) (sq_nonneg _))]
      using hq
  rw [Real.norm_eq_abs, InnerProductSpace.toDual_apply_apply] at hw
  have hsmooth : F p + (⟪gradient F p, w - p⟫ - ε / 2 * ‖w - p‖) ≤ F w := by
    linarith [neg_le_of_abs_le hw]
  have hx : ‖w.fst - p.fst‖ ≤ ‖w - p‖ := WithLp.norm_fst_le _ (w - p)
  have hy : ‖w.snd - p.snd‖ ≤ ‖w - p‖ := WithLp.norm_snd_le _ (w - p)
  have herrors : a * ‖w.fst - p.fst‖ ^ 2 + b * ‖w.snd - p.snd‖ ^ 2 ≤ ε / 2 * ‖w - p‖ := by
    calc
      _ ≤ a * ‖w - p‖ ^ 2 + b * ‖w - p‖ ^ 2 :=
        add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hx 2) ha)
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hy 2) hb)
      _ ≤ _ := by rwa [← add_mul]
  -- Add the three lower supports in `WithTop ℝ`, where infinite trial values are allowed.
  let xSupport := ⟪u, w.fst - p.fst⟫ - a * ‖w.fst - p.fst‖ ^ 2
  let ySupport := ⟪v, w.snd - p.snd⟫ - b * ‖w.snd - p.snd‖ ^ 2
  let smoothSupport := F p + (⟪gradient F p, w - p⟫ - ε / 2 * ‖w - p‖)
  have hpair : ⟪WithLp.toLp 2 (u, v), w - p⟫ =
      ⟪u, w.fst - p.fst⟫ + ⟪v, w.snd - p.snd⟫ := WithLp.prod_inner_apply _ _
  have hsum : F p + (⟪gradient F p + WithLp.toLp 2 (u, v), w - p⟫ - ε * ‖w - p‖) ≤
      xSupport + ySupport + smoothSupport := by
    simp only [inner_add_left, hpair, xSupport, ySupport, smoothSupport]
    linarith only [herrors]
  rw [hObj p, hObj w, add_assoc (f p.fst + g p.snd), ← WithTop.coe_add]
  calc
    _ ≤ f p.fst + g p.snd + (↑(xSupport + ySupport + smoothSupport) : WithTop ℝ) :=
      add_le_add_right (WithTop.coe_le_coe.mpr hsum) _
    _ = (f p.fst + ↑xSupport) + (g p.snd + ↑ySupport) + ↑smoothSupport := by
      simp only [WithTop.coe_add]
      ac_rfl
    _ ≤ _ := add_le_add (add_le_add (hsf w.fst) (hsg w.snd)) (WithTop.coe_le_coe.mpr hsmooth)

end

/-- The norm of a scaled step plus a gradient difference is
bounded by the sum of the corresponding norms. -/
private lemma normScaledStepAddSub_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c : ℝ} (hc : 0 ≤ c) (previous current newGrad oldGrad : E) :
    ‖c • (previous - current) + newGrad - oldGrad‖ ≤
      c * ‖current - previous‖ + ‖newGrad - oldGrad‖ := by
  -- Group the gradient difference before applying the triangle inequality.
  calc
    _ = ‖c • (previous - current) + (newGrad - oldGrad)‖ := by rw [add_sub_assoc]
    _ ≤ ‖c • (previous - current)‖ + ‖newGrad - oldGrad‖ := norm_add_le _ _
    _ = _ := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc, norm_sub_rev previous current]

section

variable {n m : ℕ}
  {H : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → ℝ}
  {L₁ : EuclideanSpace ℝ (Fin m) → NNReal} {L₂ : EuclideanSpace ℝ (Fin n) → NNReal}
  {γ₁ γ₂ : ℝ} {s t : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)}

/-- The residual is the pair of shifted proximal slopes
translated by the smooth gradient at the successor. -/
private lemma stepResidual_eq_gradient_add (hH : DifferentiableAt ℝ H t) :
    WithLp.toLp 2 (stepResidual H L₁ L₂ γ₁ γ₂ s t) =
      gradient (H ∘ WithLp.ofLp) (WithLp.toLp 2 t) + WithLp.toLp 2
        ((γ₁ * L₁ s.2 : ℝ) • (s.1 - t.1) - gradient (fun x ↦ H (x, s.2)) s.1,
          (γ₂ * L₂ t.1 : ℝ) • (s.2 - t.2) - gradient (fun y ↦ H (t.1, y)) s.2) := by
  -- Match the two translated slopes with the two components of the residual.
  rw [WithLp.gradient_comp_ofLp_toLp H t.1 t.2 hH, ← WithLp.toLp_add]
  apply congrArg (WithLp.toLp 2)
  apply Prod.ext
  · simp only [stepResidual, Prod.fst_add, sub_eq_add_neg]
    ac_rfl
  · simp only [stepResidual, Prod.snd_add, sub_eq_add_neg]
    ac_rfl

/-- On a set where the joint gradient is `M`-Lipschitz,
the first residual is bounded by its scaled step and the joint gradient bound. -/
private lemma norm_stepResidual_fst_le
    {B : Set (WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)))}
    {M : NNReal} (hLip : LipschitzOnWith M (gradient (H ∘ WithLp.ofLp)) B)
    (hs : WithLp.toLp 2 s ∈ B) (ht : WithLp.toLp 2 t ∈ B)
    (hHs : DifferentiableAt ℝ H s) (hHt : DifferentiableAt ℝ H t)
    (hc : 0 ≤ γ₁ * (L₁ s.2 : ℝ)) :
    ‖(stepResidual H L₁ L₂ γ₁ γ₂ s t).1‖ ≤
      (γ₁ * L₁ s.2 : ℝ) * ‖t.1 - s.1‖ + (M : ℝ) * ‖WithLp.toLp 2 (t - s)‖ := by
  -- Project the joint gradient difference onto the first block.
  have hgrad := WithLp.norm_fst_le _
    (gradient (H ∘ WithLp.ofLp) (WithLp.toLp 2 t) -
      gradient (H ∘ WithLp.ofLp) (WithLp.toLp 2 s))
  have hLipNorm := hLip.dist_le_mul _ ht _ hs
  simp only [dist_eq_norm, ← WithLp.toLp_sub] at hLipNorm
  have hgradBound := hgrad.trans hLipNorm
  rw [WithLp.gradient_comp_ofLp_toLp H t.1 t.2 hHt, WithLp.gradient_comp_ofLp_toLp H s.1 s.2 hHs] at hgradBound
  -- Add the step bound to the projected gradient bound.
  exact (normScaledStepAddSub_le hc s.1 t.1 _ _).trans
    (add_le_add_right hgradBound _)

/-- The second residual uses the slice at the successor's
first block, so the slice modulus bounds its gradient difference. -/
private lemma norm_stepResidual_snd_le
    (hc : 0 ≤ γ₂ * (L₂ t.1 : ℝ))
    (hLip : LipschitzWith (L₂ t.1) (gradient (fun y ↦ H (t.1, y)))) :
    ‖(stepResidual H L₁ L₂ γ₁ γ₂ s t).2‖ ≤
      ((γ₂ * L₂ t.1 : ℝ) + (L₂ t.1 : ℝ)) * ‖t.2 - s.2‖ := by
  -- Apply the slice estimate with the first coordinate fixed throughout.
  have hLipNorm := hLip.dist_le_mul t.2 s.2
  rw [dist_eq_norm, dist_eq_norm] at hLipNorm
  rw [add_mul]
  exact (normScaledStepAddSub_le hc s.2 t.2 _ _).trans (add_le_add_right hLipNorm _)

end

section

variable {n m : ℕ}
  {f : EuclideanSpace ℝ (Fin n) → WithTop ℝ} {g : EuclideanSpace ℝ (Fin m) → WithTop ℝ}
  {H : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → ℝ}
  {L₁ : EuclideanSpace ℝ (Fin m) → NNReal} {L₂ : EuclideanSpace ℝ (Fin n) → NNReal}
  {γ₁ γ₂ : ℝ} {s₀ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)}
  {z : ℕ → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)}
  {lowerX upperX lowerY upperY : NNReal}
  (hfProper : WithTop.IsProper f) (hfLsc : LowerSemicontinuous f)
  (hgProper : WithTop.IsProper g) (hgLsc : LowerSemicontinuous g) (hH : ContDiff ℝ 1 H)
  (hObjectiveBelow : BddBelow (Set.range (objective f g H)))
  (hfBelow : BddBelow (Set.range f)) (hgBelow : BddBelow (Set.range g))
  (hSliceX : ReasLib.SliceHasLipschitzGradient (fun y x ↦ H (x, y)) L₁)
  (hSliceY : ReasLib.SliceHasLipschitzGradient (fun x y ↦ H (x, y)) L₂)
  (hLowerX : 0 < lowerX) (hUpperX : 0 < upperX)
  (hLowerY : 0 < lowerY) (hUpperY : 0 < upperY)
  (hModuliX : Set.range (fun k ↦ L₁ (z k).2) ⊆ Set.Icc lowerX upperX)
  (hModuliY : Set.range (fun k ↦ L₂ (z k).1) ⊆ Set.Icc lowerY upperY)
  (hJoint : ReasLib.HasLipschitzGradientOnBounded
    (fun s : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) ↦ H s.ofLp))
  (hγ₁ : 1 < γ₁) (hγ₂ : 1 < γ₂)
  (hRun : IsRun f g H L₁ L₂ γ₁ γ₂ s₀ z) (hBounded : Bornology.IsBounded (Set.range z))

include hfProper hfLsc hgProper hgLsc hH hObjectiveBelow hfBelow hgBelow hSliceX hSliceY
  hLowerX hUpperX hLowerY hUpperY hModuliX hModuliY hJoint hγ₁ hγ₂ hRun hBounded

/-- At every positive iterate of a bounded PALM run, the explicit residual
belongs to the limiting subdifferential of the objective at that iterate. -/
theorem stepResidual_mem_limiting (k : ℕ) :
    WithLp.toLp 2 (stepResidual H L₁ L₂ γ₁ γ₂ (z k) (z (k + 1))) ∈
      limitingOnDomain (objective f g H ∘ WithLp.ofLp) (WithLp.toLp 2 (z (k + 1))) := by
  -- Read the two proximal minimizers from the transition, in update order.
  have hNext := ((isRun_iff_step f g H L₁ L₂ γ₁ γ₂ s₀ z).mp hRun).2 k
  obtain ⟨⟨hc, hproxX⟩, ⟨hd, hproxY⟩⟩ :=
    (mem_step_iff f g H L₁ L₂ γ₁ γ₂ (z k) (z (k + 1))).mp hNext
  obtain ⟨hf, hsX⟩ := Moreau.quadratic_support_of_mem_prox hfProper hproxX
  obtain ⟨hg, hsY⟩ := Moreau.quadratic_support_of_mem_prox hgProper hproxY
  simp only [shiftedProxSlope hc.ne'] at hsX
  simp only [shiftedProxSlope hd.ne'] at hsY
  -- Translate the proximal slopes by the joint gradient at the new iterate.
  rw [stepResidual_eq_gradient_add (hH.differentiable one_ne_zero _)]
  exact limitingObjectiveOfBlockSupports (half_pos hc).le (half_pos hd).le hf hg hsX hsY
    (hJoint.1 _)

/-- The ℓ² norm of the residual is at most the sum of its block norms. -/
theorem stepResidual_norm_le_sum (k : ℕ) :
    let residual := stepResidual H L₁ L₂ γ₁ γ₂ (z k) (z (k + 1))
    ‖WithLp.toLp 2 residual‖ ≤ ‖residual.1‖ + ‖residual.2‖ := by
  -- Split the residual along the two coordinate axes and apply the triangle inequality.
  dsimp only
  generalize stepResidual H L₁ L₂ γ₁ γ₂ (z k) (z (k + 1)) = residual
  have hsplit : WithLp.toLp 2 residual =
      WithLp.toLp 2 (residual.1, 0) + WithLp.toLp 2 (0, residual.2) := by
    rw [← WithLp.toLp_add, Prod.mk_add_mk, add_zero, zero_add]
  rw [hsplit]
  simpa only [WithLp.norm_toLp_fst, WithLp.norm_toLp_snd] using
    norm_add_le (WithLp.toLp 2 (residual.1, 0)) (WithLp.toLp 2 (0, residual.2))

/-- One positive `M` works for all transitions of the bounded run: the sum
of the block residual norms is bounded by `2 * M + 3 * ρ₂` times the ℓ² iterates gap, where
`ρ₂` is the maximum of the two proximal coefficient bounds. -/
theorem stepResidual_sum_norm_le_gap :
    let ρ₂ : ℝ := max (γ₁ * upperX) (γ₂ * upperY)
    ∃ M : ℝ, 0 < M ∧ ∀ k : ℕ,
      let residual := stepResidual H L₁ L₂ γ₁ γ₂ (z k) (z (k + 1))
      ‖residual.1‖ + ‖residual.2‖ ≤ (2 * M + 3 * ρ₂) * ‖WithLp.toLp 2 (z (k + 1) - z k)‖ := by
  -- Choose the Lipschitz constant on the entire lifted range, before fixing a transition.
  let B := Set.range (WithLp.toLp 2 ∘ z)
  have hB : Bornology.IsBounded B := by
    dsimp only [B]
    rw [Set.range_comp]
    exact (WithLp.prod_lipschitzWith_toLp 2 _ _).isBounded_image hBounded
  obtain ⟨M, hM, hLip⟩ := ReasLib.HasLipschitzGradientOnBounded.on hJoint hB
  have hMpos : 0 < (M : ℝ) := NNReal.coe_pos.mpr hM
  refine ⟨M, hMpos, fun k ↦ ?_⟩
  dsimp only
  let s := z k
  let t := z (k + 1)
  let c : ℝ := γ₁ * L₁ s.2
  let d : ℝ := γ₂ * L₂ t.1
  let ρ : ℝ := max (γ₁ * upperX) (γ₂ * upperY)
  let D := ‖WithLp.toLp 2 (t - s)‖
  -- Bound both proximal coefficients and absorb the second slice modulus into `d`.
  have hγ₁pos : 0 < γ₁ := zero_lt_one.trans hγ₁
  have hγ₂pos : 0 < γ₂ := zero_lt_one.trans hγ₂
  have hc : 0 ≤ c := mul_nonneg hγ₁pos.le (NNReal.coe_nonneg _)
  have hd : 0 ≤ d := mul_nonneg hγ₂pos.le (NNReal.coe_nonneg _)
  have hcρ : c ≤ ρ :=
    (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr (hModuliX (Set.mem_range_self k)).2)
      hγ₁pos.le).trans (le_max_left _ _)
  have hdρ : d ≤ ρ :=
    (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr (hModuliY (Set.mem_range_self (k + 1))).2)
      hγ₂pos.le).trans (le_max_right _ _)
  have hL₂d : (L₂ t.1 : ℝ) ≤ d := le_mul_of_one_le_left (NNReal.coe_nonneg _) hγ₂.le
  have hgapX : ‖t.1 - s.1‖ ≤ D := WithLp.norm_fst_le _ (WithLp.toLp 2 (t - s))
  have hgapY : ‖t.2 - s.2‖ ≤ D := WithLp.norm_snd_le _ (WithLp.toLp 2 (t - s))
  -- Use the uniform joint bound for the first block and the fixed slice for the second.
  have hfirst := norm_stepResidual_fst_le (L₁ := L₁) (L₂ := L₂) (γ₂ := γ₂) hLip
    (Set.mem_range_self k) (Set.mem_range_self (k + 1))
    (hH.differentiable one_ne_zero s) (hH.differentiable one_ne_zero t) hc
  have hsecond := norm_stepResidual_snd_le (L₁ := L₁) (γ₁ := γ₁) (s := s) hd (hSliceY t.1).2
  have hD : 0 ≤ D := norm_nonneg _
  have hfirstBound : ‖(stepResidual H L₁ L₂ γ₁ γ₂ s t).1‖ ≤ (ρ + M) * D := by
    rw [add_mul]
    exact hfirst.trans (add_le_add_left
      ((mul_le_mul_of_nonneg_left hgapX hc).trans (mul_le_mul_of_nonneg_right hcρ hD)) _)
  have hsecondBound : ‖(stepResidual H L₁ L₂ γ₁ γ₂ s t).2‖ ≤ (2 * ρ) * D := by
    have hnonneg : 0 ≤ d + (L₂ t.1 : ℝ) := add_nonneg hd (NNReal.coe_nonneg _)
    have hcoeff : d + (L₂ t.1 : ℝ) ≤ 2 * ρ := by linarith only [hdρ, hL₂d]
    exact hsecond.trans ((mul_le_mul_of_nonneg_left hgapY hnonneg).trans
      (mul_le_mul_of_nonneg_right hcoeff hD))
  -- The combined bound leaves one extra nonnegative copy of `M` in the stated constant.
  have hcoeff : (ρ + M) + 2 * ρ ≤ 2 * (M : ℝ) + 3 * ρ := by linarith only [hMpos]
  calc
    _ ≤ (ρ + M) * D + (2 * ρ) * D := add_le_add hfirstBound hsecondBound
    _ ≤ (2 * (M : ℝ) + 3 * ρ) * D := by
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right hcoeff hD

end

section

variable {n m : ℕ}
  {f : EuclideanSpace ℝ (Fin n) → WithTop ℝ} {g : EuclideanSpace ℝ (Fin m) → WithTop ℝ}
  {H : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → ℝ}
  {L₁ : EuclideanSpace ℝ (Fin m) → NNReal} {L₂ : EuclideanSpace ℝ (Fin n) → NNReal}
  {γ₁ γ₂ : ℝ} {s₀ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)}
  {z : ℕ → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)}
  (hfProper : WithTop.IsProper f) (hfLsc : LowerSemicontinuous f)
  (hgProper : WithTop.IsProper g) (hgLsc : LowerSemicontinuous g) (hH : ContDiff ℝ 1 H)
  (hObjectiveBelow : BddBelow (Set.range (objective f g H)))
  (hfBelow : BddBelow (Set.range f)) (hgBelow : BddBelow (Set.range g))
  (hSliceX : ReasLib.SliceHasLipschitzGradient (fun y x ↦ H (x, y)) L₁)
  (hSliceY : ReasLib.SliceHasLipschitzGradient (fun x y ↦ H (x, y)) L₂)
  (hModuliX : NNReal.HasPositiveIntervalBounds (fun k ↦ L₁ (z k).2))
  (hModuliY : NNReal.HasPositiveIntervalBounds (fun k ↦ L₂ (z k).1))
  (hJoint : ReasLib.HasLipschitzGradientOnBounded
    (fun s : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) ↦ H s.ofLp))
  (hγ₁ : 1 < γ₁) (hγ₂ : 1 < γ₂)
  (hRun : IsRun f g H L₁ L₂ γ₁ γ₂ s₀ z) (hBounded : Bornology.IsBounded (Set.range z))

include hfProper hfLsc hgProper hgLsc hH hObjectiveBelow hfBelow hgBelow hSliceX hSliceY
  hModuliX hModuliY hJoint hγ₁ hγ₂ hRun hBounded in
/-- Every successor iterate has a limiting subgradient whose
norm is bounded by one common multiple of the preceding step length. -/
theorem exists_limiting_subgradient_norm_bound :
    ∃ b : ℝ, 0 ≤ b ∧ ∀ j : ℕ, ∃ v,
      v ∈ Subdifferential.limiting (WithBot.some ∘ objective f g H ∘ WithLp.ofLp)
        (WithLp.toLp 2 (z (j + 1))) ∧
      ‖v‖ ≤ b * ‖WithLp.toLp 2 (z (j + 1) - z j)‖ := by
  -- Extract a uniform coefficient from the two modulus intervals and the joint estimate.
  obtain ⟨_, hiX, hLoX, hX⟩ := hModuliX
  obtain ⟨_, hiY, hLoY, hY⟩ := hModuliY
  have hHiX := hLoX.trans_le ((hX (Set.mem_range_self 0)).1.trans (hX (Set.mem_range_self 0)).2)
  have hHiY := hLoY.trans_le ((hY (Set.mem_range_self 0)).1.trans (hY (Set.mem_range_self 0)).2)
  obtain ⟨M, hM, hBound⟩ := PALM.stepResidual_sum_norm_le_gap hfProper hfLsc hgProper
    hgLsc hH hObjectiveBelow hfBelow hgBelow hSliceX hSliceY hLoX hHiX hLoY hHiY hX hY
    hJoint hγ₁ hγ₂ hRun hBounded
  have hThree : 0 ≤ (3 : ℝ) := by norm_num
  have hMaxNonneg : 0 ≤ max (γ₁ * (hiX : ℝ)) (γ₂ * (hiY : ℝ)) :=
    (mul_nonneg (zero_lt_one.trans hγ₁).le (NNReal.coe_nonneg hiX)).trans (le_max_left _ _)
  refine ⟨_, add_nonneg (mul_nonneg zero_le_two hM.le) (mul_nonneg hThree hMaxNonneg), ?_⟩
  -- The explicit PALM residual belongs to the subdifferential; bound its ℓ² norm.
  intro j
  have hMem := PALM.stepResidual_mem_limiting hfProper hfLsc hgProper hgLsc hH hObjectiveBelow
    hfBelow hgBelow hSliceX hSliceY hLoX hHiX hLoY hHiY hX hY hJoint hγ₁ hγ₂ hRun hBounded j
  have hNorm := PALM.stepResidual_norm_le_sum hfProper hfLsc hgProper hgLsc hH hObjectiveBelow
    hfBelow hgBelow hSliceX hSliceY hLoX hHiX hLoY hHiY hX hY hJoint hγ₁ hγ₂ hRun hBounded j
  exact ⟨_, (Subdifferential.mem_limitingOnDomain_iff.mp hMem).2, hNorm.trans (hBound j)⟩

end

end PALM
