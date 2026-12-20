/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shu Miao, Zhiyan Wang, Suwan Wu, Changyu Zou, Xinyi Guo, Yunxi Duan, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Algorithms.ProximalGradient.Dual
public import ReasLib.Optimization.Algorithms.ProximalGradient.DualBlock
public import ReasLib.Algebra.Group.BlockUpdate

/-!
# One-block updates for dual proximal gradient

A dual update replaces one selected coordinate by a proximal point
computed using the gradient of the conjugate at the sum of the current
blocks. The other coordinates stay fixed. The trajectory records a
sequence of these updates from a prescribed initial point.

The selected dual update is equivalent to an affine correction of a
proximal step for the corresponding primal summand.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 12.
-/

@[expose] public section
universe u
open scoped BigOperators Gradient
noncomputable section
section
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The one-block dual update set replaces coordinate `i` by a proximal point of `σ G i`
at `y i - σ grad_f_conj (∑ j, y j)` and leaves all other coordinates unchanged. -/
def dual_block_proximal_gradient_dual_step
    {p : ℕ} (G : Fin p → E → EReal) (grad_f_conj : E → E) (σ : PosReal)
    (i : Fin p) (y : Fin p → E) : Set (Fin p → E) :=
  (fun yiNext ↦ block_coordinate_update y i (yiNext - y i)) ''
    dual_based_proximal_gradient_dual_step
      (G i)
      (fun _ : E ↦ grad_f_conj (∑ j : Fin p, y j))
      σ⁻¹
      (y i)

/-- Membership in the one-block update set is equivalent to the selected coordinate being
proximal and all nonselected coordinates remaining unchanged. -/
theorem mem_dual_block_proximal_gradient_dual_step_iff
    {p : ℕ} {G : Fin p → E → EReal} {grad_f_conj : E → E} {σ : PosReal}
    {i : Fin p} {y yNext : Fin p → E} :
    yNext ∈ dual_block_proximal_gradient_dual_step G grad_f_conj σ i y ↔
      yNext i ∈ prox[(((σ : ℝ) : EReal) • G i)]
        (y i - (σ : ℝ) • grad_f_conj (∑ j : Fin p, y j)) ∧
        ∀ j : Fin p, j ≠ i → yNext j = y j := by
  have hσ0 : (σ : ℝ) ≠ 0 := by exact ne_of_gt σ.2
  have hσ : ((1 / (σ⁻¹ : PosReal) : PosReal) : ℝ) = (σ : ℝ) := by
    change (1 : ℝ) / ((σ : ℝ)⁻¹) = (σ : ℝ)
    field_simp [hσ0]
  constructor
  · rintro ⟨yiNext, hyiNext, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [mem_dual_based_proximal_gradient_dual_step_iff] at hyiNext
      simpa [block_coordinate_update, hσ, sub_eq_add_neg] using hyiNext
    · intro j hj
      simp [block_coordinate_update_apply_ne, hj]
  · rintro ⟨hyiNext, hyRest⟩
    refine ⟨yNext i, ?_, ?_⟩
    · rw [mem_dual_based_proximal_gradient_dual_step_iff]
      simpa [hσ] using hyiNext
    · ext j
      by_cases hj : j = i
      · subst hj
        simp [block_coordinate_update, sub_eq_add_neg]
      · simp [block_coordinate_update_apply_ne, hj, hyRest j hj]

/-- An initialized dual block proximal-gradient trajectory records its starting point and the
set-valued one-block update selected at every iteration. -/
structure is_dual_block_proximal_gradient_dual_trajectory
    {p : ℕ} (G : Fin p → E → EReal) (grad_f_conj : E → E) (σ : PosReal)
    (block_choice : ℕ → Fin p) (y0 : Fin p → E) (y : ℕ → Fin p → E) : Prop where
  /-- The trajectory starts from the prescribed initialization `y⁰ = y0`. -/
  zero : y 0 = y0
  /-- Each successor iterate is obtained by the selected one-block proximal update. -/
  step :
    ∀ k : ℕ,
      y (k + 1) ∈ dual_block_proximal_gradient_dual_step G grad_f_conj σ (block_choice k) (y k)

/-- Coercion from a dual block proximal-gradient trajectory to its per-iteration update law. -/
def is_dual_block_proximal_gradient_dual_trajectory.instCoeFun
    {p : ℕ} (G : Fin p → E → EReal) (grad_f_conj : E → E) (σ : PosReal)
    (block_choice : ℕ → Fin p) (y0 : Fin p → E) (y : ℕ → Fin p → E) :
    CoeFun
      (is_dual_block_proximal_gradient_dual_trajectory G grad_f_conj σ block_choice y0 y)
      (fun _ ↦
        ∀ k : ℕ,
          y (k + 1) ∈
            dual_block_proximal_gradient_dual_step G grad_f_conj σ (block_choice k) (y k))
    where
  coe h := h.step

/-- The per-iteration update law carried by an initialized dual block proximal-gradient
trajectory. -/
def dual_block_proximal_gradient_dual_trajectory_step_law
    {p : ℕ} {G : Fin p → E → EReal} {grad_f_conj : E → E} {σ : PosReal}
    {block_choice : ℕ → Fin p} {y0 : Fin p → E} {y : ℕ → Fin p → E}
    (h : is_dual_block_proximal_gradient_dual_trajectory
      G grad_f_conj σ block_choice y0 y) :
    ∀ k : ℕ,
      y (k + 1) ∈ dual_block_proximal_gradient_dual_step G grad_f_conj σ (block_choice k) (y k) :=
  fun k => h.step k

/-- A dual block proximal-gradient trajectory starts from its prescribed initialization. -/
theorem is_dual_block_proximal_gradient_dual_trajectory_zero
    {p : ℕ} {G : Fin p → E → EReal} {grad_f_conj : E → E} {σ : PosReal}
    {block_choice : ℕ → Fin p} {y0 : Fin p → E} {y : ℕ → Fin p → E}
    (h : is_dual_block_proximal_gradient_dual_trajectory
      G grad_f_conj σ block_choice y0 y) :
    y 0 = y0 := h.zero

/-- At iteration `k`, a dual block proximal-gradient trajectory satisfies the update selected by
the block choice `block_choice k`. -/
theorem is_dual_block_proximal_gradient_dual_trajectory_step
    {p : ℕ} {G : Fin p → E → EReal} {grad_f_conj : E → E} {σ : PosReal}
    {block_choice : ℕ → Fin p} {y0 : Fin p → E} {y : ℕ → Fin p → E}
    (h : is_dual_block_proximal_gradient_dual_trajectory
      G grad_f_conj σ block_choice y0 y)
    (k : ℕ) :
    y (k + 1) ∈ dual_block_proximal_gradient_dual_step G grad_f_conj σ (block_choice k) (y k) := h.step k

section
variable {E : Type u}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {p : ℕ}
variable (f : E → EReal) (g : Fin p → E → EReal) (σ : PosReal)
variable (hf_proper : IsProperExtendedRealFunction f) (hf_closed : LowerSemicontinuous f)
variable (hf_strong : StrongConvexOn (effective_domain f) (σ : ℝ) (fun x ↦ (f x).toReal))
variable (hg_proper : ∀ j : Fin p, IsProperExtendedRealFunction (g j))
variable (hg_closed : ∀ j : Fin p, LowerSemicontinuous (g j))
variable (hg_convex : ∀ j : Fin p, is_convex_function (g j))
include hf_proper hf_closed hf_strong hg_proper hg_closed hg_convex

/-- For a finite block family, the dual proximal-gradient update at block `i` is equivalent to
the corresponding primal update evaluated at the gradient of the conjugate at the total block sum. -/
theorem DualBlockProximalGradient.mem_primalYStep_iff
    (i : Fin p) (yNext v : Fin p → E) :
    yNext ∈ dual_block_proximal_gradient_dual_step
        (fun j z ↦ (conjugate_function_primal (g j)) (-z))
        (∇ fun z : E ↦ ((conjugate_function_primal f z).toReal))
        σ
        i
        v ↔
      yNext ∈ dual_block_proximal_gradient_primal_y_step
        g
        σ
        ((∇ fun z : E ↦ ((conjugate_function_primal f z).toReal)) (∑ j : Fin p, v j))
        v
        i := by
  let fStarReal : E → ℝ := fun z ↦ ((conjugate_function_primal f z).toReal)
  let gradFStar : E → E := ∇ fStarReal
  let shift : E := ∑ j : Fin p, v j - v i
  let xTilde : E := gradFStar (∑ j : Fin p, v j)
  -- Normalize the active-block affine shift so the shifted one-block problem is centered at
  -- the total dual sum `∑ j, v j`.
  have hshift : v i + shift = ∑ j : Fin p, v j := by
    simp [shift, sub_eq_add_neg]
  -- The Fréchet derivative of the shifted conjugate pulls back to the derivative at the
  -- canonical total sum.
  have hderiv :
      fderiv ℝ (fun z : E ↦ fStarReal (z + shift)) (v i) =
        fderiv ℝ fStarReal (∑ j : Fin p, v j) := by
    rw [fderiv_comp_add_right shift]
    simp [hshift]
  -- Convert the derivative identity into the gradient value used by the Chapter 12 block API.
  have hgrad :
      ∇ (fun z : E ↦ fStarReal (z + shift)) (v i) =
        gradFStar (∑ j : Fin p, v j) := by
    simpa [fStarReal, gradFStar, gradient] using
      congrArg ((InnerProductSpace.toDual ℝ E).symm) hderiv
  have hstep :
      ∀ yiNext : E,
        yiNext ∈ dual_based_proximal_gradient_dual_step
            (fun z : E ↦ (conjugate_function_primal (g i)) (-z))
            (fun _ : E ↦ gradFStar (∑ j : Fin p, v j))
            σ⁻¹
            (v i) ↔
          yiNext ∈ dual_proximal_gradient_primal_y_step (g i) (LinearMap.id) xTilde (v i) σ⁻¹ := by
    intro yiNext
    -- Route correction: rewrite the active-block dual owner through its membership theorem
    -- before applying Lemma 12.5, instead of asking `simpa` to normalize the owner itself.
    have hdual :
        yiNext ∈ dual_based_proximal_gradient_dual_step
            (fun z : E ↦ (conjugate_function_primal (g i)) (-z))
            (fun _ : E ↦ gradFStar (∑ j : Fin p, v j))
            σ⁻¹
            (v i) ↔
          yiNext ∈ dual_based_proximal_gradient_dual_step
            (fun z : E ↦ (conjugate_function_primal (g i)) (-z))
            (fun z : E ↦ ∇ (fun w : E ↦ fStarReal (w + shift)) z)
            σ⁻¹
            (v i) := by
      rw [mem_dual_based_proximal_gradient_dual_step_iff,
        mem_dual_based_proximal_gradient_dual_step_iff,
        hgrad]
    -- Specialize Lemma 12.5 on the active block and transport it through the normalized owner.
    exact hdual.trans <| by
      simpa [xTilde, gradFStar, fStarReal, hshift] using
        (dual_based_proximal_gradient_dual_step_iff_mem_dual_proximal_gradient_primal_y_step
          σ f (g i) (LinearMap.id) shift hf_proper hf_closed hf_strong
          (hg_proper i) (hg_closed i) (hg_convex i) yiNext (v i) σ⁻¹)
  change yNext ∈ (fun yiNext ↦ block_coordinate_update v i (yiNext - v i)) ''
      dual_based_proximal_gradient_dual_step
        (fun z : E ↦ (conjugate_function_primal (g i)) (-z))
        (fun _ : E ↦ gradFStar (∑ j : Fin p, v j))
        σ⁻¹
        (v i) ↔
    yNext ∈ (fun yiNext ↦ block_coordinate_update v i (yiNext - v i)) ''
      dual_proximal_gradient_primal_y_step
        (g i)
        (LinearMap.id)
        xTilde
        (v i)
        σ⁻¹
  constructor
  · rintro ⟨yiNext, hyiNext, rfl⟩
    exact ⟨yiNext, (hstep yiNext).mp hyiNext, rfl⟩
  · rintro ⟨yiNext, hyiNext, rfl⟩
    exact ⟨yiNext, (hstep yiNext).mpr hyiNext, rfl⟩

alias dual_block_proximal_gradient_dual_step_iff_mem_dual_block_proximal_gradient_primal_y_step := DualBlockProximalGradient.mem_primalYStep_iff

-- Proof sketch: unfold `dual_block_proximal_gradient_primal_y_step` and then expand the active
-- one-block owner `dual_proximal_gradient_primal_y_step` at the canonical value `L = σ⁻¹`.
/-- The block dual/primal equivalence can be expressed as the updated-block image of the
affine correction applied to the scaled proximal set of the active function. -/
theorem dual_block_proximal_gradient_dual_step_iff_mem_update_image_scaled_prox
    (i : Fin p) (yNext v : Fin p → E) :
    yNext ∈ dual_block_proximal_gradient_dual_step
        (fun j z ↦ (conjugate_function_primal (g j)) (-z))
        (∇ fun z : E ↦ ((conjugate_function_primal f z).toReal))
        σ
        i
        v ↔
      yNext ∈ (fun yiNext ↦ block_coordinate_update v i (yiNext - v i)) ''
        ((fun z : E ↦
            v i - (σ : ℝ) • ((∇ fun x : E ↦ ((conjugate_function_primal f x).toReal)) (∑ j : Fin p, v j)) +
              (σ : ℝ) • z) ''
          prox[(((σ⁻¹ : PosReal) : EReal) • (g i))]
            (((∇ fun x : E ↦ ((conjugate_function_primal f x).toReal)) (∑ j : Fin p, v j)) - (σ⁻¹ : ℝ) • v i)) := by
  have hσ0 : (σ : ℝ) ≠ 0 := ne_of_gt σ.2
  have hσ : (1 / (σ⁻¹ : PosReal) : ℝ) = (σ : ℝ) := by
    change (1 : ℝ) / ((σ : ℝ)⁻¹) = (σ : ℝ)
    field_simp [hσ0]
  have hupdate :
      (fun yiNext : E ↦ block_coordinate_update v i (yiNext - v i)) = Function.update v i := by
    funext yiNext
    simpa [sub_eq_add_neg] using
      (block_coordinate_update_eq_update v i (yiNext - v i))
  simpa [dual_block_proximal_gradient_primal_y_step, dual_proximal_gradient_primal_y_step, hσ,
    hupdate] using
    dual_block_proximal_gradient_dual_step_iff_mem_dual_block_proximal_gradient_primal_y_step
      f g σ hf_proper hf_closed hf_strong hg_proper hg_closed hg_convex i yNext v

omit hf_proper hf_closed hf_strong hg_proper hg_closed hg_convex

end

end
