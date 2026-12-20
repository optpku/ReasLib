/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.InnerProductSpace.AffineAdjoint
public import ReasLib.Optimization.Proximal.Basic
public import ReasLib.Optimization.Proximal.Defs
public import ReasLib.Analysis.Convex.ProperFunction
public import Mathlib.Data.EReal.Operations
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Proximal mappings under affine changes of variables

If the linear part `L` of a continuous affine map `φ` satisfies
`L L* = α I` with `α > 0`, the proximal set of a proper function pulled
back by `φ` is obtained from the proximal set of the function scaled by
`α` at `φ(x)`. Each codomain minimizer `z` is lifted by the correction
`x + α⁻¹ L*(z - φ(x))`.

For scalar dilations and translations the proximal set is transported by the
inverse affine map after rescaling the codomain objective. A separate formula
also accounts for an overall scalar multiplying the pulled-back function.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 6.
-/

@[expose] public section

noncomputable section

universe u v

open scoped InnerProduct Pointwise

section

variable {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
variable {W : Type v} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]

/-- The codomain quadratic cost equals the positive coisometry scalar times the quadratic
cost of the scaled adjoint correction, as an equality in the extended reals. -/
lemma scaled_quadratic_on_affine_correction
    (φ : V →ᴬ[ℝ] W) (α : ℝ) (hα : 0 < α)
    (hφ : φ.contLinear ∘L φ.contLinear† = α • 1) (x : V) (z : W) :
    ((((1 / 2 : ℝ) * ‖z - φ x‖ ^ (2 : ℕ)) : ℝ) : EReal) =
      (α : EReal) *
        (((((1 / 2 : ℝ) * ‖(α⁻¹ • φ.contLinear†) (z - φ x)‖ ^ (2 : ℕ)) : ℝ)) : EReal) := by
  -- Convert the real quadratic identity for the adjoint correction into the `EReal` scaling form.
  have hreal :
      ((1 / 2 : ℝ) * ‖z - φ x‖ ^ (2 : ℕ)) =
        α * ((1 / 2 : ℝ) * ‖(α⁻¹ • φ.contLinear†) (z - φ x)‖ ^ (2 : ℕ)) := by
    rw [adjoint_correction_norm_sq φ α hα hφ (z - φ x)]
    field_simp [hα.ne']
  calc
    ((((1 / 2 : ℝ) * ‖z - φ x‖ ^ (2 : ℕ)) : ℝ) : EReal)
        = (((α * ((1 / 2 : ℝ) * ‖(α⁻¹ • φ.contLinear†) (z - φ x)‖ ^ (2 : ℕ)) : ℝ)) : EReal) := by
            exact_mod_cast hreal
    _ = (α : EReal) *
          (((((1 / 2 : ℝ) * ‖(α⁻¹ • φ.contLinear†) (z - φ x)‖ ^ (2 : ℕ)) : ℝ)) : EReal) := by
            rw [EReal.coe_mul]

/-- On the scaled adjoint affine section, the proximal objective of the scaled codomain
function equals the positive coisometry scalar times the pullback proximal objective. -/
lemma scaled_objective_on_correction
    (g : W → EReal) (φ : V →ᴬ[ℝ] W) (α : ℝ) (hα : 0 < α)
    (hφ : φ.contLinear ∘L φ.contLinear† = α • 1) (x : V) (z : W) :
    proximal_objective ((α : EReal) • g) (φ x) z =
      (α : EReal) * proximal_objective (g ∘ φ) x
        (x + (α⁻¹ • φ.contLinear†) (z - φ x)) := by
  have hs_nonneg : 0 ≤ (α : EReal) := by
    exact_mod_cast hα.le
  have hs_top : (α : EReal) ≠ ⊤ := EReal.coe_ne_top _
  -- Expand both proximal objectives, then factor out the common positive scalar `α`.
  calc
    proximal_objective ((α : EReal) • g) (φ x) z
        = (α : EReal) * g z +
            ((((1 / 2 : ℝ) * ‖z - φ x‖ ^ (2 : ℕ)) : ℝ) : EReal) := by
            simp [proximal_objective]
    _ = (α : EReal) * g z +
          (α : EReal) *
            (((((1 / 2 : ℝ) * ‖(α⁻¹ • φ.contLinear†) (z - φ x)‖ ^ (2 : ℕ)) : ℝ)) : EReal) := by
            rw [scaled_quadratic_on_affine_correction φ α hα hφ x z]
    _ = (α : EReal) *
          (g z +
            (((((1 / 2 : ℝ) * ‖(α⁻¹ • φ.contLinear†) (z - φ x)‖ ^ (2 : ℕ)) : ℝ)) : EReal)) := by
            rw [EReal.left_distrib_of_nonneg_of_ne_top hs_nonneg hs_top]
    _ = (α : EReal) * proximal_objective (g ∘ φ) x
          (x + (α⁻¹ • φ.contLinear†) (z - φ x)) := by
            have hsection :
                g z +
                  (((((1 / 2 : ℝ) * ‖(α⁻¹ • φ.contLinear†) (z - φ x)‖ ^ (2 : ℕ)) : ℝ)) : EReal) =
                  proximal_objective (g ∘ φ) x
                    (x + (α⁻¹ • φ.contLinear†) (z - φ x)) := by
              rw [proximal_objective_apply, Function.comp,
                affine_correction_apply φ α hα hφ x z]
              simp
            exact congrArg (fun t : EReal ↦ (α : EReal) * t) hsection

/-- The proximal objective of the scaled codomain function at the affine image is bounded
above by the positive coisometry scalar times the pullback proximal objective. -/
lemma scaled_objective_le_along_fiber
    (g : W → EReal) (φ : V →ᴬ[ℝ] W) (α : ℝ) (hα : 0 < α)
    (hφ : φ.contLinear ∘L φ.contLinear† = α • 1) (x u : V) :
    proximal_objective ((α : EReal) • g) (φ x) (φ u) ≤
      (α : EReal) * proximal_objective (g ∘ φ) x u := by
  have hs_nonneg : 0 ≤ (α : EReal) := by
    exact_mod_cast hα.le
  have hs_top : (α : EReal) ≠ ⊤ := EReal.coe_ne_top _
  have hquad_real :
      ((1 / 2 : ℝ) * ‖φ u - φ x‖ ^ (2 : ℕ)) ≤
        α * ((1 / 2 : ℝ) * ‖u - x‖ ^ (2 : ℕ)) := by
    -- The fiber decomposition shows that the missing residual square is nonnegative.
    have hsplit := affine_fiber_norm_sq_split φ α hα hφ x u
    have hadj := adjoint_correction_norm_sq φ α hα hφ (φ u - φ x)
    have hres_nonneg :
        0 ≤ ‖u - x - ((α⁻¹ • φ.contLinear†) (φ u - φ x))‖ ^ (2 : ℕ) := by
      positivity
    have hbase :
        α⁻¹ * ‖φ u - φ x‖ ^ (2 : ℕ) ≤ ‖u - x‖ ^ (2 : ℕ) := by
      rw [hadj] at hsplit
      nlinarith
    have hsq_le : ‖φ u - φ x‖ ^ (2 : ℕ) ≤ α * ‖u - x‖ ^ (2 : ℕ) := by
      calc
        ‖φ u - φ x‖ ^ (2 : ℕ)
            = α * (α⁻¹ * ‖φ u - φ x‖ ^ (2 : ℕ)) := by
                field_simp [hα.ne']
        _ ≤ α * ‖u - x‖ ^ (2 : ℕ) := mul_le_mul_of_nonneg_left hbase hα.le
    have hhalf :
        (1 / 2 : ℝ) * ‖φ u - φ x‖ ^ (2 : ℕ) ≤
          (1 / 2 : ℝ) * (α * ‖u - x‖ ^ (2 : ℕ)) :=
      mul_le_mul_of_nonneg_left hsq_le (by positivity)
    calc
      (1 / 2 : ℝ) * ‖φ u - φ x‖ ^ (2 : ℕ)
          ≤ (1 / 2 : ℝ) * (α * ‖u - x‖ ^ (2 : ℕ)) := hhalf
      _ = α * ((1 / 2 : ℝ) * ‖u - x‖ ^ (2 : ℕ)) := by ring
  have hquad :
      ((((1 / 2 : ℝ) * ‖φ u - φ x‖ ^ (2 : ℕ)) : ℝ) : EReal) ≤
        (α : EReal) * (((((1 / 2 : ℝ) * ‖u - x‖ ^ (2 : ℕ)) : ℝ)) : EReal) := by
    have hquad' :
        ((((1 / 2 : ℝ) * ‖φ u - φ x‖ ^ (2 : ℕ)) : ℝ) : EReal) ≤
          (((α * ((1 / 2 : ℝ) * ‖u - x‖ ^ (2 : ℕ)) : ℝ)) : EReal) := by
      exact_mod_cast hquad_real
    simpa [EReal.coe_mul] using hquad'
  -- Compare the codomain quadratic term with the pullback quadratic term on the same fiber.
  calc
    proximal_objective ((α : EReal) • g) (φ x) (φ u)
        = (α : EReal) * g (φ u) +
            ((((1 / 2 : ℝ) * ‖φ u - φ x‖ ^ (2 : ℕ)) : ℝ) : EReal) := by
            simp [proximal_objective]
    _ ≤ (α : EReal) * g (φ u) +
          (α : EReal) * (((((1 / 2 : ℝ) * ‖u - x‖ ^ (2 : ℕ)) : ℝ)) : EReal) := by
            simpa [add_assoc, add_left_comm, add_comm] using
              add_le_add_left hquad ((α : EReal) * g (φ u))
    _ = (α : EReal) *
          (g (φ u) + (((((1 / 2 : ℝ) * ‖u - x‖ ^ (2 : ℕ)) : ℝ)) : EReal)) := by
            rw [EReal.left_distrib_of_nonneg_of_ne_top hs_nonneg hs_top]
    _ = (α : EReal) * proximal_objective (g ∘ φ) x u := by
            simp [proximal_objective]

/-- A proximal minimizer of a function pulled back by a scaled coisometric affine map is
sent to a proximal minimizer of the scaled codomain function. -/
lemma pullback_minimizer_maps_to_scaled_minimizer
    (g : W → EReal) (φ : V →ᴬ[ℝ] W) (α : ℝ) (hα : 0 < α)
    (hφ : φ.contLinear ∘L φ.contLinear† = α • 1) (x u : V)
    (hu : u ∈ prox[g ∘ φ] x) :
    φ u ∈ prox[(α : EReal) • g] (φ x) := by
  let T : W → V := fun z ↦ x + (α⁻¹ • φ.contLinear†) (z - φ x)
  have hs_nonneg : 0 ≤ (α : EReal) := by
    exact_mod_cast hα.le
  rw [mem_proximal_mapping_iff] at hu ⊢
  rw [isMinOn_univ_iff] at hu ⊢
  intro z
  have huz :
      proximal_objective (g ∘ φ) x u ≤ proximal_objective (g ∘ φ) x (T z) := hu (T z)
  have hscaled :
      (α : EReal) * proximal_objective (g ∘ φ) x u ≤
        (α : EReal) * proximal_objective (g ∘ φ) x (T z) :=
    mul_le_mul_of_nonneg_left huz hs_nonneg
  -- Compare the pullback minimizer with the canonical affine section of the codomain candidate.
  calc
    proximal_objective ((α : EReal) • g) (φ x) (φ u)
        ≤ (α : EReal) * proximal_objective (g ∘ φ) x u :=
          scaled_objective_le_along_fiber g φ α hα hφ x u
    _ ≤ (α : EReal) * proximal_objective (g ∘ φ) x (T z) := hscaled
    _ = proximal_objective ((α : EReal) • g) (φ x) z := by
          simpa [T] using (scaled_objective_on_correction g φ α hα hφ x z).symm

/-- For a proper extended-real-valued function, every pullback proximal minimizer equals
the scaled adjoint affine correction of its image. -/
lemma pullback_minimizer_eq_affine_correction
    (g : W → EReal) (hg_proper : IsProperExtendedRealFunction g)
    (φ : V →ᴬ[ℝ] W) (α : ℝ) (hα : 0 < α)
    (hφ : φ.contLinear ∘L φ.contLinear† = α • 1) (x u : V)
    (hu : u ∈ prox[g ∘ φ] x) :
    u = x + (α⁻¹ • φ.contLinear†) (φ u - φ x) := by
  let T : W → V := fun z ↦ x + (α⁻¹ • φ.contLinear†) (z - φ x)
  rw [mem_proximal_mapping_iff, isMinOn_univ_iff] at hu
  rcases hg_proper.effective_domain_nonempty with ⟨z₀, hz₀_eff⟩
  have hz₀_top : g z₀ ≠ ⊤ := (mem_effective_domain.mp hz₀_eff).ne
  have hφTz₀ : φ (T z₀) = z₀ := by
    simpa [T] using affine_correction_apply φ α hα hφ x z₀
  have hobj_Tz₀_top : proximal_objective (g ∘ φ) x (T z₀) ≠ ⊤ := by
    -- Properness gives a finite competitor on the same affine section.
    intro htop
    have hfinite :
        g z₀ + ((((1 / 2 : ℝ) * ‖T z₀ - x‖ ^ (2 : ℕ)) : ℝ) : EReal) ≠ ⊤ :=
      EReal.add_ne_top hz₀_top (EReal.coe_ne_top _)
    exact hfinite (by
      simpa [proximal_objective_apply, hφTz₀] using htop)
  have hgu_top : g (φ u) ≠ ⊤ := by
    -- A minimizer cannot have value `⊤` below a finite competitor.
    intro hgu_top
    have hcompare₀ :
        proximal_objective (g ∘ φ) x u ≤ proximal_objective (g ∘ φ) x (T z₀) := hu (T z₀)
    have htop_le : (⊤ : EReal) ≤ proximal_objective (g ∘ φ) x (T z₀) := by
      have htop_eq : proximal_objective (g ∘ φ) x u = ⊤ := by
        calc
          proximal_objective (g ∘ φ) x u
              = g (φ u) + ((((1 / 2 : ℝ) * ‖u - x‖ ^ (2 : ℕ)) : ℝ) : EReal) := by
                  simp [proximal_objective_apply]
          _ = ⊤ := by rw [hgu_top, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
      calc
        (⊤ : EReal) = proximal_objective (g ∘ φ) x u := htop_eq.symm
        _ ≤ proximal_objective (g ∘ φ) x (T z₀) := hcompare₀
    exact hobj_Tz₀_top (top_le_iff.mp htop_le)
  let Tu : V := T (φ u)
  have hφTu : φ Tu = φ u := by
    -- The canonical affine section lands back in the same affine fiber.
    simpa [Tu, T] using affine_correction_apply φ α hα hφ x (φ u)
  have hcompare : proximal_objective (g ∘ φ) x u ≤ proximal_objective (g ∘ φ) x Tu := hu Tu
  have hcompare_real :
      (g (φ u)).toReal + (1 / 2 : ℝ) * ‖u - x‖ ^ (2 : ℕ) ≤
        (g (φ u)).toReal + (1 / 2 : ℝ) * ‖Tu - x‖ ^ (2 : ℕ) := by
    -- After ruling out `⊤`, convert the shared `g (φ u)` term to reals and cancel it.
    exact EReal.coe_le_coe_iff.mp <| by
      simpa [proximal_objective_apply, hφTu, EReal.coe_add,
        EReal.coe_toReal hgu_top (hg_proper.ne_bot (φ u))] using hcompare
  have hsq_le : ‖u - x‖ ^ (2 : ℕ) ≤ ‖Tu - x‖ ^ (2 : ℕ) := by
    nlinarith
  have hsplit :
      ‖u - x‖ ^ (2 : ℕ) = ‖Tu - x‖ ^ (2 : ℕ) + ‖u - Tu‖ ^ (2 : ℕ) := by
    -- The fiber decomposition isolates the residual away from the canonical section.
    have hTu_sub : Tu - x = (α⁻¹ • φ.contLinear†) (φ u - φ x) := by
      simp [Tu, T]
    have huTu_sub :
        u - x - (Tu - x) = u - Tu := by
      abel_nf
    calc
      ‖u - x‖ ^ (2 : ℕ)
          = ‖((α⁻¹ • φ.contLinear†) (φ u - φ x))‖ ^ (2 : ℕ) +
              ‖u - x - ((α⁻¹ • φ.contLinear†) (φ u - φ x))‖ ^ (2 : ℕ) :=
            affine_fiber_norm_sq_split φ α hα hφ x u
      _ = ‖Tu - x‖ ^ (2 : ℕ) + ‖u - Tu‖ ^ (2 : ℕ) := by
            rw [← hTu_sub, huTu_sub]
  have hres_zero : ‖u - Tu‖ ^ (2 : ℕ) = 0 := by
    nlinarith [hsplit, hsq_le]
  have hnorm_zero : ‖u - Tu‖ = 0 := eq_zero_of_pow_eq_zero hres_zero
  have hu_eq_Tu : u = Tu := sub_eq_zero.mp (norm_eq_zero.mp hnorm_zero)
  simpa [Tu, T] using hu_eq_Tu

/-- For a proper extended-real-valued function and a continuous affine map whose linear part
composed with its adjoint is a positive scalar multiple of the identity, the proximal set of the
pullback is the image of the proximal set of the scaled codomain function under the scaled
adjoint affine correction. -/
theorem proximal_mapping_precompose_continuousAffineMap
    (g : W → EReal) (hg_proper : IsProperExtendedRealFunction g)
    (φ : V →ᴬ[ℝ] W) (α : ℝ) (hα : 0 < α)
    (hφ : φ.contLinear ∘L φ.contLinear† = α • 1) (x : V) :
    prox[g ∘ φ] x =
      (fun z ↦ x + (α⁻¹ • φ.contLinear†) (z - φ x)) ''
        prox[(α : EReal) • g] (φ x) := by
  let T : W → V := fun z ↦ x + (α⁻¹ • φ.contLinear†) (z - φ x)
  have hs_nonneg : 0 ≤ (α : EReal) := by
    exact_mod_cast hα.le
  have hs_top : (α : EReal) ≠ ⊤ := EReal.coe_ne_top _
  have hs_bot : (α : EReal) ≠ ⊥ := EReal.coe_ne_bot _
  have hs_zero : (α : EReal) ≠ 0 := by
    exact_mod_cast hα.ne'
  ext u
  constructor
  · intro hu
    rw [Set.mem_image]
    refine ⟨φ u, pullback_minimizer_maps_to_scaled_minimizer g φ α hα hφ x u hu, ?_⟩
    -- A pullback minimizer is the canonical affine correction of its image.
    simpa [T] using (pullback_minimizer_eq_affine_correction g hg_proper φ α hα hφ x u hu).symm
  · rintro ⟨z, hz, rfl⟩
    rw [mem_proximal_mapping_iff] at hz ⊢
    rw [isMinOn_univ_iff] at hz ⊢
    intro v
    have hscaled :
        (α : EReal) * proximal_objective (g ∘ φ) x (T z) ≤
          (α : EReal) * proximal_objective (g ∘ φ) x v := by
      -- Route correction: prove the codomain-to-domain transport by scaling once in `EReal`
      -- and only then dividing by the positive scalar `α`.
      calc
        (α : EReal) * proximal_objective (g ∘ φ) x (T z)
            = proximal_objective ((α : EReal) • g) (φ x) z := by
                simpa [T] using (scaled_objective_on_correction g φ α hα hφ x z).symm
        _ ≤ proximal_objective ((α : EReal) • g) (φ x) (φ v) := hz (φ v)
        _ ≤ (α : EReal) * proximal_objective (g ∘ φ) x v :=
              scaled_objective_le_along_fiber g φ α hα hφ x v
    have hdiv :
        ((α : EReal) * proximal_objective (g ∘ φ) x (T z)) / (α : EReal) ≤
          ((α : EReal) * proximal_objective (g ∘ φ) x v) / (α : EReal) :=
      EReal.monotone_div_right_of_nonneg hs_nonneg hscaled
    rw [mul_comm (α : EReal) (proximal_objective (g ∘ φ) x (T z)),
      mul_comm (α : EReal) (proximal_objective (g ∘ φ) x v),
      ← EReal.mul_div_right,
      ← EReal.mul_div_right,
      EReal.div_mul_cancel hs_bot hs_top hs_zero,
      EReal.div_mul_cancel hs_bot hs_top hs_zero] at hdiv
    simpa [T] using hdiv

end

section
variable {E : Type u} [NormedAddCommGroup E]
variable [NormedSpace ℝ E]

/-- Precomposition by an invertible scalar dilation followed by translation transports the
proximal mapping by the inverse affine map, with the objective scaled by the scalar's square. -/
public theorem proximal_mapping_scaling_translation
    (g : E → EReal) (lam : ℝ) (hlam : lam ≠ 0) (a x : E) :
    prox[fun y ↦ g (lam • y + a)] x =
      (fun z ↦ lam⁻¹ • (z - a)) ''
        prox[((lam ^ 2 : ℝ) : EReal) • g] (lam • x + a) := by
  let f : E → EReal := fun y ↦ g (lam • y + a)
  let s : EReal := ((lam ^ 2 : ℝ) : EReal)
  let g' : E → EReal := s • g
  let S : E → E := fun u ↦ lam • u + a
  let T : E → E := fun z ↦ lam⁻¹ • (z - a)
  have hs_nonneg : 0 ≤ s := by
    change (0 : EReal) ≤ ((lam ^ 2 : ℝ) : EReal)
    exact_mod_cast sq_nonneg lam
  have hs_top : s ≠ ⊤ := EReal.coe_ne_top _
  have hs_bot : s ≠ ⊥ := EReal.coe_ne_bot _
  have hs_zero : s ≠ 0 := by
    simpa [s] using (show (lam ^ 2 : ℝ) ≠ 0 from pow_ne_zero 2 hlam)
  have hST (z : E) : S (T z) = z := by
    calc
      S (T z) = lam • (lam⁻¹ • (z - a)) + a := rfl
      _ = (z - a) + a := by rw [smul_inv_smul₀ hlam]
      _ = z := sub_add_cancel z a
  have hTS (u : E) : T (S u) = u := by
    calc
      T (S u) = lam⁻¹ • (lam • u + a - a) := rfl
      _ = lam⁻¹ • (lam • u) := by simp
      _ = u := inv_smul_smul₀ hlam u
  have hquad (u : E) :
      ((1 / 2 : ℝ) * ‖S u - S x‖ ^ (2 : ℕ)) =
        lam ^ 2 * ((1 / 2 : ℝ) * ‖u - x‖ ^ (2 : ℕ)) := by
    change ((1 / 2 : ℝ) * ‖(lam • u + a) - (lam • x + a)‖ ^ (2 : ℕ)) =
      lam ^ 2 * ((1 / 2 : ℝ) * ‖u - x‖ ^ (2 : ℕ))
    rw [add_sub_add_right_eq_sub, ← smul_sub, norm_smul, Real.norm_eq_abs]
    ring_nf
    simp [sq_abs]
    ring
  have hobjective (u : E) :
      proximal_objective g' (S x) (S u) = s * proximal_objective f x u := by
    calc
      proximal_objective g' (S x) (S u)
          = s * g (lam • u + a) +
              ((((lam ^ 2 : ℝ) * ((1 / 2 : ℝ) * ‖u - x‖ ^ (2 : ℕ)) : ℝ)) : EReal) := by
              rw [proximal_objective, hquad]
              simp [g', s, S]
      _ = s * g (lam • u + a) +
            s * ((((1 / 2 : ℝ) * ‖u - x‖ ^ (2 : ℕ) : ℝ)) : EReal) := by
              simp [s, EReal.coe_mul]
      _ = s * (g (lam • u + a) +
            ((((1 / 2 : ℝ) * ‖u - x‖ ^ (2 : ℕ) : ℝ)) : EReal)) := by
              rw [EReal.left_distrib_of_nonneg_of_ne_top hs_nonneg hs_top]
      _ = s * proximal_objective f x u := by
              simp [proximal_objective, f]
  have hobjective_inv (z : E) :
      proximal_objective g' (S x) z = s * proximal_objective f x (T z) := by
    calc
      proximal_objective g' (S x) z
          = proximal_objective g' (S x) (S (T z)) := by rw [hST z]
      _ = s * proximal_objective f x (T z) := hobjective (T z)
  have hmem_transport (u : E) :
      u ∈ prox[f] x ↔ S u ∈ prox[g'] (S x) := by
    rw [mem_proximal_mapping_iff, mem_proximal_mapping_iff, isMinOn_univ_iff, isMinOn_univ_iff]
    constructor
    · intro hu z
      have huz :
          s * proximal_objective f x u ≤ s * proximal_objective f x (T z) :=
        mul_le_mul_of_nonneg_left (hu (T z)) hs_nonneg
      rw [← hobjective u, ← hobjective_inv z] at huz
      exact huz
    · intro hu v
      have huv :
          s * proximal_objective f x (T (S u)) ≤
            s * proximal_objective f x v := by
        rw [← hobjective_inv (S u), ← hobjective v]
        exact hu (S v)
      have huv' :
          (s * proximal_objective f x (T (S u))) / s ≤
            (s * proximal_objective f x v) / s :=
        EReal.monotone_div_right_of_nonneg hs_nonneg huv
      rw [mul_comm s (proximal_objective f x (T (S u))),
        mul_comm s (proximal_objective f x v),
        ← EReal.mul_div_right,
        ← EReal.mul_div_right,
        EReal.div_mul_cancel hs_bot hs_top hs_zero,
        EReal.div_mul_cancel hs_bot hs_top hs_zero,
        hTS u] at huv'
      exact huv'
  ext u
  constructor
  · intro hu
    rw [Set.mem_image]
    exact ⟨S u, (hmem_transport u).mp hu, hTS u⟩
  · rintro ⟨z, hz, rfl⟩
    exact (hmem_transport (T z)).mpr (by simpa [hST z] using! hz)

/-- For any extended-real-valued function `g` and nonzero real scalar `lam`, the proximal
minimizer set of the scaled pullback `y ↦ lam * g (lam⁻¹ • y)` at `x` equals `lam` times
the proximal minimizer set of `z ↦ g z / lam` at `lam⁻¹ • x`. No properness, convexity,
or positivity assumption is required. -/
public theorem proximal_mapping_smul_precompose_inv_smul
    (g : E → EReal) (lam : ℝ) (hlam : lam ≠ 0) (x : E) :
    prox[fun y : E ↦ (lam : EReal) * g (lam⁻¹ • y)] x =
      lam • prox[fun z : E ↦ g z / (lam : EReal)] (lam⁻¹ • x) := by
  let g' : E → EReal := fun z ↦ (lam : EReal) * g z
  have htransport :=
    proximal_mapping_scaling_translation g' lam⁻¹ (inv_ne_zero hlam) (0 : E) x
  have hcoeff : (lam⁻¹ ^ 2 : ℝ) * lam = lam⁻¹ := by
    field_simp [hlam]
  have hscale :
      (((lam⁻¹) ^ 2 : ℝ) : EReal) • g' =
        fun z : E ↦ g z / (lam : EReal) := by
    funext z
    change ((((lam⁻¹) ^ 2 : ℝ) : EReal) * ((lam : EReal) * g z)) =
      g z / (lam : EReal)
    rw [← mul_assoc]
    rw [show ((((lam⁻¹) ^ 2 : ℝ) : EReal) * (lam : EReal)) =
        ((((lam⁻¹ ^ 2 : ℝ) * lam : ℝ) : EReal)) by
      norm_num [EReal.coe_mul]]
    rw [show ((((lam⁻¹ ^ 2 : ℝ) * lam : ℝ) : EReal)) = ((lam⁻¹ : ℝ) : EReal) by
      exact_mod_cast hcoeff]
    rw [show ((lam⁻¹ : ℝ) : EReal) = (lam : EReal)⁻¹ by
      simpa using (EReal.coe_inv lam)]
    rw [div_eq_mul_inv, mul_comm]
  rw [hscale] at htransport
  simpa [g', Set.image_smul, hlam] using htransport

end
