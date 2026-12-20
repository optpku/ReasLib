/-
Copyright (c) 2026 Wanli Ma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wanli Ma
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Algorithms.ConditionalGradient.Basic
public import ReasLib.Analysis.Convex.Conjugate
public import ReasLib.Analysis.Convex.Conjugate.FenchelYoung
public import ReasLib.Optimization.Optimality.StationaryPoint
public import ReasLib.Optimization.Problems.GeneralizedConditionalGradient

/-!
# Fenchel conjugacy and the conditional-gradient gap

The generalized conditional-gradient gap can be written as the Fenchel–Young residual
for the regularizer evaluated at the current point and the negative gradient of the
smooth term. Fenchel–Young equality characterizes vanishing of the gap by membership
of the negative gradient in the regularizer's subdifferential. In finite dimensions
this gives a stationarity test for the composite problem.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 13.
-/

universe u

open scoped Gradient

@[expose] public section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable (f g : E → EReal)

/-- the generalized conditional-gradient gap integrand splits into the
`x`-dependent affine term and the residual conjugate integrand. -/
private lemma gap_integrand_eq_affine_add_conjugate
    (x p : E) :
    ((inner ℝ (∇ (fun y ↦ EReal.toReal (f y)) x) (x - p) : ℝ) : EReal) + g x - g p =
      (((inner ℝ (∇ (fun y ↦ EReal.toReal (f y)) x) x : ℝ) : EReal) + g x) +
        (((inner ℝ (-∇ (fun y ↦ EReal.toReal (f y)) x) p : ℝ) : EReal) - g p) := by
  -- Rewrite the gap inner product as the affine value at `x` plus the residual linear term in
  -- `p`, matching the textbook conjugate integrand.
  have hinner :
      inner ℝ (∇ (fun y ↦ EReal.toReal (f y)) x) (x - p) =
        inner ℝ (∇ (fun y ↦ EReal.toReal (f y)) x) x + inner ℝ (-∇ (fun y ↦ EReal.toReal (f y)) x) p := by
    rw [inner_sub_right, inner_neg_left, sub_eq_add_neg]
  -- Move the finite real sum into `EReal` and regroup the extended-real additions.
  calc
    ((inner ℝ (∇ (fun y ↦ EReal.toReal (f y)) x) (x - p) : ℝ) : EReal) + g x - g p =
      (((inner ℝ (∇ (fun y ↦ EReal.toReal (f y)) x) x + inner ℝ (-∇ (fun y ↦ EReal.toReal (f y)) x) p : ℝ) : EReal) + g x) - g p := by
        rw [hinner]
    _ =
      ((((inner ℝ (∇ (fun y ↦ EReal.toReal (f y)) x) x : ℝ) : EReal) +
          ((inner ℝ (-∇ (fun y ↦ EReal.toReal (f y)) x) p : ℝ) : EReal)) + g x) - g p := by
        rw [EReal.coe_add]
    _ =
      (((inner ℝ (∇ (fun y ↦ EReal.toReal (f y)) x) x : ℝ) : EReal) + g x) +
        (((inner ℝ (-∇ (fun y ↦ EReal.toReal (f y)) x) p : ℝ) : EReal) - g p) := by
        simp only [sub_eq_add_neg, add_assoc, add_left_comm, add_comm]

/-- the gap-integrand range is the affine shift of the conjugate-integrand
range. -/
private lemma generalized_conditional_gradient_gap_range_eq_affine_shift
    (x : E) :
    Set.range (fun p ↦ ((inner ℝ (∇ (fun y ↦ EReal.toReal (f y)) x) (x - p) : ℝ) : EReal) + g x - g p) =
      (fun z : EReal ↦ (((inner ℝ (∇ (fun y ↦ EReal.toReal (f y)) x) x : ℝ) : EReal) + g x) + z) ''
        Set.range (fun p ↦ ((inner ℝ (-∇ (fun y ↦ EReal.toReal (f y)) x) p : ℝ) : EReal) - g p) := by
  -- Upgrade the pointwise algebraic split to an equality of the corresponding ranges.
  ext z
  constructor
  · rintro ⟨p, rfl⟩
    refine ⟨_, ⟨p, rfl⟩, ?_⟩
    exact gap_integrand_eq_affine_add_conjugate
      f g x p |>.symm
  · rintro ⟨_, ⟨p, rfl⟩, rfl⟩
    refine ⟨p, ?_⟩
    exact gap_integrand_eq_affine_add_conjugate
      f g x p

/-- taking the supremum of an affine translate of a set of extended reals
adds the same affine constant to the supremum. -/
private lemma ereal_sSup_affine_shift (c : EReal) (s : Set EReal) :
    sSup ((fun z : EReal ↦ c + z) '' s) = c + sSup s := by
  -- Handle the three shapes of the translating constant separately: bottom, finite real, and top.
  induction c with
  | bot =>
      simp
  | coe r =>
      have hrbot : (r : EReal) ≠ ⊥ := by
        simp
      have hrtop : (r : EReal) ≠ ⊤ := by
        simp
      have hgc :
          GaloisConnection (fun z : EReal ↦ (r : EReal) + z) (fun z : EReal ↦ z - r) := by
        intro a b
        constructor
        · intro hab
          exact (EReal.le_sub_iff_add_le (.inl hrbot) (.inl hrtop)).2
            (by simpa [add_comm] using hab)
        · intro hab
          have hab' := (EReal.le_sub_iff_add_le (.inl hrbot) (.inl hrtop)).1 hab
          simpa [add_comm] using hab'
      calc
        sSup ((fun z : EReal ↦ (r : EReal) + z) '' s) = ⨆ a ∈ s, (r : EReal) + a := by
          rw [sSup_image]
        _ = (r : EReal) + sSup s := by
          simpa using
            (hgc.l_sSup :
              (r : EReal) + sSup s = ⨆ a ∈ s, (r : EReal) + a).symm
  | top =>
      by_cases hs : sSup s = ⊥
      · apply le_antisymm
        · refine sSup_le ?_
          rintro _ ⟨z, hz, rfl⟩
          have hzbot : z = ⊥ := by
            have hzle : z ≤ sSup s := le_sSup hz
            rwa [hs, le_bot_iff] at hzle
          simp [hzbot]
        · simp [hs]
      · have hex : ∃ z ∈ s, z ≠ ⊥ := by
          by_contra h
          apply hs
          apply le_antisymm
          · refine sSup_le ?_
            intro z hz
            by_cases hzbot : z = ⊥
            · simp [hzbot]
            · exact False.elim (h ⟨z, hz, hzbot⟩)
          · exact bot_le
        rcases hex with ⟨z, hz, hzbot⟩
        have htop : (⊤ : EReal) ∈ ((fun z : EReal ↦ ⊤ + z) '' s) := by
          refine ⟨z, hz, ?_⟩
          simp [EReal.top_add_of_ne_bot hzbot]
        have hsTop : (⊤ : EReal) + sSup s = ⊤ := by
          simp [EReal.top_add_of_ne_bot hs]
        rw [hsTop]
        apply le_antisymm
        · exact le_top
        · exact le_sSup htop

/-- The generalized conditional-gradient norm rewrites as the affine term
`⟪∇ f(x), x⟫ + g(x)` plus the Fenchel conjugate value `g∗(-∇ f(x))`, where the gradient is taken
for the real-valued map `y ↦ (f y).toReal`. -/
-- Proof sketch: expand `generalized_conditional_gradient_norm` as the supremum of the gap
-- objective from Text 13.2, then rewrite
-- `⟪∇(fun y ↦ EReal.toReal (f y))(x), x - p⟫ + g(x) - g(p)` as
-- `⟪∇(fun y ↦ EReal.toReal (f y))(x), x⟫ + g(x) + (⟪-∇(fun y ↦ EReal.toReal (f y))(x), p⟫ - g(p))`. The remaining supremum is exactly the Chapter 4
-- conjugate `g∗ (-∇f(x))`.
theorem generalized_conditional_gradient_norm_eq_inner_add_value_add_conjugate
    (x : E) :
    generalized_conditional_gradient_norm (fun y ↦ EReal.toReal (f y)) g x =
      ((inner ℝ (∇ (fun y ↦ EReal.toReal (f y)) x) x : ℝ) : EReal) +
        g x +
          conjugate_function_primal g (-∇ (fun y ↦ EReal.toReal (f y)) x) := by
  -- Expand `S[(fun y ↦ EReal.toReal (f y)), g](x)` as the supremum of the explicit gap integrand from Text 13.2.
  rw [generalized_conditional_gradient_norm_eq_sSup_inner_sub_add_sub]
  have hconj :
      sSup (Set.range (fun p : E ↦ ((inner ℝ (-∇ (fun y ↦ EReal.toReal (f y)) x) p : ℝ) : EReal) - g p)) =
        conjugate_function_primal g (-∇ (fun y ↦ EReal.toReal (f y)) x) := by
    -- Rewrite the Chapter 4 primal conjugate and identify the Riesz pairing with the inner
    -- product against `-∇ (fun y ↦ EReal.toReal (f y)) x`.
    rw [conjugate_function_primal_apply, conjugate_function_apply]
    apply congrArg sSup
    ext z
    constructor
    · rintro ⟨p, rfl⟩
      refine ⟨p, ?_⟩
      simp [InnerProductSpace.toDualMap_apply_apply]
    · rintro ⟨p, rfl⟩
      refine ⟨p, ?_⟩
      simp [InnerProductSpace.toDualMap_apply_apply]
  -- Split off the constant affine part and recognize the remaining supremum as the conjugate.
  calc
    sSup (Set.range (fun p ↦ ((inner ℝ (∇ (fun y ↦ EReal.toReal (f y)) x) (x - p) : ℝ) : EReal) + g x - g p)) =
      sSup ((fun z : EReal ↦ (((inner ℝ (∇ (fun y ↦ EReal.toReal (f y)) x) x : ℝ) : EReal) + g x) + z) ''
        Set.range (fun p ↦ ((inner ℝ (-∇ (fun y ↦ EReal.toReal (f y)) x) p : ℝ) : EReal) - g p)) := by
        rw [generalized_conditional_gradient_gap_range_eq_affine_shift f g x]
    _ =
      (((inner ℝ (∇ (fun y ↦ EReal.toReal (f y)) x) x : ℝ) : EReal) + g x) +
        sSup (Set.range (fun p ↦ ((inner ℝ (-∇ (fun y ↦ EReal.toReal (f y)) x) p : ℝ) : EReal) - g p)) := by
        rw [ereal_sSup_affine_shift]
    _ = ((inner ℝ (∇ (fun y ↦ EReal.toReal (f y)) x) x : ℝ) : EReal) + g x + conjugate_function_primal g (-∇ (fun y ↦ EReal.toReal (f y)) x) := by
        rw [hconj]

end


section Theorem13_6

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {f g : E → EReal}

private lemma neg_gradient_pairing_eq_neg_inner (x : E) :
    (((-InnerProductSpace.toDual ℝ E (∇ (fun y ↦ EReal.toReal (f y)) x) : Module.Dual ℝ E) x : EReal)) =
      -(((inner ℝ (∇ (fun y ↦ EReal.toReal (f y)) x) x : ℝ) : EReal)) := by
  simp [InnerProductSpace.toDual_apply_eq_toDualMap_apply,
    InnerProductSpace.toDualMap_apply_apply]

/-- The generalized conditional-gradient gap is nonnegative whenever the regularizer is proper. -/
public theorem generalized_conditional_gradient_norm_nonneg
    (hg_proper : IsProperExtendedRealFunction g) (x : E) :
    0 ≤ generalized_conditional_gradient_norm (fun y ↦ EReal.toReal (f y)) g x := by
  have hfenchel :
      (((-InnerProductSpace.toDual ℝ E (∇ (fun y ↦ EReal.toReal (f y)) x) : Module.Dual ℝ E) x : EReal)) ≤
        g x + conjugate_function g (-InnerProductSpace.toDual ℝ E (∇ (fun y ↦ EReal.toReal (f y)) x) : Module.Dual ℝ E) := by
    simpa [add_comm] using
      (fenchel_inequality g x (-InnerProductSpace.toDual ℝ E (∇ (fun y ↦ EReal.toReal (f y)) x) : Module.Dual ℝ E) hg_proper)
  have hresidual :
      (0 : EReal) ≤
        g x + conjugate_function g (-InnerProductSpace.toDual ℝ E (∇ (fun y ↦ EReal.toReal (f y)) x) : Module.Dual ℝ E) -
          (((-InnerProductSpace.toDual ℝ E (∇ (fun y ↦ EReal.toReal (f y)) x) : Module.Dual ℝ E) x : EReal)) := by
    have hpair_ne_top :
        (((-InnerProductSpace.toDual ℝ E (∇ (fun y ↦ EReal.toReal (f y)) x) : Module.Dual ℝ E) x : EReal)) ≠ ⊤ := by simp
    have hpair_ne_bot :
        (((-InnerProductSpace.toDual ℝ E (∇ (fun y ↦ EReal.toReal (f y)) x) : Module.Dual ℝ E) x : EReal)) ≠ ⊥ := by simp
    exact (EReal.sub_nonneg (.inr hpair_ne_top) (.inr hpair_ne_bot)).2 hfenchel
  rw [generalized_conditional_gradient_norm_eq_inner_add_value_add_conjugate]
  simpa [neg_gradient_pairing_eq_neg_inner, conjugate_function_primal_apply,
    InnerProductSpace.toDual_apply_eq_toDualMap_apply, sub_eq_add_neg, add_assoc, add_left_comm,
    add_comm] using hresidual

private lemma generalized_conditional_gradient_norm_eq_zero_iff_fenchel_young_equality
    (x : E) :
    generalized_conditional_gradient_norm (fun y ↦ EReal.toReal (f y)) g x = 0 ↔
      (((-InnerProductSpace.toDual ℝ E (∇ (fun y ↦ EReal.toReal (f y)) x) : Module.Dual ℝ E) x : EReal)) =
        g x + conjugate_function g (-InnerProductSpace.toDual ℝ E (∇ (fun y ↦ EReal.toReal (f y)) x) : Module.Dual ℝ E) := by
  constructor
  · intro hS
    rw [generalized_conditional_gradient_norm_eq_inner_add_value_add_conjugate] at hS
    let r : EReal := g x + conjugate_function g (-InnerProductSpace.toDual ℝ E (∇ (fun y ↦ EReal.toReal (f y)) x) : Module.Dual ℝ E)
    have hshift : (((inner ℝ (∇ (fun y ↦ EReal.toReal (f y)) x) x : ℝ) : EReal) + r) = 0 := by
      simpa [conjugate_function_primal_apply, InnerProductSpace.toDual_apply_eq_toDualMap_apply, r, add_assoc] using hS
    have hcancel : r = -(((inner ℝ (∇ (fun y ↦ EReal.toReal (f y)) x) x : ℝ) : EReal)) := by
      have htranslated := congrArg (fun z : EReal ↦ z - (inner ℝ (∇ (fun y ↦ EReal.toReal (f y)) x) x : ℝ)) hshift
      calc
        r = ((((inner ℝ (∇ (fun y ↦ EReal.toReal (f y)) x) x : ℝ) : EReal) + r) - (inner ℝ (∇ (fun y ↦ EReal.toReal (f y)) x) x : ℝ)) := by
          symm; exact EReal.add_sub_cancel_left
        _ = -(((inner ℝ (∇ (fun y ↦ EReal.toReal (f y)) x) x : ℝ) : EReal)) := by simpa using htranslated
    simpa [r, neg_gradient_pairing_eq_neg_inner] using hcancel.symm
  · intro hfy
    rw [generalized_conditional_gradient_norm_eq_inner_add_value_add_conjugate]
    have hpair : g x + conjugate_function g (-InnerProductSpace.toDual ℝ E (∇ (fun y ↦ EReal.toReal (f y)) x) : Module.Dual ℝ E) = -(((inner ℝ (∇ (fun y ↦ EReal.toReal (f y)) x) x : ℝ) : EReal)) := by
      simpa [neg_gradient_pairing_eq_neg_inner] using hfy.symm
    calc
      ((inner ℝ (∇ (fun y ↦ EReal.toReal (f y)) x) x : ℝ) : EReal) + g x + conjugate_function_primal g (-∇ (fun y ↦ EReal.toReal (f y)) x) =
          ((inner ℝ (∇ (fun y ↦ EReal.toReal (f y)) x) x : ℝ) : EReal) + (g x + conjugate_function g (-InnerProductSpace.toDual ℝ E (∇ (fun y ↦ EReal.toReal (f y)) x) : Module.Dual ℝ E)) := by
            simp [conjugate_function_primal_apply, InnerProductSpace.toDual_apply_eq_toDualMap_apply, add_assoc]
      _ = ((inner ℝ (∇ (fun y ↦ EReal.toReal (f y)) x) x : ℝ) : EReal) + (-(((inner ℝ (∇ (fun y ↦ EReal.toReal (f y)) x) x : ℝ) : EReal))) := by rw [hpair]
      _ = 0 := by simpa [sub_eq_add_neg] using (EReal.sub_self (by simp) (by simp))

public theorem generalized_conditional_gradient_norm_eq_zero_iff_neg_gradient_mem_subdifferential
    (hg_ne_bot : ∀ z, g z ≠ ⊥) (xStar : E) :
    generalized_conditional_gradient_norm (fun y ↦ EReal.toReal (f y)) g xStar = 0 ↔
      (-InnerProductSpace.toDual ℝ E (∇ (fun y ↦ EReal.toReal (f y)) xStar) : Module.Dual ℝ E) ∈ ∂ g(xStar) := by
  rw [generalized_conditional_gradient_norm_eq_zero_iff_fenchel_young_equality]
  simpa using (pairing_eq_add_conjugate_iff_mem_subdifferential g hg_ne_bot xStar
      (-InnerProductSpace.toDual ℝ E (∇ (fun y ↦ EReal.toReal (f y)) xStar) : Module.Dual ℝ E))

variable [FiniteDimensional ℝ E]
-- Local instance justification (proof-local temporary data): finite-dimensional stationarity bridge requires the canonical complete-space instance.
local instance theorem13_6_completeSpace : CompleteSpace E := FiniteDimensional.complete ℝ E

/-- In finite dimensions, the gap vanishes exactly at composite stationary points when `f` is differentiable at the point. -/
public theorem generalized_conditional_gradient_norm_eq_zero_iff_is_stationary_point_of_is_differentiable_at
    (hg_ne_bot : ∀ z, g z ≠ ⊥) (xStar : E) (hdiff : is_differentiable_at f xStar) :
    generalized_conditional_gradient_norm (fun y ↦ EReal.toReal (f y)) g xStar = 0 ↔ is_stationary_point f g xStar := by
  rw [is_stationary_point_iff]
  constructor
  · intro hx
    exact ⟨hdiff, (generalized_conditional_gradient_norm_eq_zero_iff_neg_gradient_mem_subdifferential hg_ne_bot xStar).1 hx⟩
  · rintro ⟨_, hxsub⟩
    exact (generalized_conditional_gradient_norm_eq_zero_iff_neg_gradient_mem_subdifferential hg_ne_bot xStar).2 hxsub

/-- Under a generalized conditional-gradient problem, vanishing of the gap is equivalent to stationarity. -/
public theorem generalized_conditional_gradient_norm_eq_zero_iff_is_stationary_point
    {Lf : NNReal} (hproblem : IsGeneralizedConditionalGradientProblem f g Lf)
    (xStar : effective_domain f) :
    generalized_conditional_gradient_norm (fun y ↦ EReal.toReal (f y)) g xStar = 0 ↔ is_stationary_point f g xStar :=
  generalized_conditional_gradient_norm_eq_zero_iff_is_stationary_point_of_is_differentiable_at
    hproblem.ne_bot xStar (hproblem.is_differentiable_at xStar)

end Theorem13_6
