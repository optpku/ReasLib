/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shu Miao, Zhiyan Wang, Suwan Wu, Changyu Zou, Xinyi Guo, Yunxi Duan, Wanli Ma, Zichen Wang
-/

module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Order.Filter.Extr
public import ReasLib.Analysis.Calculus.ERealDifferentiability
public import ReasLib.Analysis.Optimization.Bregman
public import ReasLib.Optimization.Algorithms.MirrorDescent.BregmanForm
public import ReasLib.Optimization.Proximal.SecondProxObjective
public import Mathlib.Analysis.Convex.Intrinsic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import ReasLib.Analysis.Convex.FunctionScaling
import ReasLib.Optimization.Problems.CompositeMinimizer
import ReasLib.Optimization.Problems.MirrorC
import ReasLib.Optimization.Proximal.LinearizedSecondProxObjective

/-!
# Non-Euclidean proximal-gradient steps

The local model combines the first-order expansion of the smooth term,
the convex penalty, and a Bregman distance weighted by the positive
curvature parameter. Scaling this model by the reciprocal curvature and
shifting by a constant preserves its minimizers and gives the
corresponding Mirror-C update.

The module relates minimization over the potential's finite domain to
minimization of the extended-real model on the whole space. Under the
stated convexity and domain assumptions it gives existence and uniqueness
of the next iterate and establishes the domain conditions used in backtracking.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 10.
-/

@[expose] public section

noncomputable section

universe u

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/- the non-Euclidean proximal-gradient method has two local layers.

- `source-facing`: the one-step update predicate from the chapter text;
- `core/canonical`: canonical `mirror_c_update_objective`;
- `bridge/view`: the later Hilbert-space Bregman rewrite of that objective.

Domain sampling in the surrounding project points to:
- `mirror_c_update_objective` from Definition 9.6 as the owner of the specialized one-step
  Mirror-C minimization problem;
- `IsMinOn` for the argmin clause;
- `PosReal` for the positive curvature parameter `L_k`.

The source-facing owner here specializes the canonical Mirror-C objective to the functional
`fderiv ℝ (fun y ↦ (f y).toReal) xk` and reciprocal curvature `(Lk : ℝ)⁻¹`, but unlike the earlier
totalized set-valued draft it keeps the Chapter 3 regularity clause
`is_differentiable_at f xk` explicit in the owner itself. This is the primitive data needed for
the displayed derivative to have its genuine textbook meaning. The Bregman rewrite is derived API
and is kept separate in the stronger inner-product section below.

Semantic search note: `lean_leansearch` only surfaced the generic `IsMinOn` API here, so the
owner/API repair below follows the existing Chapter 3 and canonical Mirror-C declarations imported in this
file. -/

/-- the non-Euclidean proximal-gradient method: a point `x⁺` is an admissible next iterate of the non-Euclidean
proximal-gradient method from `x^k` with curvature parameter `L_k` when `f` is differentiable at
`x^k` in the extended-real sense, `x⁺` lies in the finite-valued domain of `ω`, and `x⁺` minimizes
the canonical Mirror-C update objective specialized to the functional `f'(x^k)` and reciprocal
curvature `(Lk : ℝ)⁻¹` over that finite-valued domain. -/
structure non_euclidean_proximal_gradient_step
    (f g ω : E → EReal) (xk : E) (Lk : PosReal) (xNext : E) : Prop where
  differentiable : is_differentiable_at f xk
  mem_finite_domain : xNext ∈ finite_domain ω
  minimizer :
    IsMinOn
      (mirror_c_update_objective g ω xk
        (fderiv ℝ (fun y ↦ (f y).toReal) xk) ((Lk : ℝ)⁻¹))
      (finite_domain ω) xNext

/-- Proof irrelevance for the proposition-valued step structure, exposed as a theorem rather than
an inference instance so the explicit data boundary remains clear. -/
theorem non_euclidean_proximal_gradient_step.instSubsingleton
    {f g ω : E → EReal} {xk xNext : E} {Lk : PosReal} :
    Subsingleton (non_euclidean_proximal_gradient_step f g ω xk Lk xNext) :=
  ⟨fun a b => Subsingleton.elim a b⟩

/-- Construct a non-Euclidean proximal-gradient step from its three defining witnesses. -/
def non_euclidean_proximal_gradient_step.build
    {f g ω : E → EReal} {xk xNext : E} {Lk : PosReal}
    (differentiable : is_differentiable_at f xk)
    (mem_finite_domain : xNext ∈ finite_domain ω)
    (minimizer : IsMinOn
      (mirror_c_update_objective g ω xk
        (fderiv ℝ (fun y ↦ (f y).toReal) xk) ((Lk : ℝ)⁻¹))
      (finite_domain ω) xNext) :
    non_euclidean_proximal_gradient_step f g ω xk Lk xNext :=
  ⟨differentiable, mem_finite_domain, minimizer⟩

/-- The non-Euclidean proximal-gradient step predicate is exactly the conjunction of the
extended-real differentiability condition at `x^k`, the finite-domain guard on `x⁺`, and the
canonical Mirror-C minimizer condition for `x⁺` on `finite_domain ω`. -/
@[simp] theorem non_euclidean_proximal_gradient_step_iff
    {f g ω : E → EReal} {xk xNext : E} {Lk : PosReal} :
    non_euclidean_proximal_gradient_step f g ω xk Lk xNext ↔
      is_differentiable_at f xk ∧
      xNext ∈ finite_domain ω ∧
      IsMinOn
        (mirror_c_update_objective g ω xk
          (fderiv ℝ (fun y ↦ (f y).toReal) xk) ((Lk : ℝ)⁻¹))
        (finite_domain ω) xNext :=
  by
    constructor
    · intro hstep
      -- Unpack the source-facing owner into its three stored fields.
      exact ⟨hstep.differentiable, hstep.mem_finite_domain, hstep.minimizer⟩
    · rintro ⟨hdiff, hxNext, hmin⟩
      -- Repackage the same data into the owner predicate.
      exact ⟨hdiff, hxNext, hmin⟩

/-- A non-Euclidean proximal-gradient step starts at a differentiability point of `f`. -/
theorem non_euclidean_proximal_gradient_step.differentiable_at
    {f g ω : E → EReal} {xk xNext : E} {Lk : PosReal}
    (hstep : non_euclidean_proximal_gradient_step f g ω xk Lk xNext) :
    is_differentiable_at f xk :=
  by
    -- Read the differentiability clause directly from the owner fields.
    exact hstep.differentiable

/-- A non-Euclidean proximal-gradient step is a global minimizer of the specialized Mirror-C
objective on `finite_domain ω`. -/
theorem non_euclidean_proximal_gradient_step.isMinOn
    {f g ω : E → EReal} {xk xNext : E} {Lk : PosReal}
    (hstep : non_euclidean_proximal_gradient_step f g ω xk Lk xNext) :
    IsMinOn
      (mirror_c_update_objective g ω xk
        (fderiv ℝ (fun y ↦ (f y).toReal) xk) ((Lk : ℝ)⁻¹))
      (finite_domain ω) xNext :=
  by
    -- Read the minimizer clause directly from the owner fields.
    exact hstep.minimizer

end

section

open scoped Gradient

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/- The remainder of the file is a `bridge/view` layer.

The owner abstraction is still `mirror_c_update_objective`, but rewriting it into the textbook
Bregman model is already controlled upstream by Text 9.10. The source-facing textbook reading now
needs the explicit differentiability hypothesis
`hfxk : is_differentiable_at f xk`, so the displayed first-order term uses the genuine textbook
derivative of `f` at `x^k` and the added constant `f xk` is finite.

The Bregman model is therefore derived API for the same owner rather than a second root
definition. The Bregman-distance term itself is reused through canonical totalized owner `B[ω]`;
Text 9.10 compares the resulting minimizers only on `finite_domain ω`, so the candidate point
must carry that guard explicitly in the bridge API below. -/

-- Proof sketch: first apply the owner-level canonical Bregman bridge
-- `isMinOn_mirror_c_update_objective_iff_isMinOn_bregman_form` with
-- `s = fderiv ℝ (fun y ↦ (f y).toReal) xk` and `t = (Lk : ℝ)⁻¹`. Then use `hfxk` to rewrite the
-- linear term through the genuine gradient `∇ (fun y ↦ (f y).toReal) xk`, multiply the objective
-- by the positive constant `Lk`, and add the `x`-independent finite constant `f xk`.

omit [CompleteSpace E] in
/-- differentiability at `x^k` forces `f xk` to be a finite
extended-real value, so it can be rewritten through `toReal`. -/
lemma differentiable_at_value_eq_coe_toReal
    {f : E → EReal} {xk : E} (hfxk : is_differentiable_at f xk) :
    f xk = (((f xk).toReal : ℝ) : EReal) := by
  -- Differentiability places `xk` in the interior of `finite_domain f`, hence at a finite value.
  have hxk_mem : xk ∈ finite_domain f := interior_subset hfxk.1
  exact (EReal.coe_toReal (mem_effective_domain.mp hxk_mem.1).ne hxk_mem.2).symm

/-- in the Hilbert-space setting, the displayed derivative acts by
the gradient pairing. -/
lemma fderiv_toReal_apply_eq_inner_gradient
    {f : E → EReal} {xk x : E} (hfxk : is_differentiable_at f xk) :
    fderiv ℝ (fun y ↦ (f y).toReal) xk x =
      inner ℝ (∇ (fun y ↦ (f y).toReal) xk) x := by
  -- In a Hilbert space the Fréchet derivative acts by pairing with the gradient.
  exact HasGradientAt.fderiv_apply hfxk.2.hasGradientAt

/-- the canonical Bregman-form objective specialized to the derivative
of `f` at `x^k` and reciprocal curvature `(L_k)⁻¹`. -/
def scaled_bregman_objective
    (f g ω : E → EReal) (xk : E) (Lk : PosReal) : E → EReal :=
  secondProxObjective
    (fun x ↦
      ((((Lk : ℝ)⁻¹ * fderiv ℝ (fun y ↦ (f y).toReal) xk x : ℝ) : EReal) +
        (((Lk : ℝ)⁻¹ : EReal) * g x)))
    ω xk

/-- Evaluating `scaled_bregman_objective` at `x` gives the specialized canonical Bregman-form
integrand. -/
@[simp] theorem scaled_bregman_objective_apply
    (f g ω : E → EReal) (xk x : E) (Lk : PosReal) :
    scaled_bregman_objective f g ω xk Lk x =
      ((((Lk : ℝ)⁻¹ * fderiv ℝ (fun y ↦ (f y).toReal) xk x : ℝ) : EReal) +
        (((Lk : ℝ)⁻¹ : EReal) * g x) +
        ((B[ω] x xk : ℝ) : EReal)) :=
  rfl

/-- the textbook non-Euclidean proximal-gradient local model. -/
def non_euclidean_textbook_model
    (f g ω : E → EReal) (xk : E) (Lk : PosReal) : E → EReal :=
  fun x ↦
    ((f xk +
        ((inner ℝ (∇ (fun y ↦ (f y).toReal) xk) (x - xk) : ℝ) : EReal)) +
      g x) +
      (((Lk : ℝ) * B[ω] x xk : ℝ) : EReal)

/-- Evaluating `non_euclidean_textbook_model` at `x` gives the displayed Bregman-regularized
first-order model from the non-Euclidean proximal-gradient method. -/
@[simp] theorem non_euclidean_textbook_model_apply
    (f g ω : E → EReal) (xk x : E) (Lk : PosReal) :
    non_euclidean_textbook_model f g ω xk Lk x =
      ((f xk +
          ((inner ℝ (∇ (fun y ↦ (f y).toReal) xk) (x - xk) : ℝ) : EReal)) +
        g x) +
        (((Lk : ℝ) * B[ω] x xk : ℝ) : EReal) :=
  rfl

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] in
/-- multiplying an objective by a positive real scalar and adding a
finite real constant preserves its minimizers on any fixed set. -/
lemma isMinOn_iff_of_pos_mul_add_constant
    {φ ψ : E → EReal} {s : Set E} {z : E} {a c : ℝ} (ha : 0 < a)
    (hobj : ∀ x, φ x = (((a : ℝ) : EReal) * ψ x) + (c : EReal)) :
    IsMinOn φ s z ↔ IsMinOn ψ s z := by
  have hscale_pos : 0 < ((a : ℝ) : EReal) := by
    exact_mod_cast ha
  have hscale_top : ((a : ℝ) : EReal) ≠ ⊤ := EReal.coe_ne_top _
  have hscale_bot : ((a : ℝ) : EReal) ≠ ⊥ := EReal.coe_ne_bot _
  have hscale_zero : ((a : ℝ) : EReal) ≠ 0 := by
    exact_mod_cast ha.ne'
  rw [isMinOn_iff, isMinOn_iff]
  constructor
  · intro hz y hy
    -- Cancel the common additive constant and divide by the positive scale.
    have hzy := hz y hy
    rw [hobj z, hobj y] at hzy
    have hscaled :
        (((a : ℝ) : EReal) * ψ z) ≤ (((a : ℝ) : EReal) * ψ y) :=
      ((EReal.addLECancellable_coe c).add_le_add_iff_right).mp hzy
    have hdiv :
        ((((a : ℝ) : EReal) * ψ z) / ((a : ℝ) : EReal)) ≤
          ((((a : ℝ) : EReal) * ψ y) / ((a : ℝ) : EReal)) :=
      EReal.monotone_div_right_of_nonneg hscale_pos.le hscaled
    rw [mul_comm (((a : ℝ) : EReal)) (ψ z), mul_comm (((a : ℝ) : EReal)) (ψ y)] at hdiv
    rw [← EReal.mul_div_right, ← EReal.mul_div_right,
      EReal.div_mul_cancel hscale_bot hscale_top hscale_zero,
      EReal.div_mul_cancel hscale_bot hscale_top hscale_zero] at hdiv
    exact hdiv
  · intro hz y hy
    -- Reinsert the positive scale and then add back the constant shift.
    have hscaled :
        (((a : ℝ) : EReal) * ψ z) ≤ (((a : ℝ) : EReal) * ψ y) :=
      mul_le_mul_of_nonneg_left (hz y hy) hscale_pos.le
    have hshifted := ((EReal.addLECancellable_coe c).add_le_add_iff_right).mpr hscaled
    calc
      φ z = (((a : ℝ) : EReal) * ψ z) + (c : EReal) := hobj z
      _ ≤ (((a : ℝ) : EReal) * ψ y) + (c : EReal) := hshifted
      _ = φ y := (hobj y).symm

/-- the textbook non-Euclidean proximal-gradient model is an
`x`-independent finite constant plus the positive scalar `L_k` times the canonical Bregman-form
objective specialized to `f'(x^k)` and `(L_k)⁻¹`. -/
lemma non_euclidean_model_eq_constant_add_scaled_bregman_objective
    (f g ω : E → EReal) (xk x : E) (Lk : PosReal)
    (hfxk : is_differentiable_at f xk) :
    non_euclidean_textbook_model f g ω xk Lk x =
      (((f xk).toReal - inner ℝ (∇ (fun y ↦ (f y).toReal) xk) xk : ℝ) : EReal) +
        (((Lk : ℝ) : EReal) * scaled_bregman_objective f g ω xk Lk x) := by
  let gradk : E := ∇ (fun y ↦ (f y).toReal) xk
  have hL_nonneg : (0 : EReal) ≤ ((Lk : ℝ) : EReal) := by
    exact_mod_cast (PosReal.coe_pos Lk).le
  have hL_ne_top : ((Lk : ℝ) : EReal) ≠ ⊤ := EReal.coe_ne_top _
  have hL_ne_zero : (Lk : ℝ) ≠ 0 := (PosReal.coe_pos Lk).ne'
  have hlinear :
      fderiv ℝ (fun y ↦ (f y).toReal) xk x = inner ℝ gradk x := by
    exact fderiv_toReal_apply_eq_inner_gradient (x := x) hfxk
  have hscaled :
      (((Lk : ℝ) : EReal) * scaled_bregman_objective f g ω xk Lk x) =
        ((inner ℝ gradk x : ℝ) : EReal) + g x + (((Lk : ℝ) * B[ω] x xk : ℝ) : EReal) := by
    let a : EReal := (((Lk : ℝ)⁻¹ : EReal) * ((inner ℝ gradk x : ℝ) : EReal))
    let b : EReal := (((Lk : ℝ)⁻¹ : EReal) * g x)
    let c : EReal := ((B[ω] x xk : ℝ) : EReal)
    have hrecip_cast :
        (((Lk : ℝ) : EReal) * (((Lk : ℝ)⁻¹ : EReal))) = 1 := by
      simpa [EReal.coe_mul] using!
        congrArg (fun t : ℝ ↦ (t : EReal)) (mul_inv_cancel₀ hL_ne_zero)
    have hfirst :
        (((Lk : ℝ) : EReal) * a) =
          ((inner ℝ gradk x : ℝ) : EReal) := by
      dsimp [a]
      rw [← mul_assoc, hrecip_cast, one_mul]
    have hsecond :
        (((Lk : ℝ) : EReal) * (((Lk : ℝ)⁻¹ : EReal) * g x)) = g x := by
      calc
        (((Lk : ℝ) : EReal) * (((Lk : ℝ)⁻¹ : EReal) * g x)) =
            ((((Lk : ℝ) : EReal) * (((Lk : ℝ)⁻¹ : EReal))) * g x) := by
              rw [← mul_assoc]
        _ = g x := by
              rw [hrecip_cast, one_mul]
    have hdistrib1 :
        (((Lk : ℝ) : EReal) * (a + b + c)) =
          (((Lk : ℝ) : EReal) * (a + b)) + (((Lk : ℝ) : EReal) * c) := by
      rw [EReal.left_distrib_of_nonneg_of_ne_top hL_nonneg hL_ne_top]
    have hdistrib2 :
        (((Lk : ℝ) : EReal) * (a + b)) =
          (((Lk : ℝ) : EReal) * a) + (((Lk : ℝ) : EReal) * b) := by
      rw [EReal.left_distrib_of_nonneg_of_ne_top hL_nonneg hL_ne_top]
    -- Expand the scaled canonical Bregman objective and cancel the reciprocal curvature.
    calc
      (((Lk : ℝ) : EReal) * scaled_bregman_objective f g ω xk Lk x) =
          (((Lk : ℝ) : EReal) * (a + b + c)) := by
            simp [scaled_bregman_objective_apply, hlinear, a, b, c, EReal.coe_mul, EReal.coe_inv]
      _ =
          ((((Lk : ℝ) : EReal) * a) +
            (((Lk : ℝ) : EReal) * b)) +
              (((Lk : ℝ) : EReal) * c) := by
                rw [hdistrib1, hdistrib2]
      _ = ((inner ℝ gradk x : ℝ) : EReal) + g x + (((Lk : ℝ) * B[ω] x xk : ℝ) : EReal) := by
            dsimp [a, b, c]
            rw [hfirst, hsecond]
  have hsub :
      inner ℝ gradk (x - xk) = inner ℝ gradk x - inner ℝ gradk xk := by
    simpa [sub_eq_add_neg] using inner_sub_right gradk x xk
  -- Normalize the textbook model to the same finite-constant-plus-scaled-objective form.
  symm
  calc
    (((f xk).toReal - inner ℝ (∇ (fun y ↦ (f y).toReal) xk) xk : ℝ) : EReal) +
        (((Lk : ℝ) : EReal) * scaled_bregman_objective f g ω xk Lk x) =
      (((f xk).toReal - inner ℝ gradk xk : ℝ) : EReal) +
        (((inner ℝ gradk x : ℝ) : EReal) + g x + (((Lk : ℝ) * B[ω] x xk : ℝ) : EReal)) := by
          rw [hscaled]
    _ = non_euclidean_textbook_model f g ω xk Lk x := by
          rw [non_euclidean_textbook_model_apply, differentiable_at_value_eq_coe_toReal hfxk, hsub]
          simp [gradk, sub_eq_add_neg, add_assoc, add_left_comm, add_comm]

/-- positive affine rescaling transports `IsMinOn` from the canonical Mirror-C
Bregman-form objective to the textbook non-Euclidean proximal-gradient model and back on
`finite_domain ω`. -/
lemma isMinOn_scaled_bregman_objective_iff_isMinOn_non_euclidean_model
    (f g ω : E → EReal) (xk xNext : E) (Lk : PosReal)
    (hfxk : is_differentiable_at f xk) :
    IsMinOn (scaled_bregman_objective f g ω xk Lk) (finite_domain ω) xNext ↔
      IsMinOn (non_euclidean_textbook_model f g ω xk Lk) (finite_domain ω) xNext := by
  -- Positive affine rescaling preserves minimizers on the finite-domain set.
  exact
    (isMinOn_iff_of_pos_mul_add_constant
      (φ := non_euclidean_textbook_model f g ω xk Lk)
      (ψ := scaled_bregman_objective f g ω xk Lk)
      (s := finite_domain ω) (z := xNext)
      (a := (Lk : ℝ))
      (c := (f xk).toReal - inner ℝ (∇ (fun y ↦ (f y).toReal) xk) xk)
      (PosReal.coe_pos Lk)
      (fun x ↦ by
        simpa [add_comm] using
          non_euclidean_model_eq_constant_add_scaled_bregman_objective
            f g ω xk x Lk hfxk)).symm

/-- outside `effective_domain g`, the scaled canonical Bregman-form
objective is forced to `⊤`. -/
lemma scaled_bregman_objective_eq_top_of_not_mem_effective_domain
    (f g ω : E → EReal) (xk y : E) (Lk : PosReal)
    (hy : y ∉ effective_domain g) :
    scaled_bregman_objective f g ω xk Lk y = ⊤ := by
  have hgy_top : g y = ⊤ := by
    exact le_antisymm le_top (not_lt.mp (by simpa using hy))
  have hscaled_top :
      (((Lk : ℝ)⁻¹ : EReal) * (⊤ : EReal)) = ⊤ := by
    simpa using! EReal.coe_mul_top_of_pos (inv_pos.mpr (PosReal.coe_pos Lk))
  -- Once the `g` term is `⊤`, the remaining finite casts cannot change that.
  rw [scaled_bregman_objective_apply, hgy_top, hscaled_top]
  rw [EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]
  rw [EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]

/-- at the current iterate `x^k`, the scaled Bregman objective is
strictly below `⊤` whenever `x^k ∈ effective_domain g`. -/
lemma scaled_bregman_objective_lt_top_at_current_iterate
    (f g ω : E → EReal) (xk : E) (Lk : PosReal)
    (hxk : xk ∈ effective_domain g) :
    scaled_bregman_objective f g ω xk Lk xk < ⊤ := by
  have hscale_nonneg : (0 : EReal) ≤ ((((Lk : ℝ)⁻¹ : ℝ) : EReal)) := by
    exact_mod_cast inv_nonneg.mpr (PosReal.coe_pos Lk).le
  have hscaled_ne_top :
      ((((Lk : ℝ)⁻¹ : EReal) * g xk) ≠ ⊤) := by
    exact
      (EReal.mul_ne_top _ _).2
        ⟨Or.inl (EReal.coe_ne_bot _), Or.inl hscale_nonneg,
          Or.inl (EReal.coe_ne_top _), Or.inr (mem_effective_domain.mp hxk).ne⟩
  -- On the diagonal the Bregman term vanishes, so only one finite cast and the scaled `g` term
  -- remain.
  rw [scaled_bregman_objective_apply, bregmanDistance_self_eq_zero]
  refine EReal.add_lt_top ?_ (EReal.coe_ne_top _)
  exact EReal.add_ne_top (EReal.coe_ne_top _) hscaled_ne_top

omit [CompleteSpace E] in
/-- under the Bregman-potential hypotheses, any point in
`effective_domain g` automatically lies in `finite_domain ω`. -/
lemma mem_finite_domain_of_mem_effective_domain
    {g ω : E → EReal} (hω : IsBregmanPotentialOn ω (effective_domain g) (1 : ℝ))
    {x : E} (hx : x ∈ effective_domain g) :
    x ∈ finite_domain ω := by
  -- The potential hypothesis supplies both membership in `dom(ω)` and exclusion of `⊥`.
  exact ⟨hω.subset_effective_domain hx, hω.toIsProperExtendedRealFunction.ne_bot x⟩

/-- under the Bregman-potential hypotheses, minimizing the scaled
canonical Bregman-form objective on `finite_domain ω` is equivalent to minimizing it on all of
`E`, together with membership in `effective_domain g`. -/
lemma isMinOn_scaled_bregman_finiteDomain_iff_mem_effectiveDomain
    (f g ω : E → EReal) (xk xNext : E) (Lk : PosReal)
    (hω : IsBregmanPotentialOn ω (effective_domain g) (1 : ℝ))
    (hxk : xk ∈ effective_domain g ∩ subdifferential_domain ω) :
    IsMinOn (scaled_bregman_objective f g ω xk Lk) (finite_domain ω) xNext ↔
      xNext ∈ effective_domain g ∧
        IsMinOn (scaled_bregman_objective f g ω xk Lk) Set.univ xNext := by
  constructor
  · intro hmin
    have hxkω_fin : xk ∈ finite_domain ω := by
      -- Upgrade the current iterate from `effective_domain g` to the finite domain of `ω`.
      exact mem_finite_domain_of_mem_effective_domain hω hxk.1
    have hxnext_lt_top :
        scaled_bregman_objective f g ω xk Lk xNext < ⊤ := by
      -- Compare the minimizer with the current iterate, whose objective value is strictly below
      -- `⊤`.
      exact
        lt_of_le_of_lt
          ((isMinOn_iff.mp hmin) xk hxkω_fin)
          (scaled_bregman_objective_lt_top_at_current_iterate f g ω xk Lk hxk.1)
    have hxNext_eff : xNext ∈ effective_domain g := by
      by_contra hxNext_eff
      have htop :
          scaled_bregman_objective f g ω xk Lk xNext = ⊤ :=
        scaled_bregman_objective_eq_top_of_not_mem_effective_domain f g ω xk xNext Lk hxNext_eff
      exact (lt_top_iff_ne_top.mp hxnext_lt_top) htop
    refine ⟨hxNext_eff, ?_⟩
    rw [isMinOn_univ_iff]
    intro y
    by_cases hy : y ∈ effective_domain g
    · -- On feasible comparison points, `hω` upgrades the domain witness to `finite_domain ω`.
      have hyω_fin : y ∈ finite_domain ω := by
        exact mem_finite_domain_of_mem_effective_domain hω hy
      exact (isMinOn_iff.mp hmin) y hyω_fin
    · -- Outside `effective_domain g`, the objective is `⊤`, so the inequality is automatic.
      rw [scaled_bregman_objective_eq_top_of_not_mem_effective_domain f g ω xk y Lk hy]
      exact le_top
  · rintro ⟨hxNext_eff, hmin⟩
    -- Restrict the global minimizing inequality back to `finite_domain ω`.
    rw [isMinOn_iff]
    intro y hy
    exact (isMinOn_univ_iff.mp hmin) y

/-- If `f` is differentiable at `x^k` in the extended-real sense, then the specialized Mirror-C owner
for the non-Euclidean proximal-gradient method has exactly the same minimizers as the textbook Bregman-regularized local
model `non_euclidean_textbook_model f g ω xk Lk` on `finite_domain ω`. -/
theorem isMinOn_mirror_c_update_iff_isMinOn_textbook_model
    (f g ω : E → EReal) (xk xNext : E) (Lk : PosReal)
    (hfxk : is_differentiable_at f xk) (hxNext : xNext ∈ finite_domain ω) :
    IsMinOn
      (mirror_c_update_objective g ω xk
        (fderiv ℝ (fun y ↦ (f y).toReal) xk) ((Lk : ℝ)⁻¹))
      (finite_domain ω) xNext ↔
      IsMinOn (non_euclidean_textbook_model f g ω xk Lk) (finite_domain ω) xNext :=
  by
    -- First pass through the canonical Bregman-form bridge, then rescale to the textbook model.
    calc
      IsMinOn
          (mirror_c_update_objective g ω xk
            (fderiv ℝ (fun y ↦ (f y).toReal) xk) ((Lk : ℝ)⁻¹))
          (finite_domain ω) xNext ↔
        IsMinOn (scaled_bregman_objective f g ω xk Lk) (finite_domain ω) xNext := by
          convert!
            (isMinOn_mirror_c_update_objective_iff_isMinOn_bregman_form
              g ω xk xNext (fderiv ℝ (fun y ↦ (f y).toReal) xk) ((Lk : ℝ)⁻¹) hxNext) using 1
      _ ↔ IsMinOn (non_euclidean_textbook_model f g ω xk Lk) (finite_domain ω) xNext :=
        isMinOn_scaled_bregman_objective_iff_isMinOn_non_euclidean_model f g ω xk xNext Lk hfxk

/-- the same positive-affine transport also identifies the scaled
canonical Bregman objective with the textbook model on the unconstrained set `Set.univ`. -/
lemma isMinOn_scaled_bregman_objective_iff_isMinOn_non_euclidean_model_univ
    (f g ω : E → EReal) (xk xNext : E) (Lk : PosReal)
    (hfxk : is_differentiable_at f xk) :
    IsMinOn (scaled_bregman_objective f g ω xk Lk) Set.univ xNext ↔
      IsMinOn (non_euclidean_textbook_model f g ω xk Lk) Set.univ xNext := by
  -- Reuse the generic positive-affine minimizer transport on the unconstrained set.
  exact
    (isMinOn_iff_of_pos_mul_add_constant
      (φ := non_euclidean_textbook_model f g ω xk Lk)
      (ψ := scaled_bregman_objective f g ω xk Lk)
      (s := Set.univ) (z := xNext)
      (a := (Lk : ℝ))
      (c := (f xk).toReal - inner ℝ (∇ (fun y ↦ (f y).toReal) xk) xk)
      (PosReal.coe_pos Lk)
      (fun x ↦ by
        simpa [add_comm] using
          non_euclidean_model_eq_constant_add_scaled_bregman_objective
            f g ω xk x Lk hfxk)).symm

/-- Under the extended-real differentiability hypothesis, the non-Euclidean proximal-gradient method is equivalent to minimizing
the textbook Bregman-regularized local model `non_euclidean_textbook_model f g ω xk Lk` on
`finite_domain ω`, together with the explicit finite-domain guard on `x⁺`. -/
theorem non_euclidean_proximal_gradient_step_iff_isMinOn_textbook_model
    {f g ω : E → EReal} {xk xNext : E} {Lk : PosReal}
    (hfxk : is_differentiable_at f xk) :
    non_euclidean_proximal_gradient_step f g ω xk Lk xNext ↔
      xNext ∈ finite_domain ω ∧
        IsMinOn (non_euclidean_textbook_model f g ω xk Lk) (finite_domain ω) xNext := by
  rw [non_euclidean_proximal_gradient_step_iff]
  constructor
  · rintro ⟨_, hxNext, hmin⟩
    -- Replace the Mirror-C minimizer clause by the textbook-model one on `finite_domain ω`.
    exact
      ⟨hxNext,
        (isMinOn_mirror_c_update_iff_isMinOn_textbook_model
          f g ω xk xNext Lk hfxk hxNext).mp hmin⟩
  · rintro ⟨hxNext, hmin⟩
    -- Repackage the same minimizing point back into the source-facing owner surface.
    exact
      ⟨hfxk, hxNext,
        (isMinOn_mirror_c_update_iff_isMinOn_textbook_model
          f g ω xk xNext Lk hfxk hxNext).mpr hmin⟩

/-- the non-Euclidean proximal-gradient method: under the canonical Bregman-potential hypotheses on `ω` over
`effective_domain g` and the current-iterate domain clause, admissible next iterates are exactly
the points in `effective_domain g` that minimize `non_euclidean_textbook_model f g ω xk Lk` on
`Set.univ`. -/
theorem
    non_euclidean_proximal_gradient_step_iff_mem_effective_domain_and_isMinOn_textbook_model_univ
    {f g ω : E → EReal} {xk xNext : E} {Lk : PosReal}
    (hω : IsBregmanPotentialOn ω (effective_domain g) (1 : ℝ))
    (hfxk : is_differentiable_at f xk)
    (hxk : xk ∈ effective_domain g ∩ subdifferential_domain ω) :
    non_euclidean_proximal_gradient_step f g ω xk Lk xNext ↔
      xNext ∈ effective_domain g ∧
        IsMinOn (non_euclidean_textbook_model f g ω xk Lk) Set.univ xNext := by
  -- Route correction: use the already-stabilized scaled-objective `Set.univ` bridge first, then
  -- convert the minimizer predicate through the positive affine identity.
  constructor
  · intro hstep
    rcases (non_euclidean_proximal_gradient_step_iff.mp hstep) with ⟨_, hxNext_fin, hmin⟩
    have hscaled_finite :
        IsMinOn (scaled_bregman_objective f g ω xk Lk) (finite_domain ω) xNext := by
      convert!
        (isMinOn_mirror_c_update_objective_iff_isMinOn_bregman_form
          g ω xk xNext (fderiv ℝ (fun y ↦ (f y).toReal) xk) ((Lk : ℝ)⁻¹) hxNext_fin).mp hmin using 1
    rcases
        (isMinOn_scaled_bregman_finiteDomain_iff_mem_effectiveDomain
          f g ω xk xNext Lk hω hxk).mp hscaled_finite with
      ⟨hxNext_eff, hmin_scaled⟩
    exact
      ⟨hxNext_eff,
        (isMinOn_scaled_bregman_objective_iff_isMinOn_non_euclidean_model_univ
          f g ω xk xNext Lk hfxk).mp hmin_scaled⟩
  · rintro ⟨hxNext_eff, hmin_model⟩
    have hmin_scaled_univ :
        IsMinOn (scaled_bregman_objective f g ω xk Lk) Set.univ xNext :=
      (isMinOn_scaled_bregman_objective_iff_isMinOn_non_euclidean_model_univ
        f g ω xk xNext Lk hfxk).mpr hmin_model
    have hmin_scaled_finite :
        IsMinOn (scaled_bregman_objective f g ω xk Lk) (finite_domain ω) xNext := by
      exact
        (isMinOn_scaled_bregman_finiteDomain_iff_mem_effectiveDomain
          f g ω xk xNext Lk hω hxk).mpr ⟨hxNext_eff, hmin_scaled_univ⟩
    have hxNext_fin : xNext ∈ finite_domain ω := by
      -- Convert the `effective_domain g` witness back to the finite-domain guard used by the owner.
      exact mem_finite_domain_of_mem_effective_domain hω hxNext_eff
    refine (non_euclidean_proximal_gradient_step_iff).mpr ?_
    refine ⟨hfxk, hxNext_fin, ?_⟩
    simpa [scaled_bregman_objective] using
      (isMinOn_mirror_c_update_objective_iff_isMinOn_bregman_form
        g ω xk xNext (fderiv ℝ (fun y ↦ (f y).toReal) xk) ((Lk : ℝ)⁻¹) hxNext_fin).mpr
        hmin_scaled_finite

/-- For a Bregman potential and a differentiable base point in `dom(g) ∩ dom(∂ω)`, a next
iterate is admissible exactly when it lies in `dom(g)` and globally minimizes the textbook
model. -/
theorem non_euclidean_proximal_gradient_step_iff_textbook_model_argmin
    {f g ω : E → EReal} {xk xNext : E} {Lk : PosReal}
    (hω : IsBregmanPotentialOn ω (effective_domain g) (1 : ℝ))
    (hfxk : is_differentiable_at f xk)
    (hxk : xk ∈ effective_domain g ∩ subdifferential_domain ω) :
    non_euclidean_proximal_gradient_step f g ω xk Lk xNext ↔
      xNext ∈ effective_domain g ∧
        IsMinOn (non_euclidean_textbook_model f g ω xk Lk) Set.univ xNext := by
  exact
    non_euclidean_proximal_gradient_step_iff_mem_effective_domain_and_isMinOn_textbook_model_univ
      hω hfxk hxk

/-- under the Bregman-potential and current-iterate hypotheses, every
admissible non-Euclidean proximal-gradient step lands in `effective_domain g`. -/
theorem non_euclidean_proximal_gradient_step.mem_effective_domain
    {f g ω : E → EReal} {xk xNext : E} {Lk : PosReal}
    (hω : IsBregmanPotentialOn ω (effective_domain g) (1 : ℝ))
    (hxk : xk ∈ effective_domain g ∩ subdifferential_domain ω)
    (hstep : non_euclidean_proximal_gradient_step f g ω xk Lk xNext) :
    xNext ∈ effective_domain g := by
  -- Feed the step's built-in differentiability witness into the canonical unconstrained
  -- characterization, then project the domain membership conclusion.
  exact
    ((non_euclidean_proximal_gradient_step_iff_mem_effective_domain_and_isMinOn_textbook_model_univ
      (f := f) (g := g) (ω := ω) (xk := xk) (xNext := xNext) (Lk := Lk)
      hω hstep.differentiable_at hxk).mp hstep).1

/-- under the Bregman-potential and current-iterate hypotheses, every
admissible non-Euclidean proximal-gradient step is a global minimizer of the textbook model on
`Set.univ`. -/
theorem non_euclidean_proximal_gradient_step.isMinOn_textbook_model_univ
    {f g ω : E → EReal} {xk xNext : E} {Lk : PosReal}
    (hω : IsBregmanPotentialOn ω (effective_domain g) (1 : ℝ))
    (hxk : xk ∈ effective_domain g ∩ subdifferential_domain ω)
    (hstep : non_euclidean_proximal_gradient_step f g ω xk Lk xNext) :
    IsMinOn (non_euclidean_textbook_model f g ω xk Lk) Set.univ xNext := by
  -- The same unconstrained characterization also packages the global minimizer clause.
  exact
    ((non_euclidean_proximal_gradient_step_iff_mem_effective_domain_and_isMinOn_textbook_model_univ
      (f := f) (g := g) (ω := ω) (xk := xk) (xNext := xNext) (Lk := Lk)
      hω hstep.differentiable_at hxk).mp hstep).2

/-- For a Bregman potential and a differentiable base point in `dom(g) ∩ dom(∂ω)`, a next
iterate is admissible exactly when it lies in `dom(g)` and globally minimizes the textbook
model. -/
theorem non_euclidean_proximal_gradient_step_iff_textbook_model_univ
    {f g ω : E → EReal} {xk xNext : E} {Lk : PosReal}
    (hω : IsBregmanPotentialOn ω (effective_domain g) (1 : ℝ))
    (hfxk : is_differentiable_at f xk)
    (hxk : xk ∈ effective_domain g ∩ subdifferential_domain ω) :
    non_euclidean_proximal_gradient_step f g ω xk Lk xNext ↔
      xNext ∈ effective_domain g ∧
        IsMinOn (non_euclidean_textbook_model f g ω xk Lk) Set.univ xNext := by
  exact
    non_euclidean_proximal_gradient_step_iff_mem_effective_domain_and_isMinOn_textbook_model_univ
      hω hfxk hxk

/-- Under the same Bregman-potential and current-iterate domain hypotheses, the non-Euclidean proximal-gradient method can
equivalently be used through the unconstrained canonical Bregman-form objective:
the next iterate lies in `effective_domain g` and minimizes
`scaled_bregman_objective f g ω xk Lk` on `Set.univ`. -/
theorem
    non_euclidean_proximal_gradient_step_iff_mem_effective_domain_and_isMinOn_scaled_objective_univ
    {f g ω : E → EReal} {xk xNext : E} {Lk : PosReal}
    (hω : IsBregmanPotentialOn ω (effective_domain g) (1 : ℝ))
    (hfxk : is_differentiable_at f xk)
    (hxk : xk ∈ effective_domain g ∩ subdifferential_domain ω) :
    non_euclidean_proximal_gradient_step f g ω xk Lk xNext ↔
      xNext ∈ effective_domain g ∧
        IsMinOn (scaled_bregman_objective f g ω xk Lk) Set.univ xNext := by
  rw [non_euclidean_proximal_gradient_step_iff]
  constructor
  · rintro ⟨_, hxNext, hmin⟩
    -- Convert the source-facing Mirror-C minimizer into the scaled canonical Bregman objective, then
    -- transport that minimizer from `finite_domain ω` to `Set.univ`.
    have hscaled_finite :
        IsMinOn (scaled_bregman_objective f g ω xk Lk) (finite_domain ω) xNext := by
      convert!
        (isMinOn_mirror_c_update_objective_iff_isMinOn_bregman_form
          g ω xk xNext (fderiv ℝ (fun y ↦ (f y).toReal) xk) ((Lk : ℝ)⁻¹) hxNext).mp hmin using 1
    exact
      (isMinOn_scaled_bregman_finiteDomain_iff_mem_effectiveDomain
        f g ω xk xNext Lk hω hxk).mp hscaled_finite
  · rintro ⟨hxNext_eff, hmin⟩
    have hxNext_fin : xNext ∈ finite_domain ω := by
      -- Feasibility for `g` upgrades to feasibility for `ω` via the Bregman-potential owner.
      exact mem_finite_domain_of_mem_effective_domain hω hxNext_eff
    have hscaled_finite :
        IsMinOn (scaled_bregman_objective f g ω xk Lk) (finite_domain ω) xNext := by
      exact
        (isMinOn_scaled_bregman_finiteDomain_iff_mem_effectiveDomain
          f g ω xk xNext Lk hω hxk).mpr ⟨hxNext_eff, hmin⟩
    -- Repackage the finite-domain scaled minimizer back into the Mirror-C owner.
    refine ⟨hfxk, hxNext_fin, ?_⟩
    simpa [scaled_bregman_objective] using
      (isMinOn_mirror_c_update_objective_iff_isMinOn_bregman_form
        g ω xk xNext (fderiv ℝ (fun y ↦ (f y).toReal) xk) ((Lk : ℝ)⁻¹) hxNext_fin).mpr
        hscaled_finite


/-- At a differentiability point of `f`, an admissible step is exactly a minimizer of the
textbook model on the finite domain of `ω` that belongs to that domain. -/
theorem NonEuclideanGradient.step_iff_textbook
    {f g ω : E → EReal} {xk xNext : E} {Lk : PosReal}
    (hfxk : is_differentiable_at f xk) :
    non_euclidean_proximal_gradient_step f g ω xk Lk xNext ↔
      xNext ∈ finite_domain ω ∧
        IsMinOn (non_euclidean_textbook_model f g ω xk Lk) (finite_domain ω) xNext :=
  non_euclidean_proximal_gradient_step_iff_isMinOn_textbook_model hfxk

/-- At a differentiability point of `f`, a candidate in the finite domain of `ω` minimizes
the reciprocal-curvature Mirror-C objective there exactly when it minimizes the textbook model. -/
theorem NonEuclideanGradient.mirrorC_iff_textbook
    (f g ω : E → EReal) (xk xNext : E) (Lk : PosReal)
    (hfxk : is_differentiable_at f xk) (hxNext : xNext ∈ finite_domain ω) :
    IsMinOn (mirror_c_update_objective g ω xk
      (fderiv ℝ (fun y ↦ (f y).toReal) xk) ((Lk : ℝ)⁻¹))
      (finite_domain ω) xNext ↔
      IsMinOn (non_euclidean_textbook_model f g ω xk Lk) (finite_domain ω) xNext :=
  isMinOn_mirror_c_update_iff_isMinOn_textbook_model f g ω xk xNext Lk hfxk hxNext

/-- At a differentiability point of `f`, the step relation is equivalent to membership in
the finite domain of `ω` and minimization of the textbook model on that domain. -/
alias non_euclidean_proximal_gradient_step_iff_isMinOn_non_euclidean_proximal_gradient_model :=
  NonEuclideanGradient.step_iff_textbook

/-- For a candidate in the finite domain of `ω` at a differentiable base point, minimization
of the specialized Mirror-C objective and of the textbook model agree on that domain. -/
alias isMinOn_mirror_c_update_objective_iff_isMinOn_non_euclidean_proximal_gradient_model :=
  NonEuclideanGradient.mirrorC_iff_textbook

end

section

open scoped Gradient

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- At reciprocal curvature, the Mirror-C step objective is the sum of its real linear
functional, the reciprocally scaled penalty, and the potential. The functional uses the
Fréchet derivative of the real part of `f` at `xk`. -/
lemma mirror_c_step_objective_eq_scaled_auxiliary_objective
    (f g ω : E → EReal) (xk : E) (Lk : PosReal) :
    mirror_c_update_objective g ω xk
      (fderiv ℝ (fun y ↦ (f y).toReal) xk) ((Lk : ℝ)⁻¹) =
      fun x ↦
        (((mirror_c_problem_functional ω xk
            (fderiv ℝ (fun y ↦ (f y).toReal) xk) ((1 / Lk : PosReal) : ℝ) x : ℝ) : EReal) +
          ((((1 / Lk : PosReal) : EReal) • g) x)) +
          ω x := by
  -- Expand both owner definitions once and normalize the reciprocal curvature spelling.
  funext x
  have hInv : ((Lk : ℝ)⁻¹) = ((1 / Lk : PosReal) : ℝ) := by
    simpa using (PosReal.coe_inv Lk).symm
  rw [mirror_c_update_objective_apply, Pi.smul_apply, smul_eq_mul, hInv]

variable [FiniteDimensional ℝ E]

/-- A real quadratic upper bound for `f.toReal` lifts to an extended-real upper bound
with base value `f xk` when `f` is differentiable at `xk` and `xNext` lies in the
interior of its effective domain. -/
theorem non_euclidean_upper_model_of_toReal_le
    {f : E → EReal}
    {xk xNext : E} {Lk : PosReal}
    (hfxk : is_differentiable_at f xk)
    (hxNext : xNext ∈ interior (effective_domain f))
    (hdescent :
      (f xNext).toReal ≤
        (f xk).toReal +
          inner ℝ (∇ (fun y ↦ (f y).toReal) xk) (xNext - xk) +
          ((Lk : ℝ) / 2) * ‖xNext - xk‖ ^ (2 : ℕ)) :
    f xNext ≤
      f xk +
        ((inner ℝ (∇ (fun y ↦ (f y).toReal) xk) (xNext - xk) +
          ((Lk : ℝ) / 2) * ‖xNext - xk‖ ^ (2 : ℕ) : ℝ) : EReal) := by
  -- Split on whether `f xNext` is `⊥`; only the finite-value branch needs the real lift.
  by_cases hxNext_bot : f xNext = ⊥
  · simp [hxNext_bot]
  · -- Both endpoint values are finite, so the real descent estimate can be cast back to `EReal`.
    have hxNext_eff : xNext ∈ effective_domain f := interior_subset hxNext
    have hxNext_val : f xNext = (((f xNext).toReal : ℝ) : EReal) := by
      exact (EReal.coe_toReal (mem_effective_domain.mp hxNext_eff).ne hxNext_bot).symm
    have hdescent' :
        (f xNext).toReal ≤
          (f xk).toReal +
            (inner ℝ (∇ (fun y ↦ (f y).toReal) xk) (xNext - xk) +
              ((Lk : ℝ) / 2) * ‖xNext - xk‖ ^ (2 : ℕ)) := by
      -- Normalize the real inequality into the parenthesized form expected by the `EReal` cast.
      simpa [add_assoc] using hdescent
    rw [hxNext_val, differentiable_at_value_eq_coe_toReal hfxk]
    exact_mod_cast hdescent'

variable (f g ω : E → EReal)
variable [IsProperExtendedRealFunction g] [Fact (LowerSemicontinuous g)]
  [Fact (is_convex_function g)] [IsBregmanPotentialOn ω (effective_domain g) (1 : ℝ)]

/-- For a proper, lower semicontinuous, convex penalty and a modulus-one Bregman potential,
the scaled Bregman objective at `xk ∈ dom(g) ∩ dom(∂ω)` has a unique global minimizer in
the effective domain of `g`. -/
lemma existsUnique_scaledBacktrackingAuxiliaryMinimizer_mem_effectiveDomain
    (xk : E) (Lk : PosReal)
    (hxk : xk ∈ effective_domain g ∩ subdifferential_domain ω) :
    ∃! xNext : E,
      IsMinOn (scaled_bregman_objective f g ω xk Lk) Set.univ xNext ∧
        xNext ∈ effective_domain g := by
  -- Build the scaled linearized penalty first, then minimize the composite objective.
  let s : StrongDual ℝ E := ((Lk : ℝ)⁻¹) • fderiv ℝ (fun y ↦ (f y).toReal) xk
  let ψ : E → EReal := fun x ↦ ((s x : ℝ) : EReal) + ((((1 / Lk : PosReal) : EReal) • g) x)
  have hscaled_struct :
      IsProperExtendedRealFunction ((((1 / Lk : PosReal) : EReal) • g)) ∧
        LowerSemicontinuous ((((1 / Lk : PosReal) : EReal) • g)) ∧
        is_convex_function ((((1 / Lk : PosReal) : EReal) • g)) :=
    scaled_backtracking_penalty_proper_closed_convex g Lk
  have hψ_dom_scaled :
      effective_domain ψ = effective_domain ((((1 / Lk : PosReal) : EReal) • g)) := by
    -- The scaled derivative term is finite everywhere, so it leaves the domain unchanged.
    simpa [ψ] using MirrorC.effective_domain_add_toEReal_linear s ((((1 / Lk : PosReal) : EReal) • g))
  have hψ_dom : effective_domain ψ = effective_domain g := by
    rw [hψ_dom_scaled, scaled_backtracking_penalty_effective_domain_eq g Lk]
  have hψ_proper : IsProperExtendedRealFunction ψ := by
    -- Properness survives the finite linear perturbation.
    simpa [ψ] using MirrorC.isProper_add_toEReal_linear s hscaled_struct.1
  have hψ_closed : LowerSemicontinuous ψ := by
    -- Lower semicontinuity survives the same perturbation.
    simpa [ψ] using MirrorC.lowerSemicontinuous_add_toEReal_linear s hscaled_struct.2.1
  have hψ_convex : is_convex_function ψ := by
    -- Convexity also survives finite linear perturbations.
    simpa [ψ] using MirrorC.isConvexFunction_add_toEReal_linear s hscaled_struct.2.2 hscaled_struct.1
  have hωψ : IsBregmanPotentialOn ω (effective_domain ψ) (1 : ℝ) := by
    -- The Bregman-potential owner only depends on the unchanged effective domain.
    simpa [hψ_dom] using
      (inferInstance : IsBregmanPotentialOn ω (effective_domain g) (1 : ℝ))
  let aω : StrongDual ℝ E := InnerProductSpace.toDual ℝ E (-∇ (fun z ↦ (ω z).toReal) xk)
  have haω_apply : ∀ x : E, (aω x : ℝ) = -inner ℝ (∇ (fun z ↦ (ω z).toReal) xk) x := by
    intro x
    simpa [aω, InnerProductSpace.toDual_apply_apply]
  have hψb_proper :
      IsProperExtendedRealFunction (affinePerturbedPenalty ψ ω xk) := by
    -- The normalized affine perturbation preserves properness.
    exact AffinePerturbedPenalty.proper ψ ω xk hψ_proper
  have hψb_closed :
      LowerSemicontinuous (affinePerturbedPenalty ψ ω xk) := by
    have hclosed := MirrorC.lowerSemicontinuous_add_toEReal_linear aω hψ_closed
    have hclosed' : LowerSemicontinuous (fun x ↦ ψ x + ((aω x : ℝ) : EReal)) := by
      simpa [Pi.add_apply, add_comm] using hclosed
    have heq : (fun x ↦ ψ x + ((aω x : ℝ) : EReal)) =
        affinePerturbedPenalty ψ ω xk := by
      funext x
      dsimp only [affinePerturbedPenalty]
      rw [haω_apply]
    rw [← heq]
    exact hclosed'
  have hψb_convex :
      is_convex_function (affinePerturbedPenalty ψ ω xk) := by
    -- The same finite-perturbation route gives convexity.
    have hconvex :=
      MirrorC.isConvexFunction_add_toEReal_linear aω hψ_convex hψ_proper
    have hconvex' : is_convex_function (fun x ↦ ψ x + ((aω x : ℝ) : EReal)) := by
      simpa [Pi.add_apply, add_comm] using hconvex
    simpa [affinePerturbedPenalty, haω_apply, Pi.add_apply] using hconvex'
  have hψb_dom : effective_domain (affinePerturbedPenalty ψ ω xk) = effective_domain ψ := by
    exact AffinePerturbedPenalty.effectiveDomain ψ ω xk
  have hωψb :
      IsBregmanPotentialOn ω (effective_domain (affinePerturbedPenalty ψ ω xk)) (1 : ℝ) := by
    -- The normalized perturbation again leaves the feasible set unchanged.
    simpa [hψb_dom] using hωψ
  rcases existsUnique_composite_minimizer_mem_effectiveDomain
      hωψb hψb_proper hψb_closed hψb_convex with
    ⟨xStar, hxStar, huniqStar⟩
  have hxStar_lin :
      IsMinOn (linearizedSecondProxObjective ψ ω xk) Set.univ xStar := by
    -- Rewrite the composite objective in its linearized form.
    simpa [LinearizedSecondProxObjective.eq_affinePerturbed_add ψ ω xk hωψ]
      using hxStar.1
  have hxStar_eff_g : xStar ∈ effective_domain g := by
    -- The minimizer lies in the unchanged effective domain of the scaled penalty.
    simpa [hψb_dom, hψ_dom] using hxStar.2
  -- The second-prox objective differs from the linearized one only by a constant shift.
  have hscaled_eq :
      ∀ x,
        scaled_bregman_objective f g ω xk Lk x =
          (((1 : ℝ) : EReal) * linearizedSecondProxObjective ψ ω xk x) +
            (((inner ℝ (∇ (fun z ↦ (ω z).toReal) xk) xk - (ω xk).toReal : ℝ)) : EReal) := by
    intro x
    simpa [ψ, scaled_bregman_objective, Pi.smul_apply, smul_eq_mul, add_assoc, add_left_comm,
      add_comm, one_mul] using! SecondProxObjective.eq_linearized_add_const ψ ω xk x
  have hmin_iff (x : E) :
      IsMinOn (scaled_bregman_objective f g ω xk Lk) Set.univ x ↔
        IsMinOn (linearizedSecondProxObjective ψ ω xk) Set.univ x :=
    isMinOn_iff_of_pos_mul_add_constant (by norm_num) hscaled_eq
  refine ⟨xStar, ⟨(hmin_iff xStar).mpr hxStar_lin, hxStar_eff_g⟩, ?_⟩
  · intro y hy
    have hy_lin := (hmin_iff y).mp hy.1
    have hy_comp :
        IsMinOn (fun x ↦ affinePerturbedPenalty ψ ω xk x + ω x) Set.univ y := by
      -- Rewrite the competing minimizer back to the same composite owner.
      simpa [LinearizedSecondProxObjective.eq_affinePerturbed_add ψ ω xk hωψ]
        using hy_lin
    exact huniqStar y ⟨hy_comp, by simpa [hψb_dom, hψ_dom] using hy.2⟩

/-- A global minimizer of the scaled Bregman objective lies in `dom(∂ω)` when the intrinsic
interiors of the effective domains of `g` and `ω` meet. -/
lemma scaledBacktrackingAuxiliaryMinimizer_mem_subdifferentialDomain
    (xk : E) (Lk : PosReal)
    (hxk : xk ∈ effective_domain g ∩ subdifferential_domain ω)
    (hqual : (intrinsicInterior ℝ (effective_domain g) ∩
      intrinsicInterior ℝ (effective_domain ω)).Nonempty)
    {xNext : E} (hmin : IsMinOn (scaled_bregman_objective f g ω xk Lk) Set.univ xNext) :
    xNext ∈ subdifferential_domain ω := by
  let s : StrongDual ℝ E := ((Lk : ℝ)⁻¹) • fderiv ℝ (fun y ↦ (f y).toReal) xk
  let ψ : E → EReal := fun x ↦ ((s x : ℝ) : EReal) + ((((1 / Lk : PosReal) : EReal) • g) x)
  have hscaled_struct :
      IsProperExtendedRealFunction ((((1 / Lk : PosReal) : EReal) • g)) ∧
        LowerSemicontinuous ((((1 / Lk : PosReal) : EReal) • g)) ∧
        is_convex_function ((((1 / Lk : PosReal) : EReal) • g)) :=
    scaled_backtracking_penalty_proper_closed_convex g Lk
  have hψ_dom_scaled :
      effective_domain ψ = effective_domain ((((1 / Lk : PosReal) : EReal) • g)) := by
    simpa [ψ] using MirrorC.effective_domain_add_toEReal_linear s ((((1 / Lk : PosReal) : EReal) • g))
  have hψ_dom : effective_domain ψ = effective_domain g := by
    rw [hψ_dom_scaled, scaled_backtracking_penalty_effective_domain_eq g Lk]
  have hψ_proper : IsProperExtendedRealFunction ψ := by
    simpa [ψ] using MirrorC.isProper_add_toEReal_linear s hscaled_struct.1
  have hψ_convex : is_convex_function ψ := by
    simpa [ψ] using MirrorC.isConvexFunction_add_toEReal_linear s hscaled_struct.2.2 hscaled_struct.1
  have hωψ : IsBregmanPotentialOn ω (effective_domain ψ) (1 : ℝ) := by
    simpa [hψ_dom] using
      (inferInstance : IsBregmanPotentialOn ω (effective_domain g) (1 : ℝ))
  have hqualψ :
      (intrinsicInterior ℝ (effective_domain ψ) ∩
        intrinsicInterior ℝ (effective_domain ω)).Nonempty := by
    simpa [hψ_dom] using hqual
  have hscaled_secondProx :
      secondProxObjective ψ ω xk = scaled_bregman_objective f g ω xk Lk := by
    funext x
    have hInv : ((((Lk : ℝ)⁻¹ : ℝ) : EReal)) = (((1 / Lk : PosReal) : EReal)) := by
      simpa using congrArg (fun t : ℝ ↦ (t : EReal)) (PosReal.coe_inv Lk)
    have hEInv : ((Lk : EReal)⁻¹) = ((((Lk : ℝ)⁻¹ : ℝ) : EReal)) := by
      simpa using (EReal.coe_inv (Lk : ℝ)).symm
    simp [SecondProxObjective.apply, s, ψ, scaled_bregman_objective, Pi.smul_apply,
      smul_eq_mul, EReal.coe_mul, hInv, add_assoc, add_comm]
    rw [← hInv, hEInv]
  have hxNext_secondProx :
      IsMinOn (secondProxObjective ψ ω xk) Set.univ xNext := by
    rw [hscaled_secondProx]
    exact hmin
  exact
    SecondProxObjective.minimizer_mem_subdifferential_domain
      hωψ hψ_proper hψ_convex hxNext_secondProx hqualψ

/-- When the intrinsic interiors of the effective domains of `g` and `ω` meet, the scaled
Bregman objective has a unique global minimizer in `dom(g) ∩ dom(∂ω)`. -/
lemma existsUnique_scaledBacktrackingAuxiliaryMinimizer
    (xk : E) (Lk : PosReal)
    (hxk : xk ∈ effective_domain g ∩ subdifferential_domain ω)
    (hqual : (intrinsicInterior ℝ (effective_domain g) ∩
      intrinsicInterior ℝ (effective_domain ω)).Nonempty) :
    ∃! xNext : E,
      IsMinOn (scaled_bregman_objective f g ω xk Lk) Set.univ xNext ∧
        xNext ∈ effective_domain g ∩ subdifferential_domain ω := by
  rcases existsUnique_scaledBacktrackingAuxiliaryMinimizer_mem_effectiveDomain
      f g ω xk Lk hxk with ⟨xStar, hxStar, huniqStar⟩
  have hxStar_sub : xStar ∈ subdifferential_domain ω :=
    scaledBacktrackingAuxiliaryMinimizer_mem_subdifferentialDomain
      f g ω xk Lk hxk hqual hxStar.1
  refine ⟨xStar, ⟨hxStar.1, hxStar.2, hxStar_sub⟩, ?_⟩
  intro y hy
  exact huniqStar y ⟨hy.1, hy.2.1⟩

/-- If `f` is differentiable at the feasible base point and `g` is proper, lower semicontinuous,
and convex, the non-Euclidean proximal-gradient step for a modulus-one Bregman potential has a
unique next iterate in the effective domain of `g`. -/
theorem existsUnique_non_euclidean_proximal_gradient_step_mem_effectiveDomain
    (xk : E) (Lk : PosReal)
    (hxk : xk ∈ effective_domain g ∩ subdifferential_domain ω)
    (hfxk : is_differentiable_at f xk) :
    ∃! xNext : E,
      non_euclidean_proximal_gradient_step f g ω xk Lk xNext ∧
        xNext ∈ effective_domain g := by
  rcases existsUnique_scaledBacktrackingAuxiliaryMinimizer_mem_effectiveDomain
      f g ω xk Lk hxk with ⟨xStar, hxStar, huniqStar⟩
  refine ⟨xStar, ?_, ?_⟩
  · refine ⟨?_, hxStar.2⟩
    have hstep :
        non_euclidean_proximal_gradient_step f g ω xk Lk xStar ↔
          xStar ∈ effective_domain g ∧
            IsMinOn (scaled_bregman_objective f g ω xk Lk) Set.univ xStar :=
      non_euclidean_proximal_gradient_step_iff_mem_effective_domain_and_isMinOn_scaled_objective_univ
        inferInstance hfxk hxk
    exact hstep.mpr hxStar.symm
  · intro y hy
    apply huniqStar
    refine ⟨?_, hy.2⟩
    have hstep :
        non_euclidean_proximal_gradient_step f g ω xk Lk y ↔
          y ∈ effective_domain g ∧
            IsMinOn (scaled_bregman_objective f g ω xk Lk) Set.univ y :=
      non_euclidean_proximal_gradient_step_iff_mem_effective_domain_and_isMinOn_scaled_objective_univ
        inferInstance hfxk hxk
    exact (hstep.mp hy.1).2

/-- If `f` is differentiable at the feasible base point and the intrinsic interiors of
`dom(g)` and `dom(ω)` meet, the non-Euclidean proximal-gradient step has a unique next iterate
in `dom(g) ∩ dom(∂ω)`. -/
theorem existsUnique_non_euclidean_proximal_gradient_step_mem_domains
    (xk : E) (Lk : PosReal)
    (hxk : xk ∈ effective_domain g ∩ subdifferential_domain ω)
    (hqual : (intrinsicInterior ℝ (effective_domain g) ∩
      intrinsicInterior ℝ (effective_domain ω)).Nonempty)
    (hfxk : is_differentiable_at f xk) :
    ∃! xNext : E,
      non_euclidean_proximal_gradient_step f g ω xk Lk xNext ∧
        xNext ∈ effective_domain g ∩ subdifferential_domain ω := by
  rcases existsUnique_scaledBacktrackingAuxiliaryMinimizer
      f g ω xk Lk hxk hqual with ⟨xStar, hxStar, huniqStar⟩
  refine ⟨xStar, ?_, ?_⟩
  · refine ⟨?_, hxStar.2⟩
    have hstep :
        non_euclidean_proximal_gradient_step f g ω xk Lk xStar ↔
          xStar ∈ effective_domain g ∧
            IsMinOn (scaled_bregman_objective f g ω xk Lk) Set.univ xStar :=
      non_euclidean_proximal_gradient_step_iff_mem_effective_domain_and_isMinOn_scaled_objective_univ
        inferInstance hfxk hxk
    exact hstep.mpr ⟨hxStar.2.1, hxStar.1⟩
  · intro y hy
    apply huniqStar
    refine ⟨?_, hy.2⟩
    have hstep :
        non_euclidean_proximal_gradient_step f g ω xk Lk y ↔
          y ∈ effective_domain g ∧
            IsMinOn (scaled_bregman_objective f g ω xk Lk) Set.univ y :=
      non_euclidean_proximal_gradient_step_iff_mem_effective_domain_and_isMinOn_scaled_objective_univ
        inferInstance hfxk hxk
    exact (hstep.mp hy.1).2

end

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- If the effective domains of `g` and `ω` have intersecting intrinsic interiors, a
non-Euclidean proximal-gradient step from `dom(g) ∩ dom(∂ω)` with a unit Bregman
potential stays in that intersection. -/
theorem non_euclidean_proximal_gradient_step.mem_domains
    {f g ω : E → EReal}
    [hg_proper : IsProperExtendedRealFunction g] [hg_closed : Fact (LowerSemicontinuous g)]
    [hg_convex : Fact (is_convex_function g)]
    (hω : IsBregmanPotentialOn ω (effective_domain g) (1 : ℝ))
    (hqual : (intrinsicInterior ℝ (effective_domain g) ∩
      intrinsicInterior ℝ (effective_domain ω)).Nonempty)
    {xk xNext : E} {Lk : PosReal}
    (hxk : xk ∈ effective_domain g ∩ subdifferential_domain ω)
    (hstep : non_euclidean_proximal_gradient_step f g ω xk Lk xNext) :
    xNext ∈ effective_domain g ∩ subdifferential_domain ω := by
  have hxNext_scaled :
      xNext ∈ effective_domain g ∧
        IsMinOn (scaled_bregman_objective f g ω xk Lk) Set.univ xNext := by
    -- Convert the step owner into the canonical scaled-objective minimizer form.
    exact
      (non_euclidean_proximal_gradient_step_iff_mem_effective_domain_and_isMinOn_scaled_objective_univ
        (f := f) (g := g) (ω := ω) (xk := xk) (xNext := xNext) (Lk := Lk)
        hω hstep.differentiable_at hxk).mp hstep
  have hxNext_sub : xNext ∈ subdifferential_domain ω :=
    @scaledBacktrackingAuxiliaryMinimizer_mem_subdifferentialDomain
      E _ _ _ f g ω hg_proper hg_closed hg_convex hω xk Lk hxk hqual xNext hxNext_scaled.2
  exact ⟨hxNext_scaled.1, hxNext_sub⟩

end
