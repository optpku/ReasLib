/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shu Miao, Zhiyan Wang, Suwan Wu, Changyu Zou, Xinyi Guo, Yunxi Duan, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Topology.Instances.EReal.Function
public import ReasLib.Analysis.Convex.Subgradient
public import ReasLib.Analysis.Convex.Function
public import ReasLib.Analysis.Convex.ExtendedIndicator
public import ReasLib.Analysis.Convex.NormalCone
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Abel
public import Mathlib.Data.EReal.Operations
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Tactic.Ring

/-!
# The algebraic subdifferential

The subdifferential of an extended-real function collects the linear
functionals satisfying the subgradient inequality. Each value is convex
and is empty outside the effective domain. For an indicator function it
is the normal cone. The module gives subgradient inclusions for sums and
for convex combinations of subgradients from branches attaining a pointwise
supremum. It also derives strong monotonicity from quadratic subgradient
lower bounds in normed spaces.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapters 3 and 5.
-/

@[expose] public section

universe u v

section

variable {E : Type u} [AddCommGroup E] [Module ℝ E]

/-- The subdifferential of an extended-real-valued function at a point is the set of
algebraic real-linear functionals that are subgradients there. -/
def subdifferential (f : E → EReal) (x : E) : Set (Module.Dual ℝ E) :=
  is_subgradient_at f x

/-- A subgradient selection on a set assigns to each point of the set an algebraic
real-linear functional belonging to the subdifferential at that point. -/
structure SubgradientSelection (f : E → EReal) (C : Set E) where
  toFun : C → Module.Dual ℝ E
  mem_subdifferential : ∀ x : C, toFun x ∈ subdifferential f x.1

/-- A subgradient selection is evaluated at a feasible point by returning the chosen subgradient. -/
def SubgradientSelection.eval {f : E → EReal} {C : Set E} (s : SubgradientSelection f C)
    (x : C) : Module.Dual ℝ E :=
  s.toFun x

/-- The value of a subgradient selection belongs to the subdifferential at the selected point. -/
theorem SubgradientSelection.eval_mem_subdifferential {f : E → EReal} {C : Set E}
    (s : SubgradientSelection f C) (x : C) :
    s.eval x ∈ subdifferential f x.1 :=
  s.mem_subdifferential x

-- Bind more tightly than addition while leaving the measure binder in integrals available.
notation:100 "∂" f "(" x ")" => subdifferential f x

/-- Membership in the subdifferential means being a subgradient at the given point. -/
@[simp] lemma mem_subdifferential {f : E → EReal} {x : E} {g : Module.Dual ℝ E} :
    g ∈ ∂ f(x) ↔ is_subgradient_at f x g :=
  Iff.rfl

/-- At an effective-domain point of a proper extended-real function, every subgradient of
the lifted real part is a subgradient of the original function. -/
lemma mem_subdifferential_of_mem_subdifferential_toReal_of_isProper
    {ω : E → EReal} (hproper : IsProperExtendedRealFunction ω)
    {y : E} (hy : y ∈ effective_domain ω) {s : Module.Dual ℝ E}
    (hs : s ∈ subdifferential (Function.toEReal (fun z ↦ (ω z).toReal)) y) :
    s ∈ subdifferential ω y := by
  -- Rewrite the lifted certificate into a real inequality, then lift it back through `ω.toReal`.
  change s ∈ subdifferential (fun z ↦ (((ω z).toReal : ℝ) : EReal)) y at hs
  rw [mem_subdifferential, is_subgradient_at_coe_iff] at hs
  rw [mem_subdifferential, is_subgradient_at_iff_forall_mem_effective_domain]
  refine ⟨hy, ?_⟩
  intro z hz
  have hy_top : ω y ≠ ⊤ := ne_of_lt hy
  have hz_top : ω z ≠ ⊤ := ne_of_lt hz
  have hy_bot : ω y ≠ ⊥ := hproper.ne_bot y
  have hz_bot : ω z ≠ ⊥ := hproper.ne_bot z
  have hsz : (ω z).toReal ≥ (ω y).toReal + s (z - y) := hs z
  have hszE :
      (((ω y).toReal + s (z - y) : ℝ) : EReal) ≤ ((((ω z).toReal : ℝ) : EReal) : EReal) := by
    exact EReal.coe_le_coe (by simpa [ge_iff_le] using hsz)
  simpa [EReal.coe_toReal hy_top hy_bot, EReal.coe_toReal hz_top hz_bot,
    EReal.coe_add, ge_iff_le] using hszE

/-- Outside the effective domain, the subdifferential is empty. -/
@[simp] theorem subdifferential_eq_empty_of_not_mem_effective_domain
    {f : E → EReal} {x : E} (hx : x ∉ effective_domain f) :
    ∂ f(x) = ∅ := by
  ext g
  constructor
  · intro hg
    exact (hx hg.1).elim
  · intro hg
    exact False.elim hg

/-- The algebraic subdifferential of the extended indicator of a set equals its normal cone
at every point. -/
theorem subdifferential_extended_indicator_eq_normal_cone (S : Set E) (x : E) :
    subdifferential (extendedIndicator S) x = normal_cone S x := by
  by_cases hx : x ∈ S
  · ext g
    rw [mem_subdifferential, mem_normal_cone S hx]
    constructor
    · intro hg z hz
      have hsub : (g (z - x) : EReal) ≤ 0 := by
        simpa [extendedIndicator, hx, hz] using hg.2 z
      exact_mod_cast hsub
    · intro hg
      refine ⟨by simpa using hx, ?_⟩
      intro z
      by_cases hz : z ∈ S
      · have hsub : (g (z - x) : EReal) ≤ 0 := by
          exact_mod_cast hg z hz
        simpa [extendedIndicator, hx, hz] using hsub
      · simp [extendedIndicator, hx, hz]
  · rw [subdifferential_eq_empty_of_not_mem_effective_domain, normal_cone_eq_empty_of_not_mem S hx]
    simpa using hx

/-- The domain of the algebraic subdifferential is the set of points where the
subdifferential of an extended-real-valued function is nonempty. -/
def subdifferential_domain (f : E → EReal) : Set E :=
  {x | (subdifferential f x).Nonempty}

/-- Membership in `dom(∂ f)` means that the subdifferential at the point is nonempty. -/
@[simp] theorem mem_subdifferential_domain {f : E → EReal} {x : E} :
    x ∈ subdifferential_domain f ↔ (subdifferential f x).Nonempty :=
  Iff.rfl

/-- Every point in the domain of the subdifferential belongs to the effective domain. -/
theorem subdifferential_domain_subset_effective_domain {f : E → EReal} :
    subdifferential_domain f ⊆ effective_domain f := by
  intro x hx
  rw [mem_subdifferential_domain] at hx
  by_contra hx_dom
  simp [subdifferential_eq_empty_of_not_mem_effective_domain hx_dom] at hx

/-- The subdifferential `∂ f(x)` is a convex subset of the ambient dual space. -/
theorem convex_subdifferential (f : E → EReal) (x : E) :
    Convex ℝ (∂ f(x)) := by
  rw [convex_iff_add_mem]
  intro g₁ hg₁ g₂ hg₂ a b ha hb hab
  rw [mem_subdifferential] at hg₁ hg₂ ⊢
  refine ⟨hg₁.1, ?_⟩
  intro y
  let r₁ : ℝ := g₁ (y - x)
  let r₂ : ℝ := g₂ (y - x)
  -- Rewrite the two membership hypotheses into affine lower bounds at the same point `y`.
  have hy₁ : f x + (r₁ : EReal) ≤ f y := by
    simpa [r₁, ge_iff_le] using hg₁.2 y
  have hy₂ : f x + (r₂ : EReal) ≤ f y := by
    simpa [r₂, ge_iff_le] using hg₂.2 y
  -- The dual evaluation of the convex combination is bounded by the larger endpoint evaluation.
  have hcombo : ((a • g₁ + b • g₂) (y - x)) ≤ max r₁ r₂ := by
    simpa [r₁, r₂, smul_eq_mul] using
      (Convex.combo_le_max (g₁ (y - x)) (g₂ (y - x)) ha hb hab)
  -- Compare against the larger of the two known affine lower bounds and conclude by transitivity.
  by_cases hle : r₁ ≤ r₂
  · have hcombo' : ((a • g₁ + b • g₂) (y - x)) ≤ r₂ := by
      simpa [max_eq_right hle] using hcombo
    have hcomboE : (((a • g₁ + b • g₂) (y - x) : ℝ) : EReal) ≤ (r₂ : EReal) :=
      EReal.coe_le_coe hcombo'
    have hsum :
        f x + ((((a • g₁ + b • g₂) (y - x) : ℝ) : EReal)) ≤ f x + (r₂ : EReal) := by
      simpa [add_comm, add_left_comm, add_assoc] using add_le_add_left hcomboE (f x)
    exact hsum.trans hy₂
  · have hle' : r₂ ≤ r₁ := le_of_not_ge hle
    have hcombo' : ((a • g₁ + b • g₂) (y - x)) ≤ r₁ := by
      simpa [max_eq_left hle'] using hcombo
    have hcomboE : (((a • g₁ + b • g₂) (y - x) : ℝ) : EReal) ≤ (r₁ : EReal) :=
      EReal.coe_le_coe hcombo'
    have hsum :
        f x + ((((a • g₁ + b • g₂) (y - x) : ℝ) : EReal)) ≤ f x + (r₁ : EReal) := by
      simpa [add_comm, add_left_comm, add_assoc] using add_le_add_left hcomboE (f x)
    exact hsum.trans hy₁


end

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- At effective-domain points of an extended-real-valued function that excludes bottom on
its effective domain, a subgradient evaluation is bounded by the difference of the real values. -/
lemma subgradient_eval_le_toReal_sub
    (f : E → EReal) (x y : E) (h_ne_bot : ∀ z ∈ effective_domain f, f z ≠ ⊥)
    (hx : x ∈ effective_domain f) (hy : y ∈ effective_domain f)
    {g : Module.Dual ℝ E} (hg : g ∈ ∂f(x)) :
    g (y - x) ≤ (f y).toReal - (f x).toReal := by
  have hfx_ne_bot : f x ≠ ⊥ := h_ne_bot x hx
  have hfy_ne_bot : f y ≠ ⊥ := h_ne_bot y hy
  have hfx_ne_top : f x ≠ ⊤ := ne_of_lt hx
  have hfy_ne_top : f y ≠ ⊤ := ne_of_lt hy
  -- Rewrite owner membership to the domain-restricted subgradient inequality and then convert the
  -- resulting `EReal` inequality to an inequality of real numbers.
  rw [mem_subdifferential, is_subgradient_at_iff_forall_mem_effective_domain] at hg
  have hsub_ereal : f x + (g (y - x) : EReal) ≤ f y := by
    simpa [ge_iff_le] using hg.2 y hy
  have hsub_ereal' := hsub_ereal
  have hfx_eq : f x = (((f x).toReal : ℝ) : EReal) :=
    (EReal.coe_toReal hfx_ne_top hfx_ne_bot).symm
  have hfy_eq : f y = (((f y).toReal : ℝ) : EReal) :=
    (EReal.coe_toReal hfy_ne_top hfy_ne_bot).symm
  rw [hfx_eq, hfy_eq] at hsub_ereal'
  have hsub_real' : (f x).toReal + g (y - x) ≤ (f y).toReal :=
    by
      exact_mod_cast hsub_ereal'
  linarith

/-- The quadratic lower support inequality for an extended-real-valued function pairs every
algebraic subgradient with the displacement and adds a quadratic norm correction. -/
def subgradient_quadratic_lower_bound (f : E → EReal) (σ : ℝ) : Prop :=
  ∀ x : E, ∀ g ∈ ∂ f(x), ∀ y ∈ effective_domain f,
    f y ≥ f x + ((g (y - x) + (σ / 2) * ‖y - x‖ ^ (2 : ℕ) : ℝ) : EReal)

/-- A quadratic lower support bound gives the support inequality at any subgradient and any
effective-domain target point. -/
theorem subgradient_quadratic_lower_bound.apply {f : E → EReal} {σ : ℝ}
    (h : subgradient_quadratic_lower_bound f σ) (x : E) {g : Module.Dual ℝ E}
    (hg : g ∈ ∂f(x)) (y : E) (hy : y ∈ effective_domain f) :
    f y ≥ f x + ((g (y - x) + (σ / 2) * ‖y - x‖ ^ (2 : ℕ) : ℝ) : EReal) :=
  h x g hg y hy

/-- The quadratic lower support predicate is equivalent to its quantified subgradient inequality. -/
@[simp] theorem subgradient_quadratic_lower_bound_iff
    {f : E → EReal} {σ : ℝ} :
    subgradient_quadratic_lower_bound f σ ↔
      ∀ x : E, ∀ g ∈ ∂ f(x), ∀ y ∈ effective_domain f,
        f y ≥ f x + ((g (y - x) + (σ / 2) * ‖y - x‖ ^ (2 : ℕ) : ℝ) : EReal) := by
  rfl

/-- The algebraic subdifferential is strongly monotone with modulus `σ` when the difference
of any two subgradients dominates `σ` times the squared distance in dual pairing. -/
def subdifferential_strong_monotonicity (f : E → EReal) (σ : ℝ) : Prop :=
  ∀ x y : E, ∀ gₓ ∈ ∂ f(x), ∀ gᵧ ∈ ∂ f(y),
    σ * ‖x - y‖ ^ (2 : ℕ) ≤ (gₓ - gᵧ) (x - y)

/-- Strong monotonicity bounds the squared distance between two points by the dual pairing
of the difference of their subgradients with their displacement. -/
theorem subdifferential_strong_monotonicity.apply {f : E → EReal} {σ : ℝ}
    (h : subdifferential_strong_monotonicity f σ) (x y : E)
    {gₓ gᵧ : Module.Dual ℝ E} (hgₓ : gₓ ∈ ∂f(x)) (hgᵧ : gᵧ ∈ ∂f(y)) :
    σ * ‖x - y‖ ^ (2 : ℕ) ≤ (gₓ - gᵧ) (x - y) :=
  h x y gₓ hgₓ gᵧ hgᵧ

/-- The strong monotonicity predicate is equivalent to its quantified dual-pairing inequality. -/
@[simp] theorem subdifferential_strong_monotonicity_iff
    {f : E → EReal} {σ : ℝ} :
    subdifferential_strong_monotonicity f σ ↔
      ∀ x y : E, ∀ gₓ ∈ ∂ f(x), ∀ gᵧ ∈ ∂ f(y),
        σ * ‖x - y‖ ^ (2 : ℕ) ≤ (gₓ - gᵧ) (x - y) := by
  rfl

/-- The quadratic lower support inequality for a function avoiding bottom implies strong
monotonicity of its algebraic subdifferential. -/
lemma subdifferentialStrongMonotonicity_of_subgradientQuadraticLowerBound
    {f : E → EReal} {σ : ℝ} (h_ne_bot : ∀ z, f z ≠ ⊥)
    (hquad : subgradient_quadratic_lower_bound f σ) :
    subdifferential_strong_monotonicity f σ := by
  intro x y gₓ hgₓ gᵧ hgᵧ
  have hx : x ∈ effective_domain f := (mem_subdifferential.mp hgₓ).1
  have hy : y ∈ effective_domain f := (mem_subdifferential.mp hgᵧ).1
  have hxy :
      f y ≥
        f x + ((gₓ (y - x) + (σ / 2) * ‖y - x‖ ^ (2 : ℕ) : ℝ) : EReal) :=
    hquad.apply x hgₓ y hy
  have hyx :
      f x ≥
        f y + ((gᵧ (x - y) + (σ / 2) * ‖x - y‖ ^ (2 : ℕ) : ℝ) : EReal) :=
    hquad.apply y hgᵧ x hx
  have hfx :
      f x = ((((f x).toReal : ℝ)) : EReal) := by
    exact (EReal.coe_toReal (ne_of_lt hx) (h_ne_bot x)).symm
  have hfy :
      f y = ((((f y).toReal : ℝ)) : EReal) := by
    exact (EReal.coe_toReal (ne_of_lt hy) (h_ne_bot y)).symm
  have hxy_real :
      gₓ (y - x) + (σ / 2) * ‖x - y‖ ^ (2 : ℕ) ≤ (f y).toReal - (f x).toReal := by
    rw [ge_iff_le, hfx, hfy] at hxy
    have hxy_real' :
        (f x).toReal + (gₓ (y - x) + (σ / 2) * ‖y - x‖ ^ (2 : ℕ)) ≤ (f y).toReal := by
      exact_mod_cast hxy
    have hxy_real'' :
        gₓ (y - x) + (σ / 2) * ‖y - x‖ ^ (2 : ℕ) ≤ (f y).toReal - (f x).toReal := by
      linarith
    simpa [norm_sub_rev] using hxy_real''
  have hyx_real :
      gᵧ (x - y) + (σ / 2) * ‖x - y‖ ^ (2 : ℕ) ≤ (f x).toReal - (f y).toReal := by
    rw [ge_iff_le, hfx, hfy] at hyx
    have hyx_real' :
        (f y).toReal + (gᵧ (x - y) + (σ / 2) * ‖x - y‖ ^ (2 : ℕ)) ≤ (f x).toReal := by
      exact_mod_cast hyx
    linarith
  -- Rewrite the two support estimates so the common quadratic term can be added.
  have hxy_shift :
      (σ / 2) * ‖x - y‖ ^ (2 : ℕ) ≤ (f y).toReal - (f x).toReal + gₓ (x - y) := by
    have hgₓ_neg : gₓ (y - x) = -gₓ (x - y) := by
      rw [show y - x = -(x - y) by abel, map_neg]
    rw [hgₓ_neg] at hxy_real
    linarith
  have hyx_shift :
      (σ / 2) * ‖x - y‖ ^ (2 : ℕ) ≤ (f x).toReal - (f y).toReal - gᵧ (x - y) := by
    linarith
  -- The function-value differences cancel after adding the two directional estimates.
  have hpairing :
      σ * ‖x - y‖ ^ (2 : ℕ) ≤ gₓ (x - y) - gᵧ (x - y) := by
    linarith
  simpa [sub_eq_add_neg] using hpairing

/-- Strong monotonicity bounds the increase in subgradient evaluation along the direction
from the base point to a line point at a positive parameter. -/
lemma subdifferential_strong_monotonicity.lineSlopeGap
    {f : E → EReal} {σ : ℝ} (hmono : subdifferential_strong_monotonicity f σ)
    {x y : E} {t : ℝ} (ht : 0 < t) {g₀ gₜ : Module.Dual ℝ E}
    (hg₀ : g₀ ∈ ∂f(x)) (hgₜ : gₜ ∈ ∂f(AffineMap.lineMap x y t)) :
    σ * t * ‖y - x‖ ^ (2 : ℕ) ≤ gₜ (y - x) - g₀ (y - x) := by
  have hmono' :=
    hmono.apply (AffineMap.lineMap x y t) x hgₜ hg₀
  have hline_sub :
      AffineMap.lineMap x y t - x = t • (y - x) := by
    -- Rewrite the segment displacement from `x` as the obvious scalar multiple of `y - x`.
    simpa using AffineMap.lineMap_vsub_left x y t
  rw [hline_sub, map_smul, smul_eq_mul, LinearMap.sub_apply, norm_smul, Real.norm_eq_abs,
    abs_of_pos ht] at hmono'
  have hmono'' :
      σ * (t * ‖y - x‖) ^ (2 : ℕ) ≤ t * (gₜ (y - x) - g₀ (y - x)) := by
    simpa [pow_two, sub_eq_add_neg, mul_add, add_comm, add_left_comm, add_assoc, mul_assoc,
      mul_left_comm, mul_comm] using hmono'
  nlinarith

end

section

variable {E : Type u} [AddCommGroup E] [Module ℝ E]

open scoped Pointwise

/-- The sum of the subdifferentials of two extended-real-valued functions is contained in the
subdifferential of their pointwise sum. -/
theorem sum_subdifferential_subset_subdifferential_add
    (f₁ f₂ : E → EReal) (x : E) :
    ∂ f₁(x) + ∂ f₂(x) ⊆ ∂ (f₁ + f₂)(x) := by
  intro g hg
  rw [Set.mem_add] at hg
  rcases hg with ⟨g₁, hg₁, g₂, hg₂, rfl⟩
  rw [mem_subdifferential] at hg₁ hg₂ ⊢
  refine ⟨mem_effective_domain.mpr ?_, ?_⟩
  · simpa [Pi.add_apply] using
      EReal.add_lt_top (mem_effective_domain.mp hg₁.1).ne (mem_effective_domain.mp hg₂.1).ne
  intro y
  have hy₁ : f₁ x + (g₁ (y - x) : EReal) ≤ f₁ y := by
    simpa [ge_iff_le] using hg₁.2 y
  have hy₂ : f₂ x + (g₂ (y - x) : EReal) ≤ f₂ y := by
    simpa [ge_iff_le] using hg₂.2 y
  -- Add the two defining affine lower bounds pointwise.
  have hsum :
      (f₁ x + (g₁ (y - x) : EReal)) + (f₂ x + (g₂ (y - x) : EReal)) ≤
        f₁ y + f₂ y :=
    add_le_add hy₁ hy₂
  simpa [Pi.add_apply, LinearMap.add_apply, EReal.coe_add, add_assoc, add_left_comm, add_comm,
    ge_iff_le] using hsum

end

section

variable {E : Type u} [AddCommGroup E] [Module ℝ E]

/-- The subdifferential of the zero extended-real-valued function is the singleton containing
the zero algebraic linear functional. -/
lemma subdifferential_zero
    (x : E) :
    ∂ (fun _ : E ↦ (0 : EReal))(x) = ({0} : Set (Module.Dual ℝ E)) := by
  ext g
  constructor
  · intro hg
    rw [mem_subdifferential] at hg
    have hnonpos : ∀ z : E, g z ≤ 0 := by
      intro z
      have hz := hg.2 (x + z)
      have hshift : x + z - x = z := by
        abel
      have hz' : ((g z : ℝ) : EReal) ≤ (0 : EReal) := by
        simpa [hshift, ge_iff_le] using hz
      exact EReal.coe_le_coe_iff.mp hz'
    have hnonneg : ∀ z : E, 0 ≤ g z := by
      intro z
      have hzneg : -g z ≤ 0 := by
        simpa using hnonpos (-z)
      exact neg_nonpos.mp hzneg
    -- A linear functional bounded above and below by zero must itself be zero.
    have hgzero : g = 0 := by
      ext z
      exact le_antisymm (hnonpos z) (hnonneg z)
    simp [hgzero]
  · intro hg
    have hgzero : g = 0 := by
      simpa using hg
    subst g
    rw [mem_subdifferential]
    constructor
    · simp [effective_domain]
    · intro y
      simp [ge_iff_le]

end

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- At effective-domain points, the supporting inequality after subtracting a linear functional is
equivalent to the original supporting inequality with the dual vector translated by that
functional. -/
private theorem subgradientInequality_sub_pairing_iff
    (h : E → EReal) (η g : Module.Dual ℝ E) (x y : E)
    (hx : x ∈ effective_domain h) (hy : y ∈ effective_domain h) :
    h y - (η y : EReal) ≥ h x - (η x : EReal) + (g (y - x) : EReal) ↔
      h y ≥ h x + (((g + η) (y - x) : ℝ) : EReal) := by
  by_cases hx_bot : h x = ⊥
  · -- If the base-point value is `⊥`, both lower-support inequalities are automatic.
    simp [hx_bot]
  · have hx_top : h x ≠ ⊤ := lt_top_iff_ne_top.mp hx
    by_cases hy_bot : h y = ⊥
    · -- If the target value is `⊥`, both inequalities fail because the shifted right-hand side is
      have hx_eq : h x = (((h x).toReal : ℝ) : EReal) :=
        (EReal.coe_toReal hx_top hx_bot).symm
      rw [hx_eq]
      simp [hy_bot, sub_eq_add_neg]
    · have hy_top : h y ≠ ⊤ := lt_top_iff_ne_top.mp hy
      have hx_eq : h x = (((h x).toReal : ℝ) : EReal) :=
        (EReal.coe_toReal hx_top hx_bot).symm
      have hy_eq : h y = (((h y).toReal : ℝ) : EReal) :=
        (EReal.coe_toReal hy_top hy_bot).symm
      have hη_sub :
          η (y - x) = η y - η x := by
        simp [sub_eq_add_neg]
      have hsum :
          (g + η) (y - x) = g (y - x) + η y - η x := by
        calc
          (g + η) (y - x) = g (y - x) + η (y - x) := by simp
          _ = g (y - x) + η y - η x := by
            rw [hη_sub]
            ring
      have hreal :
          (h y).toReal - η y ≥ (h x).toReal - η x + g (y - x) ↔
            (h y).toReal ≥ (h x).toReal + (g + η) (y - x) := by
        constructor
        · intro hineq
          rw [hsum]
          linarith
        · intro hineq
          rw [hsum] at hineq
          linarith
      rw [hx_eq, hy_eq]
      exact_mod_cast hreal

/-- A functional is a subgradient after subtracting a linear functional exactly when their sum is
a subgradient of the original function. -/
theorem mem_subdifferential_sub_pairing_iff
    (h : E → EReal) (η g : Module.Dual ℝ E) (x : E) :
    g ∈ ∂ (fun z ↦ h z - (η z : EReal))(x) ↔ g + η ∈ ∂ h(x) := by
  rw [mem_subdifferential, mem_subdifferential]
  rw [is_subgradient_at_iff_forall_mem_effective_domain,
    is_subgradient_at_iff_forall_mem_effective_domain]
  constructor
  · rintro ⟨hx, hg⟩
    refine ⟨?_, ?_⟩
    · -- The finite linear shift leaves the effective domain unchanged.
      simpa [effectiveDomain_sub_pairing_eq h η] using hx
    · intro y hy
      have hy_shift :
          y ∈ effective_domain (fun z ↦ h z - (η z : EReal)) := by
        simpa [effectiveDomain_sub_pairing_eq h η] using hy
      exact
        (subgradientInequality_sub_pairing_iff
          h η g x y
          (by simpa [effectiveDomain_sub_pairing_eq h η] using hx)
          hy).1
          (hg y hy_shift)
  · rintro ⟨hx, hg⟩
    refine ⟨?_, ?_⟩
    · -- The same effective-domain identification closes the reverse implication.
      simpa [effectiveDomain_sub_pairing_eq h η] using hx
    · intro y hy
      have hy_unshifted : y ∈ effective_domain h := by
        simpa [effectiveDomain_sub_pairing_eq h η] using hy
      exact
        (subgradientInequality_sub_pairing_iff h η g x y hx hy_unshifted).2
          (hg y hy_unshifted)

end

section

variable {E : Type u} {ι : Type v} [AddCommGroup E] [Module ℝ E]

/-- A subgradient of a branch agreeing with an ambient function at a point places that point in
the effective domain of the ambient function. -/
lemma activeIndex_memEffectiveDomain_of_subgradient
    (F : E → EReal) (f : ι → E → EReal) (x : E)
    (i : {i : ι // F x = f i x}) (g : Module.Dual ℝ E)
    (hg : g ∈ ∂(f i)(x)) :
    x ∈ effective_domain F := by
  -- Rewrite branch membership to the primitive predicate so the domain witness is explicit.
  rw [mem_subdifferential] at hg
  -- Transport finiteness at `x` from the active branch value to the ambient function value.
  simpa [mem_effective_domain, i.2] using hg.1

/-- A subgradient of a branch bounded above by an ambient function is a subgradient of the
ambient function at every point where their values agree. -/
lemma activeBranchSubgradient_mem_subdifferential
    (F : E → EReal) (f : ι → E → EReal) (x : E)
    (hupper : ∀ y : E, ∀ i : ι, f i y ≤ F y)
    (i : {i : ι // F x = f i x}) (g : Module.Dual ℝ E)
    (hg : g ∈ ∂(f i)(x)) :
    g ∈ ∂ F(x) := by
  -- Route correction: prove ambient membership directly in the owner API by transporting the
  -- active equality at `x` and composing the branch subgradient inequality with `hupper`.
  rw [mem_subdifferential] at hg ⊢
  refine ⟨activeIndex_memEffectiveDomain_of_subgradient F f x i g hg, ?_⟩
  intro y
  -- First normalize the branch subgradient inequality into `≤` form.
  have hbranch : f i x + (g (y - x) : EReal) ≤ f i y := by
    simpa [ge_iff_le] using hg.2 y
  -- Then rewrite the active value at `x` and compare the branch value against the ambient bound.
  have hambient : F x + (g (y - x) : EReal) ≤ F y := by
    have hbranchToAmbient : f i x + (g (y - x) : EReal) ≤ F y :=
      hbranch.trans (hupper y i)
    simpa [i.2] using hbranchToAmbient
  simpa [ge_iff_le] using hambient

/-- The union of the subdifferentials of branches active at a point is contained in the
subdifferential of any pointwise upper bound agreeing with those branches there. -/
lemma iUnion_activeBranchSubdifferential_subset_subdifferential
    (F : E → EReal) (f : ι → E → EReal) (x : E)
    (hupper : ∀ y : E, ∀ i : ι, f i y ≤ F y) :
    (⋃ i : {i : ι // F x = f i x}, ∂(f i)(x)) ⊆ ∂ F(x) := by
  -- Upgrade the pointwise active-branch inclusion to the indexed union with `Set.iUnion_subset`.
  refine Set.iUnion_subset fun i ↦ ?_
  intro g hg
  exact activeBranchSubgradient_mem_subdifferential F f x hupper i g hg

/-- If every branch lies below an ambient function, the convex hull of the subdifferentials
of the branches agreeing with it at a point is contained in its subdifferential there. -/
theorem convexHull_iUnion_active_subdifferential_subset_subdifferential_iSup
    (F : E → EReal) (f : ι → E → EReal) (x : E)
    (hupper : ∀ y : E, ∀ i : ι, f i y ≤ F y) :
    convexHull ℝ (⋃ i : {i : ι // F x = f i x}, ∂(f i)(x)) ⊆ ∂ F(x) := by
  -- First show that every active-branch subgradient already lies in the ambient subdifferential.
  have hsubset :
      (⋃ i : {i : ι // F x = f i x}, ∂(f i)(x)) ⊆ ∂ F(x) :=
    iUnion_activeBranchSubdifferential_subset_subdifferential F f x hupper
  -- Then use convexity of `∂ F(x)` to absorb the convex hull of that active union.
  exact convexHull_min hsubset (convex_subdifferential F x)

end

section

variable {E : Type u} [AddCommGroup E] [Module ℝ E]

/-- An extended-real-valued function is convex if its effective domain is convex and it admits
an algebraic subgradient at every point of that domain. -/
theorem is_convex_function_of_subdifferentiable_on_convex_effective_domain
    {f : E → EReal} (hdom : Convex ℝ (effective_domain f))
    (hsub : effective_domain f ⊆ subdifferential_domain f) :
    is_convex_function f := by
  rw [is_convex_function_iff_convex_real_epigraph, convex_iff_add_mem]
  rintro ⟨x, rx⟩ hx ⟨y, ry⟩ hy a b ha hb hab
  change f x ≤ (rx : EReal) at hx
  change f y ≤ (ry : EReal) at hy
  change f (a • x + b • y) ≤ ((a * rx + b * ry : ℝ) : EReal)
  have hx_dom : x ∈ effective_domain f := by
    exact mem_effective_domain.mpr (lt_of_le_of_lt hx (EReal.coe_lt_top rx))
  have hy_dom : y ∈ effective_domain f := by
    exact mem_effective_domain.mpr (lt_of_le_of_lt hy (EReal.coe_lt_top ry))
  let z := a • x + b • y
  have hz : z ∈ effective_domain f := by
    exact hdom hx_dom hy_dom ha hb hab
  rcases mem_subdifferential_domain.mp (hsub hz) with ⟨g, hg⟩
  by_cases hfz_bot : f z = ⊥
  · simp [z, hfz_bot]
  · have hgx : f x ≥ f z + (g (x - z) : EReal) := hg.2 x
    have hgy : f y ≥ f z + (g (y - z) : EReal) := hg.2 y
    have hfx_top : f x ≠ ⊤ := (mem_effective_domain.mp hx_dom).ne
    have hfy_top : f y ≠ ⊤ := (mem_effective_domain.mp hy_dom).ne
    have hfz_top : f z ≠ ⊤ := (mem_effective_domain.mp hz).ne
    have hfx_bot : f x ≠ ⊥ := by
      intro hfx_bot
      have hgxz_ne_bot : (g (x - z) : EReal) ≠ ⊥ := EReal.coe_ne_bot _
      have hsum_ne_bot : f z + (g (x - z) : EReal) ≠ ⊥ := by
        rw [EReal.add_ne_bot_iff]
        exact ⟨hfz_bot, hgxz_ne_bot⟩
      have hsum_le_bot : f z + (g (x - z) : EReal) ≤ ⊥ := by
        simpa [hfx_bot] using hgx
      exact hsum_ne_bot (le_bot_iff.mp hsum_le_bot)
    have hfy_bot : f y ≠ ⊥ := by
      intro hfy_bot
      have hgyz_ne_bot : (g (y - z) : EReal) ≠ ⊥ := EReal.coe_ne_bot _
      have hsum_ne_bot : f z + (g (y - z) : EReal) ≠ ⊥ := by
        rw [EReal.add_ne_bot_iff]
        exact ⟨hfz_bot, hgyz_ne_bot⟩
      have hsum_le_bot : f z + (g (y - z) : EReal) ≤ ⊥ := by
        simpa [hfy_bot] using hgy
      exact hsum_ne_bot (le_bot_iff.mp hsum_le_bot)
    have hgx_real : (f z).toReal + g (x - z) ≤ (f x).toReal := by
      exact EReal.coe_le_coe_iff.mp <| by
        simpa [ge_iff_le, EReal.coe_add, EReal.coe_toReal hfx_top hfx_bot,
          EReal.coe_toReal hfz_top hfz_bot] using hgx
    have hgy_real : (f z).toReal + g (y - z) ≤ (f y).toReal := by
      exact EReal.coe_le_coe_iff.mp <| by
        simpa [ge_iff_le, EReal.coe_add, EReal.coe_toReal hfy_top hfy_bot,
          EReal.coe_toReal hfz_top hfz_bot] using hgy
    have hx_height : (f x).toReal ≤ rx := by
      exact EReal.coe_le_coe_iff.mp <| by
        simpa [EReal.coe_toReal hfx_top hfx_bot] using hx
    have hy_height : (f y).toReal ≤ ry := by
      exact EReal.coe_le_coe_iff.mp <| by
        simpa [EReal.coe_toReal hfy_top hfy_bot] using hy
    have hcancel : a * g (x - z) + b * g (y - z) = 0 := by
      have hvec : a • (x - z) + b • (y - z) = (0 : E) := by
        calc
          a • (x - z) + b • (y - z)
              = a • x + b • y - (a • z + b • z) := by
                  rw [smul_sub, smul_sub]
                  abel
          _ = a • x + b • y - ((a + b) • z) := by
                rw [← add_smul]
          _ = a • x + b • y - z := by simp [hab]
          _ = 0 := by simp [z]
      have hlin := congrArg g hvec
      simpa using hlin
    have hgx_weighted :
        a * ((f z).toReal + g (x - z)) ≤ a * (f x).toReal :=
      mul_le_mul_of_nonneg_left hgx_real ha
    have hgy_weighted :
        b * ((f z).toReal + g (y - z)) ≤ b * (f y).toReal :=
      mul_le_mul_of_nonneg_left hgy_real hb
    have hmain : (f z).toReal ≤ a * (f x).toReal + b * (f y).toReal := by
      calc
        (f z).toReal =
            (a + b) * (f z).toReal + (a * g (x - z) + b * g (y - z)) := by
              rw [hab, hcancel]
              ring
        _ = a * ((f z).toReal + g (x - z)) +
              b * ((f z).toReal + g (y - z)) := by ring
        _ ≤ a * (f x).toReal + b * (f y).toReal :=
          add_le_add hgx_weighted hgy_weighted
    have hx_height_weighted : a * (f x).toReal ≤ a * rx :=
      mul_le_mul_of_nonneg_left hx_height ha
    have hy_height_weighted : b * (f y).toReal ≤ b * ry :=
      mul_le_mul_of_nonneg_left hy_height hb
    have hheight : (f z).toReal ≤ a * rx + b * ry := by
      linarith
    have hmain_ereal : f z ≤ ((a * rx + b * ry : ℝ) : EReal) := by
      rw [← EReal.coe_toReal hfz_top hfz_bot]
      exact_mod_cast hheight
    simpa [z] using hmain_ereal

end
