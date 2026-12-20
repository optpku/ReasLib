/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.EffectiveDomain
public import ReasLib.Analysis.Convex.Subdifferential
public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Data.EReal.Operations

/-!
# Strong convexity of extended-real functions

`is_strongly_convex_function` requires a positive modulus, excludes the value
`-∞`, and imposes a quadratic Jensen inequality on the effective domain.
The module relates this condition to ordinary `StrongConvexOn` for the
real-valued restriction and proves that reducing the positive modulus or
adding a convex function preserves strong convexity.

An algebraic subgradient at a domain point gives a quadratic lower support
estimate. In finite dimensions the existence of such a subgradient implies
that every real sublevel set is bounded.

## References

* Amir Beck, *First-Order Methods in Optimization*, Chapter 5.
-/

@[expose] public section

universe u

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- An extended-real-valued function is strongly convex with modulus `σ` if it avoids `⊥`,
satisfies the quadratic segment inequality on its effective domain, and `σ` is positive. -/
class is_strongly_convex_function (f : E → EReal) (σ : ℝ) : Prop where
  /-- A strongly convex extended-real-valued function never takes the value `-∞`. -/
  ne_bot : ∀ x, f x ≠ ⊥
  /-- The defining quadratic Jensen inequality holds along every segment in the effective domain. -/
  segment_ineq :
    ∀ ⦃x⦄, x ∈ effective_domain f → ∀ ⦃y⦄, y ∈ effective_domain f → ∀ ⦃t : ℝ⦄,
      t ∈ Set.Icc (0 : ℝ) 1 →
        f (t • x + (1 - t) • y) ≤
          (t : EReal) * f x + ((1 - t : ℝ) : EReal) * f y -
            (((σ / 2) * t * (1 - t) * ‖x - y‖ ^ (2 : ℕ) : ℝ) : EReal)
  /-- The strong-convexity modulus is strictly positive. -/
  sigma_pos : 0 < σ

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- On the effective domain, the weighted extended-real value is the coercion of the corresponding
weighted real combination of `toReal` values when the function avoids `⊥`. -/
private theorem weightedValue_eq_coe_toRealCombo
    {f : E → EReal} {x y : E} (hx : x ∈ effective_domain f) (hy : y ∈ effective_domain f)
    (h_ne_bot : ∀ z, f z ≠ ⊥) {t : ℝ} :
    (t : EReal) * f x + ((1 - t : ℝ) : EReal) * f y =
      ((t * (f x).toReal + (1 - t) * (f y).toReal : ℝ) : EReal) := by
  have hx_top : f x ≠ ⊤ := ne_of_lt (mem_effective_domain.mp hx)
  have hy_top : f y ≠ ⊤ := ne_of_lt (mem_effective_domain.mp hy)
  -- Replace the finite `EReal` values by their `toReal` coercions, then combine the arithmetic.
  calc
    (t : EReal) * f x + ((1 - t : ℝ) : EReal) * f y =
        (t : EReal) * (((f x).toReal : ℝ) : EReal) +
          ((1 - t : ℝ) : EReal) * (((f y).toReal : ℝ) : EReal) := by
      rw [EReal.coe_toReal hx_top (h_ne_bot x), EReal.coe_toReal hy_top (h_ne_bot y)]
    _ = (((t * (f x).toReal : ℝ) : EReal) +
          (((1 - t) * (f y).toReal : ℝ) : EReal)) := by
      rw [EReal.coe_mul, EReal.coe_mul]
    _ = ((t * (f x).toReal + (1 - t) * (f y).toReal : ℝ) : EReal) := by
      rw [← EReal.coe_add]

omit [NormedSpace ℝ E] in
/-- The strong-convexity right-hand side in `EReal` is the coercion of the corresponding real
expression on the effective domain when the function avoids `⊥`. -/
private theorem strongConvexSegmentRhs_coe
    {f : E → EReal} {σ : ℝ} {x y : E} (h_ne_bot : ∀ z, f z ≠ ⊥)
    (hx : x ∈ effective_domain f) (hy : y ∈ effective_domain f) {t : ℝ} :
    (t : EReal) * f x + ((1 - t : ℝ) : EReal) * f y -
        (((σ / 2) * t * (1 - t) * ‖x - y‖ ^ (2 : ℕ) : ℝ) : EReal) =
      ((t * (f x).toReal + (1 - t) * (f y).toReal -
        ((σ / 2) * t * (1 - t) * ‖x - y‖ ^ (2 : ℕ) : ℝ) : ℝ) : EReal) := by
  -- Normalize the weighted values first, then absorb the penalty term into a single real coercion.
  calc
    (t : EReal) * f x + ((1 - t : ℝ) : EReal) * f y -
        (((σ / 2) * t * (1 - t) * ‖x - y‖ ^ (2 : ℕ) : ℝ) : EReal) =
      ((t * (f x).toReal + (1 - t) * (f y).toReal : ℝ) : EReal) -
        (((σ / 2) * t * (1 - t) * ‖x - y‖ ^ (2 : ℕ) : ℝ) : EReal) := by
      rw [weightedValue_eq_coe_toRealCombo hx hy h_ne_bot]
    _ = ((t * (f x).toReal + (1 - t) * (f y).toReal -
        ((σ / 2) * t * (1 - t) * ‖x - y‖ ^ (2 : ℕ) : ℝ) : ℝ) : EReal) := by
      rw [EReal.coe_sub]

/-- A segment between effective-domain points remains in the effective domain under the
strongly-convex segment inequality. -/
private theorem segment_mem_effectiveDomain_of_isStronglyConvex
    {f : E → EReal} {σ : ℝ} (hf : is_strongly_convex_function f σ)
    {x y : E} (hx : x ∈ effective_domain f) (hy : y ∈ effective_domain f)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    t • x + (1 - t) • y ∈ effective_domain f := by
  have hseg :
      f (t • x + (1 - t) • y) ≤
        (t : EReal) * f x + ((1 - t : ℝ) : EReal) * f y -
          (((σ / 2) * t * (1 - t) * ‖x - y‖ ^ (2 : ℕ) : ℝ) : EReal) :=
    hf.segment_ineq hx hy ht
  have hweighted_top :
      (t : EReal) * f x + ((1 - t : ℝ) : EReal) * f y -
        (((σ / 2) * t * (1 - t) * ‖x - y‖ ^ (2 : ℕ) : ℝ) : EReal) < ⊤ := by
    rw [strongConvexSegmentRhs_coe (f := f) (σ := σ) hf.ne_bot hx hy]
    exact EReal.coe_lt_top _
  -- The right-hand side is finite, so the segment value is finite as well.
  exact mem_effective_domain.mpr (lt_of_le_of_lt hseg hweighted_top)

/-- The extended-real segment inequality projects to the real strong-convexity inequality on the
effective domain. -/
private theorem toReal_segmentIneq_of_isStronglyConvex
    {f : E → EReal} {σ : ℝ} (hf : is_strongly_convex_function f σ)
    {x y : E} (hx : x ∈ effective_domain f) (hy : y ∈ effective_domain f)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (f (t • x + (1 - t) • y)).toReal ≤
      t * (f x).toReal + (1 - t) * (f y).toReal -
        ((σ / 2) * t * (1 - t) * ‖x - y‖ ^ (2 : ℕ) : ℝ) := by
  have hseg :
      f (t • x + (1 - t) • y) ≤
        (t : EReal) * f x + ((1 - t : ℝ) : EReal) * f y -
          (((σ / 2) * t * (1 - t) * ‖x - y‖ ^ (2 : ℕ) : ℝ) : EReal) :=
    hf.segment_ineq hx hy ht
  have hweighted_ne_top :
      (t : EReal) * f x + ((1 - t : ℝ) : EReal) * f y -
        (((σ / 2) * t * (1 - t) * ‖x - y‖ ^ (2 : ℕ) : ℝ) : EReal) ≠ ⊤ := by
    rw [strongConvexSegmentRhs_coe (f := f) (σ := σ) hf.ne_bot hx hy]
    exact (EReal.coe_lt_top _).ne
  have hweighted_toReal :
      ((t : EReal) * f x + ((1 - t : ℝ) : EReal) * f y -
          (((σ / 2) * t * (1 - t) * ‖x - y‖ ^ (2 : ℕ) : ℝ) : EReal)).toReal =
        t * (f x).toReal + (1 - t) * (f y).toReal -
          ((σ / 2) * t * (1 - t) * ‖x - y‖ ^ (2 : ℕ) : ℝ) := by
    simpa using! congrArg EReal.toReal
      (strongConvexSegmentRhs_coe (f := f) (σ := σ) hf.ne_bot hx hy (t := t))
  -- Convert the finite `EReal` inequality to the real-valued strong-convexity inequality.
  have htoReal :=
    EReal.toReal_le_toReal hseg (hf.ne_bot _) hweighted_ne_top
  rw [hweighted_toReal] at htoReal
  simpa [mul_assoc, mul_left_comm, mul_comm] using htoReal

/-- Strong convexity of the real-valued restriction reconstructs the corresponding
extended-real segment inequality. -/
private theorem segmentIneq_of_strongConvexOn_toReal
    {f : E → EReal} {σ : ℝ}
    (h_ne_bot : ∀ z, f z ≠ ⊥)
    (hsc : StrongConvexOn (effective_domain f) σ (fun z ↦ (f z).toReal))
    {x y : E} (hx : x ∈ effective_domain f) (hy : y ∈ effective_domain f)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    f (t • x + (1 - t) • y) ≤
      (t : EReal) * f x + ((1 - t : ℝ) : EReal) * f y -
        (((σ / 2) * t * (1 - t) * ‖x - y‖ ^ (2 : ℕ) : ℝ) : EReal) := by
  change
    UniformConvexOn (effective_domain f) (fun r ↦ σ / (2 : ℝ) * r ^ 2)
      (fun z ↦ (f z).toReal) at hsc
  have hsum : t + (1 - t) = 1 := by
    linarith
  have hz : t • x + (1 - t) • y ∈ effective_domain f :=
    hsc.1 hx hy ht.1 (sub_nonneg.mpr ht.2) hsum
  have htoReal :
      (f (t • x + (1 - t) • y)).toReal ≤
        t * (f x).toReal + (1 - t) * (f y).toReal -
          ((σ / 2) * t * (1 - t) * ‖x - y‖ ^ (2 : ℕ) : ℝ) := by
    -- Rewrite the owner inequality into the source segment form with the same coefficient `t`.
    simpa [smul_eq_mul, mul_assoc, mul_left_comm, mul_comm] using
      hsc.2 hx hy ht.1 (sub_nonneg.mpr ht.2) hsum
  -- Convert the real-valued segment inequality back into the original `EReal` inequality.
  calc
    f (t • x + (1 - t) • y) =
        (((f (t • x + (1 - t) • y)).toReal : ℝ) : EReal) := by
      symm
      exact EReal.coe_toReal (ne_of_lt (mem_effective_domain.mp hz))
        (h_ne_bot _)
    _ ≤ ((t * (f x).toReal + (1 - t) * (f y).toReal -
        ((σ / 2) * t * (1 - t) * ‖x - y‖ ^ (2 : ℕ) : ℝ) : ℝ) : EReal) :=
      EReal.coe_le_coe htoReal
    _ = (t : EReal) * f x + ((1 - t : ℝ) : EReal) * f y -
        (((σ / 2) * t * (1 - t) * ‖x - y‖ ^ (2 : ℕ) : ℝ) : EReal) := by
      symm
      exact strongConvexSegmentRhs_coe (f := f) (σ := σ) h_ne_bot hx hy

/-- The extended-real strong-convexity predicate is equivalent to strong convexity of the
`toReal` restriction on the effective domain, together with positivity of the modulus and the
global condition that the function avoids `⊥`. -/
theorem is_strongly_convex_function_iff_strongConvexOn_toReal
    {f : E → EReal} {σ : ℝ} :
    is_strongly_convex_function f σ ↔
      0 < σ ∧
        (∀ x, f x ≠ ⊥) ∧
        StrongConvexOn (effective_domain f) σ (fun x ↦ (f x).toReal) := by
  constructor
  · intro hf
    refine ⟨hf.sigma_pos, hf.ne_bot, ?_⟩
    change
      UniformConvexOn (effective_domain f) (fun r ↦ σ / (2 : ℝ) * r ^ 2)
        (fun x ↦ (f x).toReal)
    refine ⟨?_, ?_⟩
    · intro x hx y hy a b ha hb hab
      have hab' : 1 - a = b := by
        linarith
      have ht : a ∈ Set.Icc (0 : ℝ) 1 := by
        refine ⟨ha, ?_⟩
        linarith
      -- The segment inequality forces the effective domain to be convex.
      simpa [hab'] using
        segment_mem_effectiveDomain_of_isStronglyConvex (hf := hf) hx hy ht
    · intro x hx y hy a b ha hb hab
      have hab' : 1 - a = b := by
        linarith
      have ht : a ∈ Set.Icc (0 : ℝ) 1 := by
        refine ⟨ha, ?_⟩
        linarith
      -- Apply the projected segment inequality with `t = a` and `b = 1 - a`.
      simpa [smul_eq_mul, hab', mul_assoc, mul_left_comm, mul_comm] using
        toReal_segmentIneq_of_isStronglyConvex (hf := hf) hx hy ht
  · rintro ⟨hσ, h_ne_bot, hsc⟩
    refine ⟨?_, ?_, ?_⟩
    · exact h_ne_bot
    · intro x hx y hy t ht
      exact segmentIneq_of_strongConvexOn_toReal h_ne_bot hsc hx hy ht
    · exact hσ

/-- The real-valued restriction of a strongly convex extended-real-valued function to its
effective domain is strongly convex with the same modulus. -/
theorem strongConvexOn_toReal_of_is_strongly_convex_function
    {f : E → EReal} {σ : ℝ} (hf : is_strongly_convex_function f σ) :
    StrongConvexOn (effective_domain f) σ (fun x ↦ (f x).toReal) :=
  (is_strongly_convex_function_iff_strongConvexOn_toReal.mp hf).2.2

/-- A strongly convex extended-real-valued function is convex on its effective domain. -/
theorem isConvexFunction_of_isStronglyConvex
    {f : E → EReal} {σ : ℝ} (hf : is_strongly_convex_function f σ) :
    is_convex_function f := by
  refine (is_convex_function_iff_convexOn_toReal (f := f) (fun x _ ↦ hf.ne_bot x)).2 ?_
  have hstrict :
      StrictConvexOn ℝ (effective_domain f) (fun x ↦ (f x).toReal) :=
    (strongConvexOn_toReal_of_is_strongly_convex_function hf).strictConvexOn hf.sigma_pos
  exact hstrict.convexOn


/-- If an extended-real-valued function is strongly convex with a positive modulus, then it is
strongly convex with every smaller positive modulus. -/
theorem is_strongly_convex_function.mono
    {f : E → EReal} {σ₁ σ₂ : ℝ} (hf : is_strongly_convex_function f σ₁)
    (hσ₂ : 0 < σ₂) (hσ₂σ₁ : σ₂ < σ₁) :
    is_strongly_convex_function f σ₂ := by
  rcases is_strongly_convex_function_iff_strongConvexOn_toReal.mp hf with
    ⟨_, hf_ne_bot, hf_strong⟩
  exact
    is_strongly_convex_function_iff_strongConvexOn_toReal.mpr
      ⟨hσ₂, hf_ne_bot, hf_strong.mono hσ₂σ₁.le⟩

/-- A strongly convex extended-real-valued function has convex effective domain. -/
theorem is_strongly_convex_function.convex_effective_domain
    {f : E → EReal} {σ : ℝ} (hf : is_strongly_convex_function f σ) :
    Convex ℝ (effective_domain f) :=
  (strongConvexOn_toReal_of_is_strongly_convex_function hf).1

/-- Adding an extended-real-valued function that avoids bottom and whose real-valued restriction
is convex on its effective domain preserves the strong-convexity modulus. -/
theorem is_strongly_convex_function_add_of_convexOn_toReal
    {f g : E → EReal} {σ : ℝ} (hf : is_strongly_convex_function f σ)
    (hg_ne_bot : ∀ x, g x ≠ ⊥)
    (hg : ConvexOn ℝ (effective_domain g) (fun x ↦ (g x).toReal)) :
    is_strongly_convex_function (fun x ↦ f x + g x) σ := by
  let s : Set E := effective_domain (fun z ↦ f z + g z)
  have hdom_eq : s = effective_domain f ∩ effective_domain g := by
    simpa [s] using effective_domain_add_eq_inter hf.ne_bot hg_ne_bot
  refine is_strongly_convex_function_iff_strongConvexOn_toReal.mpr ?_
  refine ⟨hf.sigma_pos, ?_, ?_⟩
  · intro x
    -- The sum never takes the value `⊥` because neither summand does.
    exact EReal.add_ne_bot_iff.mpr ⟨hf.ne_bot x, hg_ne_bot x⟩
  · change StrongConvexOn s σ (fun x ↦ (f x + g x).toReal)
    change UniformConvexOn s (fun r ↦ σ / (2 : ℝ) * r ^ 2) (fun x ↦ (f x + g x).toReal)
    refine ⟨?_, ?_⟩
    · -- The common effective domain is the intersection of the two convex effective domains.
      rw [hdom_eq]
      exact (is_strongly_convex_function_iff_strongConvexOn_toReal.mp hf).2.2.1.inter hg.1
    · intro x hx y hy a b ha hb hab
      let z : E := a • x + b • y
      have hx_fg : x ∈ effective_domain f ∩ effective_domain g := by
        simpa [hdom_eq, s] using hx
      have hy_fg : y ∈ effective_domain f ∩ effective_domain g := by
        simpa [hdom_eq, s] using hy
      rcases hx_fg with ⟨hx_f, hx_g⟩
      rcases hy_fg with ⟨hy_f, hy_g⟩
      have hstrong_f := (is_strongly_convex_function_iff_strongConvexOn_toReal.mp hf).2.2
      have hz_f : z ∈ effective_domain f := by
        exact (is_strongly_convex_function_iff_strongConvexOn_toReal.mp hf).2.2.1 hx_f hy_f ha hb hab
      have hz_g : z ∈ effective_domain g := by
        exact hg.1 hx_g hy_g ha hb hab
      have hz_sum : z ∈ s := by
        simpa [hdom_eq, s, z] using And.intro hz_f hz_g
      have hf_real :
          (f z).toReal ≤
            a * (f x).toReal + b * (f y).toReal -
              ((σ / 2) * a * b * ‖x - y‖ ^ (2 : ℕ) : ℝ) := by
        -- Reuse the real-valued owner exposed by `hf` on `effective_domain f`.
        simpa [StrongConvexOn, smul_eq_mul, mul_assoc, mul_left_comm, mul_comm, z] using
          hstrong_f.2 hx_f hy_f ha hb hab
      have hg_real :
          (g z).toReal ≤ a * (g x).toReal + b * (g y).toReal := by
        exact hg.2 hx_g hy_g ha hb hab
      have hz_toReal :
          (f z + g z).toReal = (f z).toReal + (g z).toReal :=
        toReal_add_eq_of_mem_effective_domain_add hf.ne_bot hg_ne_bot hz_sum
      have hx_toReal :
          (f x + g x).toReal = (f x).toReal + (g x).toReal :=
        toReal_add_eq_of_mem_effective_domain_add hf.ne_bot hg_ne_bot hx
      have hy_toReal :
          (f y + g y).toReal = (f y).toReal + (g y).toReal :=
        toReal_add_eq_of_mem_effective_domain_add hf.ne_bot hg_ne_bot hy
      have hsum_real :
          (f z).toReal + (g z).toReal ≤
            (a * (f x).toReal + b * (f y).toReal -
                ((σ / 2) * a * b * ‖x - y‖ ^ (2 : ℕ) : ℝ)) +
              (a * (g x).toReal + b * (g y).toReal) :=
        add_le_add hf_real hg_real
      have hrewrite :
          (a * (f x).toReal + b * (f y).toReal -
              ((σ / 2) * a * b * ‖x - y‖ ^ (2 : ℕ) : ℝ)) +
            (a * (g x).toReal + b * (g y).toReal) =
          a * (f x + g x).toReal + b * (f y + g y).toReal -
            ((σ / 2) * a * b * ‖x - y‖ ^ (2 : ℕ) : ℝ) := by
        rw [hx_toReal, hy_toReal]
        ring
      -- Add the real-valued inequalities for `f` and `g`, then rewrite through `toReal_add`.
      have hfinal :
          (f z + g z).toReal ≤
            a * (f x + g x).toReal + b * (f y + g y).toReal -
              ((σ / 2) * a * b * ‖x - y‖ ^ (2 : ℕ) : ℝ) := by
        calc
        (f z + g z).toReal = (f z).toReal + (g z).toReal := hz_toReal
        _ ≤
            (a * (f x).toReal + b * (f y).toReal -
                ((σ / 2) * a * b * ‖x - y‖ ^ (2 : ℕ) : ℝ)) +
              (a * (g x).toReal + b * (g y).toReal) := hsum_real
        _ = a * (f x + g x).toReal + b * (f y + g y).toReal -
              ((σ / 2) * a * b * ‖x - y‖ ^ (2 : ℕ) : ℝ) := hrewrite
      simpa [z, smul_eq_mul, mul_assoc, mul_left_comm, mul_comm] using hfinal

/-- Adding a convex extended-real-valued function that avoids bottom preserves the
strong-convexity modulus. -/
theorem is_strongly_convex_function_add_of_is_convex_function
    {f g : E → EReal} {σ : ℝ} (hf : is_strongly_convex_function f σ)
    (hg : is_convex_function g) (hg_ne_bot : ∀ x, g x ≠ ⊥) :
    is_strongly_convex_function (fun x ↦ f x + g x) σ := by
  refine is_strongly_convex_function_add_of_convexOn_toReal hf hg_ne_bot ?_
  exact convexOn_toReal_of_is_convex_function hg (fun x _ ↦ hg_ne_bot x)

/-- Strong convexity on the effective domain of a function avoiding bottom implies the
quadratic lower support inequality for every algebraic subgradient. -/
lemma subgradientQuadraticLowerBound_of_strongConvexOn
    {f : E → EReal} {σ : ℝ} (hσ : 0 < σ) (h_ne_bot : ∀ z, f z ≠ ⊥)
    (hstrong : StrongConvexOn (effective_domain f) σ (fun z ↦ (f z).toReal)) :
    subgradient_quadratic_lower_bound f σ := by
  intro x g hg y hy
  have hx : x ∈ effective_domain f := (mem_subdifferential.mp hg).1
  by_cases hxy : x = y
  · -- When the two points coincide, the quadratic term vanishes and the claim is tautological.
    subst y
    rw [ge_iff_le]
    have hfx :
        f x = (((f x).toReal : ℝ) : EReal) := by
      exact (EReal.coe_toReal (ne_of_lt hx) (h_ne_bot x)).symm
    rw [hfx]
    simp
  · -- Route correction: prove the lower support estimate directly from `StrongConvexOn` by
    -- comparing the subgradient slope at `x` with the strong-convex Jensen inequality on short
    -- segments from `x` to `y`, then force the endpoint coefficient by a small-parameter
    -- contradiction.
    let fx : ℝ := (f x).toReal
    let fy : ℝ := (f y).toReal
    let q : ℝ := (σ / 2) * ‖x - y‖ ^ (2 : ℕ)
    have hq_pos : 0 < q := by
      dsimp [q]
      have hnorm_pos : 0 < ‖x - y‖ := by
        refine norm_pos_iff.mpr ?_
        exact sub_ne_zero.mpr hxy
      positivity
    have hfx :
        f x = ((fx : ℝ) : EReal) := by
      exact (EReal.coe_toReal (ne_of_lt hx) (h_ne_bot x)).symm
    have hfy :
        f y = ((fy : ℝ) : EReal) := by
      exact (EReal.coe_toReal (ne_of_lt hy) (h_ne_bot y)).symm
    have hsub_base :
        g (y - x) ≤ fy - fx :=
      subgradient_eval_le_toReal_sub f x y (fun z _ ↦ h_ne_bot z) hx hy hg
    have hquad_real :
        g (y - x) + q ≤ fy - fx := by
      by_contra hfail
      have hfail' : fy - fx < g (y - x) + q := by
        linarith
      let δ : ℝ := g (y - x) + q - (fy - fx)
      have hδ_pos : 0 < δ := by
        dsimp [δ]
        linarith
      let t : ℝ := min (1 / 2 : ℝ) (δ / (2 * q))
      have ht_pos : 0 < t := by
        dsimp [t]
        refine lt_min ?_ ?_
        · norm_num
        · positivity
      have ht_nonneg : 0 ≤ t := ht_pos.le
      have ht_le_half : t ≤ (1 / 2 : ℝ) := by
        dsimp [t]
        exact min_le_left _ _
      have ht_lt_one : t < 1 := by
        linarith
      have h_one_sub_nonneg : 0 ≤ 1 - t := by
        linarith
      let z : E := (1 - t) • x + t • y
      have hz_mem : z ∈ effective_domain f := by
        refine hstrong.1 hx hy h_one_sub_nonneg ht_nonneg ?_
        linarith
      have hz_sub : z - x = t • (y - x) := by
        dsimp [z]
        calc
          ((1 - t) • x + t • y) - x
              = ((1 - t) • x + t • y) + (-1 : ℝ) • x := by
                  simp [sub_eq_add_neg]
          _ = t • (y - x) := by
                  simp [sub_eq_add_neg, smul_add, add_smul, add_left_comm, add_comm]
      have hsub_z :
          t * g (y - x) ≤ (f z).toReal - fx := by
        have hsub :=
          subgradient_eval_le_toReal_sub f x z (fun z' _ ↦ h_ne_bot z') hx hz_mem hg
        rw [hz_sub, map_smul, smul_eq_mul] at hsub
        simpa [fx] using hsub
      have hstrong_z :
          (f z).toReal ≤
            (1 - t) * fx + t * fy - (1 - t) * t * q := by
        dsimp [z, fx, fy, q]
        simpa [mul_assoc, mul_left_comm, mul_comm] using
          hstrong.2 hx hy h_one_sub_nonneg ht_nonneg (by linarith)
      have hscaled :
          t * g (y - x) ≤ t * (fy - fx) - t * (1 - t) * q := by
        linarith
      have hbound :
          g (y - x) ≤ fy - fx - (1 - t) * q := by
        nlinarith
      have hδ_le_tq : δ ≤ t * q := by
        dsimp [δ]
        linarith
      have ht_le_ratio : t ≤ δ / (2 * q) := by
        dsimp [t]
        exact min_le_right _ _
      have htq_le_halfδ : t * q ≤ δ / 2 := by
        have hmul : t * q ≤ (δ / (2 * q)) * q :=
          mul_le_mul_of_nonneg_right ht_le_ratio hq_pos.le
        calc
          t * q ≤ (δ / (2 * q)) * q := hmul
          _ = δ / 2 := by
            field_simp [hq_pos.ne']
      linarith
    -- Convert the real inequality back to the original `EReal` lower support statement.
    rw [ge_iff_le, hfx, hfy]
    have hsum_real : fx + (g (y - x) + q) ≤ fy := by
      linarith
    have hsum_ereal :
        (((fx + (g (y - x) + q) : ℝ) : EReal)) ≤ ((fy : ℝ) : EReal) :=
      EReal.coe_le_coe hsum_real
    simpa [fx, fy, q, norm_sub_rev, EReal.coe_add, add_assoc] using hsum_ereal

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- A strongly convex extended-real-valued function satisfies a quadratic lower support estimate at
every algebraic subgradient on its effective domain. -/
lemma strongConvexSubgradientLowerBound
    {f : E → EReal} {σ : ℝ} (hσ : 0 < σ) (h_ne_bot : ∀ z, f z ≠ ⊥)
    (hstrong : StrongConvexOn (effective_domain f) σ (fun z ↦ (f z).toReal)) :
    ∀ x : E, ∀ g ∈ ∂ f(x), ∀ y ∈ effective_domain f,
      f y ≥ f x + ((g (y - x) + (σ / 2) * ‖y - x‖ ^ (2 : ℕ) : ℝ) : EReal) := by
  intro x g hg y hy
  have hx : x ∈ effective_domain f := (mem_subdifferential.mp hg).1
  by_cases hxy : x = y
  · subst y
    rw [ge_iff_le]
    have hfx :
        f x = (((f x).toReal : ℝ) : EReal) := by
      exact (EReal.coe_toReal (ne_of_lt hx) (h_ne_bot x)).symm
    rw [hfx]
    simp
  · let fx : ℝ := (f x).toReal
    let fy : ℝ := (f y).toReal
    let q : ℝ := (σ / 2) * ‖x - y‖ ^ (2 : ℕ)
    have hq_pos : 0 < q := by
      dsimp [q]
      have hnorm_pos : 0 < ‖x - y‖ := by
        refine norm_pos_iff.mpr ?_
        exact sub_ne_zero.mpr hxy
      positivity
    have hfx :
        f x = ((fx : ℝ) : EReal) := by
      exact (EReal.coe_toReal (ne_of_lt hx) (h_ne_bot x)).symm
    have hfy :
        f y = ((fy : ℝ) : EReal) := by
      exact (EReal.coe_toReal (ne_of_lt hy) (h_ne_bot y)).symm
    have hsub_base :
        g (y - x) ≤ fy - fx :=
      subgradient_eval_le_toReal_sub f x y (fun z _ ↦ h_ne_bot z) hx hy hg
    have hquad_real :
        g (y - x) + q ≤ fy - fx := by
      by_contra hfail
      have hfail' : fy - fx < g (y - x) + q := by
        linarith
      let δ : ℝ := g (y - x) + q - (fy - fx)
      have hδ_pos : 0 < δ := by
        dsimp [δ]
        linarith
      let t : ℝ := min (1 / 2 : ℝ) (δ / (2 * q))
      have ht_pos : 0 < t := by
        dsimp [t]
        refine lt_min ?_ ?_
        · norm_num
        · positivity
      have ht_nonneg : 0 ≤ t := ht_pos.le
      have ht_le_half : t ≤ (1 / 2 : ℝ) := by
        dsimp [t]
        exact min_le_left _ _
      have h_one_sub_nonneg : 0 ≤ 1 - t := by
        linarith
      let z : E := (1 - t) • x + t • y
      have hz_mem : z ∈ effective_domain f := by
        refine hstrong.1 hx hy h_one_sub_nonneg ht_nonneg ?_
        linarith
      have hz_sub : z - x = t • (y - x) := by
        dsimp [z]
        calc
          ((1 - t) • x + t • y) - x
              = ((1 - t) • x + t • y) + (-1 : ℝ) • x := by
                  simp [sub_eq_add_neg]
          _ = t • (y - x) := by
                  simp [sub_eq_add_neg, smul_add, add_smul, add_left_comm, add_comm]
      have hsub_z :
          t * g (y - x) ≤ (f z).toReal - fx := by
        have hsub :=
          subgradient_eval_le_toReal_sub f x z (fun z' _ ↦ h_ne_bot z') hx hz_mem hg
        rw [hz_sub, map_smul, smul_eq_mul] at hsub
        simpa [fx] using hsub
      have hstrong_z :
          (f z).toReal ≤
            (1 - t) * fx + t * fy - (1 - t) * t * q := by
        dsimp [z, fx, fy, q]
        simpa [mul_assoc, mul_left_comm, mul_comm] using
          hstrong.2 hx hy h_one_sub_nonneg ht_nonneg (by linarith)
      have hscaled :
          t * g (y - x) ≤ t * (fy - fx) - t * (1 - t) * q := by
        linarith
      have hbound :
          g (y - x) ≤ fy - fx - (1 - t) * q := by
        nlinarith
      have ht_le_ratio : t ≤ δ / (2 * q) := by
        dsimp [t]
        exact min_le_right _ _
      have htq_le_halfδ : t * q ≤ δ / 2 := by
        have hmul : t * q ≤ (δ / (2 * q)) * q :=
          mul_le_mul_of_nonneg_right ht_le_ratio hq_pos.le
        calc
          t * q ≤ (δ / (2 * q)) * q := hmul
          _ = δ / 2 := by
            field_simp [hq_pos.ne']
      linarith
    rw [ge_iff_le, hfx, hfy]
    have hsum_real : fx + (g (y - x) + q) ≤ fy := by
      linarith
    have hsum_ereal :
        (((fx + (g (y - x) + q) : ℝ) : EReal)) ≤ ((fy : ℝ) : EReal) :=
      EReal.coe_le_coe hsum_real
    simpa [fx, fy, q, norm_sub_rev, EReal.coe_add, add_assoc] using hsum_ereal

/-- In a finite-dimensional real normed space, a strongly convex extended-real-valued
function has bounded real sublevel sets whenever an algebraic subgradient exists at a domain point. -/
lemma boundedRealSublevelSets_of_stronglyConvexSubgradient
    {f : E → EReal} {σ : ℝ} (hf : is_strongly_convex_function f σ)
    (x0 : E) (hx0 : x0 ∈ effective_domain f) {g : Module.Dual ℝ E} (hg : g ∈ ∂f(x0)) :
    ∀ a : ℝ, Bornology.IsBounded {x | f x ≤ (a : EReal)} := by
  intro a
  let gCLM : E →L[ℝ] ℝ := LinearMap.toContinuousLinearMap g
  let c : ℝ := a - (f x0).toReal + ‖gCLM‖ ^ (2 : ℕ) / σ
  let R : ℝ := Real.sqrt (4 * max c 0 / σ)
  have hσ : 0 < σ := hf.sigma_pos
  have hx0_coe : (((f x0).toReal : ℝ) : EReal) = f x0 := by
    exact EReal.coe_toReal (ne_of_lt (mem_effective_domain.mp hx0)) (hf.ne_bot x0)
  have hquad :=
    strongConvexSubgradientLowerBound hσ hf.ne_bot
      (is_strongly_convex_function_iff_strongConvexOn_toReal.mp hf).2.2
  have hsubset : {x | f x ≤ (a : EReal)} ⊆ Metric.closedBall x0 R := by
    intro x hxsub
    have hxsub' : f x ≤ (a : EReal) := by
      simpa using hxsub
    have hx : x ∈ effective_domain f := by
      refine mem_effective_domain.mpr ?_
      exact lt_of_le_of_lt hxsub' (by simp)
    have hx_coe : (((f x).toReal : ℝ) : EReal) = f x := by
      exact EReal.coe_toReal (ne_of_lt (mem_effective_domain.mp hx)) (hf.ne_bot x)
    have hbase :
        (f x0).toReal + (g (x - x0) + (σ / 2) * ‖x - x0‖ ^ (2 : ℕ)) ≤ (f x).toReal := by
      have hsupport := hquad x0 g hg x hx
      rw [ge_iff_le, ← hx0_coe, ← hx_coe] at hsupport
      exact_mod_cast hsupport
    have hsub_real : (f x).toReal ≤ a := by
      rw [← hx_coe] at hxsub'
      exact_mod_cast hxsub'
    have hsupport :
        g (x - x0) + (σ / 2) * ‖x - x0‖ ^ (2 : ℕ) ≤ a - (f x0).toReal := by
      linarith
    have hlin_abs : |g (x - x0)| ≤ ‖gCLM‖ * ‖x - x0‖ := by
      simpa [gCLM] using gCLM.le_opNorm (x - x0)
    have hlin_lower : -(‖gCLM‖ * ‖x - x0‖) ≤ g (x - x0) := by
      exact (abs_le.mp hlin_abs).1
    have hyoung :
        ‖gCLM‖ * ‖x - x0‖ ≤
          (σ / 4) * ‖x - x0‖ ^ (2 : ℕ) + ‖gCLM‖ ^ (2 : ℕ) / σ := by
      have htmp :
          2 * ‖x - x0‖ * ‖gCLM‖ ≤
            (σ / 2) * ‖x - x0‖ ^ (2 : ℕ) + (σ / 2)⁻¹ * ‖gCLM‖ ^ (2 : ℕ) :=
        two_mul_le_add_mul_sq (a := ‖x - x0‖) (b := ‖gCLM‖)
          (show 0 < σ / 2 by positivity)
      have htmp' :
          2 * ‖x - x0‖ * ‖gCLM‖ ≤
            (σ / 2) * ‖x - x0‖ ^ (2 : ℕ) + (2 / σ) * ‖gCLM‖ ^ (2 : ℕ) := by
        rwa [show (σ / 2 : ℝ)⁻¹ = 2 / σ by field_simp [hσ.ne']] at htmp
      have hdouble :
          2 * (‖gCLM‖ * ‖x - x0‖) ≤
            2 * ((σ / 4) * ‖x - x0‖ ^ (2 : ℕ) + ‖gCLM‖ ^ (2 : ℕ) / σ) := by
        calc
          2 * (‖gCLM‖ * ‖x - x0‖) = 2 * ‖x - x0‖ * ‖gCLM‖ := by ring
          _ ≤ (σ / 2) * ‖x - x0‖ ^ (2 : ℕ) + (2 / σ) * ‖gCLM‖ ^ (2 : ℕ) := htmp'
          _ = 2 * ((σ / 4) * ‖x - x0‖ ^ (2 : ℕ) + ‖gCLM‖ ^ (2 : ℕ) / σ) := by
            field_simp [hσ.ne']
            ring
      nlinarith [hdouble]
    have hquarter : (σ / 4) * ‖x - x0‖ ^ (2 : ℕ) ≤ c := by
      dsimp [c]
      nlinarith [hsupport, hlin_lower, hyoung]
    have hsq_c : ‖x - x0‖ ^ (2 : ℕ) ≤ 4 * c / σ := by
      have hσ4 : 0 < σ / 4 := by positivity
      have hdiv : ‖x - x0‖ ^ (2 : ℕ) ≤ c / (σ / 4) := by
        refine (le_div_iff₀ hσ4).2 ?_
        simpa [mul_comm, mul_left_comm, mul_assoc] using hquarter
      simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hdiv
    have hsq : ‖x - x0‖ ^ (2 : ℕ) ≤ 4 * max c 0 / σ := by
      have hc_le : c ≤ max c 0 := le_max_left c 0
      have hbound : 4 * c / σ ≤ 4 * max c 0 / σ := by
        have hmul : (4 / σ) * c ≤ (4 / σ) * max c 0 := by
          gcongr
        simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hmul
      exact le_trans hsq_c hbound
    have hnorm : ‖x - x0‖ ≤ R := by
      dsimp [R]
      exact Real.le_sqrt_of_sq_le (by simpa using hsq)
    simpa [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev, R] using hnorm
  exact Metric.isBounded_closedBall.subset hsubset

end
