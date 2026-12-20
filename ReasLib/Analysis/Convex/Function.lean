/-
Copyright (c) 2026 Wanli Ma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wanli Ma
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Convex.StdSimplex
public import Mathlib.Analysis.Convex.Jensen
public import ReasLib.Analysis.Convex.ProperFunction
public import ReasLib.Analysis.Convex.IntrinsicInterior
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Data.EReal.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.EReal.Operations
public import ReasLib.Data.EReal.Operations
import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.List.TFAE
import Mathlib.Tactic.TFAE
public import Mathlib.Basic.NNReal.Defs
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Analysis.Normed.Module.Basic
public import ReasLib.Analysis.Convex.StandardSimplex

/-!
# Convex functions and real epigraphs

For real-valued functions, convexity on a convex domain can be expressed
as a segment inequality or as the corresponding lower bound along an
extrapolated affine ray. For extended-real-valued functions,
`is_convex_function` means convexity of the epigraph with real heights.
The module relates that definition to Jensen inequalities and, for proper
functions, to convexity of the real part on the effective domain.

The real epigraph of a pointwise supremum is the intersection of the
individual epigraphs, and the epigraph of a finite pointwise infimum is
their union. Convexity is preserved by affine precomposition and pointwise
suprema, and by finite nonnegative weighted sums when the summands avoid
negative infinity.

## References

* Heinz H. Bauschke and Patrick L. Combettes, *Convex Analysis and Monotone
  Operator Theory in Hilbert Spaces* (2017), Chapter 8.
* Yurii Nesterov, *Introductory Lectures on Convex Optimization: A Basic
  Course* (2004), Chapter 3.
-/

@[expose] public section

universe u v

section

variable {𝕜 E : Type*} [Ring 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
  [AddCommMonoid E] [Module 𝕜 E]
variable {Q : Set E} {f : E → 𝕜}

/-- On a convex set in a module over a linearly ordered ring, convexity of a scalar-valued
function is equivalent to the two-point Jensen inequality with weights `α` and `1 - α`
for every `α ∈ [0, 1]`. -/
theorem convexOn_iff_segment_inequality
    (hQ : Convex 𝕜 Q) :
    ConvexOn 𝕜 Q f ↔
      ∀ ⦃x⦄, x ∈ Q → ∀ ⦃y⦄, y ∈ Q → ∀ ⦃α : 𝕜⦄, α ∈ Set.Icc (0 : 𝕜) 1 →
        f (α • x + (1 - α) • y) ≤ α * f x + (1 - α) * f y := by
  constructor
  · intro hf x hx y hy α hα
    have hsum : α + (1 - α) = 1 := by
      abel_nf
    simpa [smul_eq_mul] using hf.2 hx hy hα.1 (sub_nonneg.mpr hα.2) hsum
  · intro h
    rw [convexOn_iff_forall_pos]
    refine ⟨hQ, ?_⟩
    intro x hx y hy a b ha hb hab
    have ha' : a ∈ Set.Icc (0 : 𝕜) 1 := by
      refine ⟨le_of_lt ha, ?_⟩
      exact (by
        have ha_lt : a < 1 := by
          simpa [hab] using lt_add_of_pos_right a hb
        exact ha_lt.le)
    have hb_eq : b = 1 - a := by
      rw [eq_sub_iff_add_eq]
      simpa [add_comm] using hab
    simpa [smul_eq_mul, hb_eq] using h hx hy ha'

end

section

variable {𝕜 E : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
  [AddCommGroup E] [Module 𝕜 E]

/-- On an arbitrary subset `s` of a module over a linearly ordered field, the two-point Jensen
upper bound is equivalent to the forward affine-ray secant lower bound. Each inequality is
required only when both endpoints and the interpolation or extrapolation point belong to `s`. -/
theorem segment_inequality_iff_affine_ray_inequality
    (s : Set E) (f : E → 𝕜) :
    (∀ ⦃x y : E⦄, x ∈ s → y ∈ s →
      ∀ ⦃α : 𝕜⦄, α ∈ Set.Icc (0 : 𝕜) 1 →
        α • x + (1 - α) • y ∈ s →
          f (α • x + (1 - α) • y) ≤ α * f x + (1 - α) * f y) ↔
    (∀ ⦃x y : E⦄, x ∈ s → y ∈ s →
      ∀ ⦃β : 𝕜⦄, 0 ≤ β →
        y + β • (y - x) ∈ s →
          f (y + β • (y - x)) ≥ f y + β * (f y - f x)) := by
  constructor
  · intro hseg x y hx hy β hβ hz
    let z : E := y + β • (y - x)
    let d : 𝕜 := 1 + β
    have hd : 0 < d := by
      dsimp [d]
      positivity
    have hα : (1 / d : 𝕜) ∈ Set.Icc (0 : 𝕜) 1 := by
      refine ⟨div_nonneg zero_le_one hd.le, (div_le_iff₀ hd).2 ?_⟩
      simpa [d] using hβ
    have hcoeff : 1 - 1 / d = β / d := by
      field_simp [hd.ne']
      simp [d]
    -- Express the middle point as a convex combination of the ray point and the first endpoint.
    have hscale : d • y = z + β • x := by
      dsimp [d, z]
      rw [add_smul, one_smul, smul_sub]
      abel
    have hy_repr : (1 / d) • z + (1 - 1 / d) • x = y := by
      rw [hcoeff, one_div, div_eq_mul_inv β d, mul_comm β d⁻¹, mul_smul, ← smul_add,
        ← hscale, smul_smul, inv_mul_cancel₀ hd.ne', one_smul]
    have hy_mem : (1 / d) • z + (1 - 1 / d) • x ∈ s := hy_repr.symm ▸ hy
    have hsegment := hseg (show z ∈ s from hz) hx hα hy_mem
    rw [hy_repr, hcoeff] at hsegment
    have hbound : f y * d ≤ f z + β * f x := by
      apply (le_div_iff₀ hd).1
      calc
        f y ≤ (1 / d) * f z + (β / d) * f x := hsegment
        _ = (f z + β * f x) / d := by ring
    change f y + β * (f y - f x) ≤ f z
    calc
      f y + β * (f y - f x) = f y * d - β * f x := by
        dsimp [d]
        ring
      _ ≤ f z := sub_le_iff_le_add.2 hbound
  · intro hray x y hx hy α hα hu
    by_cases hα0 : α = 0
    · simp [hα0]
    · have hαpos : 0 < α := lt_of_le_of_ne hα.1 (Ne.symm hα0)
      let u : E := α • x + (1 - α) • y
      have hu_mem : u ∈ s := hu
      have hsum : α + (1 - α) = 1 := by ring
      have hu_sub : u - y = α • (x - y) := by
        have hy_repr : α • y + (1 - α) • y = y := by
          rw [← add_smul, hsum, one_smul]
        calc
          u - y = (α • x + (1 - α) • y) - (α • y + (1 - α) • y) := by
            rw [hy_repr]
          _ = α • (x - y) := by
            rw [smul_sub]
            abel
      -- Extrapolate from the second endpoint through the interpolation point to the first.
      have hx_repr : u + ((1 - α) / α) • (u - y) = x := by
        rw [hu_sub, ← mul_smul, div_mul_cancel₀ _ hα0]
        calc
          u + (1 - α) • (x - y) = α • x + (1 - α) • x := by
            dsimp [u]
            rw [smul_sub]
            abel
          _ = x := by rw [← add_smul, hsum, one_smul]
      have hβ : 0 ≤ (1 - α) / α := div_nonneg (sub_nonneg.mpr hα.2) hαpos.le
      have hx_mem : u + ((1 - α) / α) • (u - y) ∈ s := hx_repr.symm ▸ hx
      have hbound := hray hy hu_mem hβ hx_mem
      rw [hx_repr] at hbound
      change f u ≤ α * f x + (1 - α) * f y
      have hclear : f u - (1 - α) * f y ≤ f x * α := by
        apply (div_le_iff₀ hαpos).1
        calc
          (f u - (1 - α) * f y) / α =
              f u + ((1 - α) / α) * (f u - f y) := by
                field_simp [hα0]
                ring
          _ ≤ f x := hbound
      simpa [mul_comm (f x) α] using (sub_le_iff_le_add.mp hclear)

/-- A scalar-valued function on a convex set `s` is convex on `s` if and only if its
value at every forward affine-ray point in `s` is bounded below by the secant extrapolation
from the two endpoints in `s`. -/
theorem convexOn_iff_affine_ray_inequality
    (s : Set E) (f : E → 𝕜) (hs : Convex 𝕜 s) :
    ConvexOn 𝕜 s f ↔
    (∀ ⦃x y : E⦄, x ∈ s → y ∈ s →
      ∀ ⦃β : 𝕜⦄, 0 ≤ β →
        y + β • (y - x) ∈ s →
          f (y + β • (y - x)) ≥ f y + β * (f y - f x)) := by
  have howner :
      ConvexOn 𝕜 s f ↔
        ∀ ⦃x : E⦄, x ∈ s →
          ∀ ⦃y : E⦄, y ∈ s →
            ∀ ⦃α : 𝕜⦄, α ∈ Set.Icc (0 : 𝕜) 1 →
              f (α • x + (1 - α) • y) ≤ α * f x + (1 - α) * f y :=
    convexOn_iff_segment_inequality hs
  have hsegment :
      ConvexOn 𝕜 s f ↔
        ∀ ⦃x y : E⦄, x ∈ s → y ∈ s →
          ∀ ⦃α : 𝕜⦄, α ∈ Set.Icc (0 : 𝕜) 1 →
            α • x + (1 - α) • y ∈ s →
              f (α • x + (1 - α) • y) ≤ α * f x + (1 - α) * f y := by
    constructor
    · intro hf x y hx hy α hα _
      exact howner.mp hf hx hy hα
    · intro h
      refine howner.mpr ?_
      intro x hx y hy α hα
      have hxy : α • x + (1 - α) • y ∈ s := by
        refine hs hx hy hα.1 (sub_nonneg.mpr hα.2) ?_
        ring
      exact h hx hy hα hxy
  exact hsegment.trans (segment_inequality_iff_affine_ray_inequality s f)

end

section

variable {E : Type u} [AddCommMonoid E] [Module ℝ E]

/-- An extended-real-valued function is convex when its real epigraph is a convex subset
of `E × ℝ`. -/
def is_convex_function (f : E → EReal) : Prop :=
  Convex ℝ {p : E × ℝ | f p.1 ≤ (p.2 : EReal)}

/-- The predicate `is_convex_function` is equivalent to convexity of the real epigraph
`{(x, r) | f x ≤ r}`. -/
@[simp]
lemma is_convex_function_iff_convex_real_epigraph (f : E → EReal) :
    is_convex_function f ↔ Convex ℝ {p : E × ℝ | f p.1 ≤ (p.2 : EReal)} :=
  Iff.rfl

end

namespace ERealFunction

variable {H : Type u}

/-- At a point in the effective domain with value above `⊥`, the real height `(f x).toReal`
gives an epigraph point. -/
private lemma mem_realEpigraph_toReal_of_mem_effective_domain_of_ne_bot (f : H → EReal)
    {x : H} (hx : x ∈ effective_domain f) (hbot : f x ≠ ⊥) :
    (x, (f x).toReal) ∈ realEpigraph f := by
  have htop : f x ≠ ⊤ := mem_effective_domain_iff_ne_top.mp hx
  exact mem_realEpigraph.mpr (EReal.coe_toReal htop hbot).ge

/-- Membership in a real sublevel set puts a point in the effective domain because its function
value is bounded above by a real number. -/
private lemma mem_effective_domain_of_mem_realSublevelSet (f : H → EReal) {ξ : ℝ} {x : H}
    (hx : x ∈ realSublevelSet f ξ) : x ∈ effective_domain f := by
  rw [mem_effective_domain]
  exact lt_of_le_of_lt (mem_realSublevelSet.mp hx) (EReal.coe_lt_top ξ)

/-- If two extended-real values lie below a common real level, then their weighted sum with
nonnegative real coefficients summing to one also lies below that level. -/
private lemma weighted_sum_le_level_of_le_level (ξ : ℝ) {u v : EReal} {a b : ℝ}
    (hu : u ≤ (ξ : EReal)) (hv : v ≤ (ξ : EReal)) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) : (a : EReal) * u + (b : EReal) * v ≤ (ξ : EReal) := by
  -- First compare each weighted term with the corresponding weight times the common level `ξ`.
  have haE : 0 ≤ (a : EReal) := by
    rw [EReal.coe_nonneg]
    exact ha
  have hbE : 0 ≤ (b : EReal) := by
    rw [EReal.coe_nonneg]
    exact hb
  have hu_weighted :
      (a : EReal) * u ≤ (a : EReal) * (ξ : EReal) :=
    mul_le_mul_of_nonneg_left hu haE
  have hv_weighted :
      (b : EReal) * v ≤ (b : EReal) * (ξ : EReal) :=
    mul_le_mul_of_nonneg_left hv hbE
  -- Then collapse the weighted sum of `ξ` back to `ξ` using `a + b = 1`.
  calc
    (a : EReal) * u + (b : EReal) * v
        ≤ (a : EReal) * (ξ : EReal) + (b : EReal) * (ξ : EReal) :=
      add_le_add hu_weighted hv_weighted
    _ = ((a * ξ + b * ξ : ℝ) : EReal) := by
      rw [← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add]
    _ = (ξ : EReal) := by
      have hsum : a * ξ + b * ξ = ξ := by
        -- Rewrite `(a + b) * ξ = ξ` using the coefficient identity `a + b = 1`.
        simpa [add_mul] using congrArg (fun t : ℝ => t * ξ) hab
      simpa using congrArg (fun t : ℝ => (t : EReal)) hsum

section

variable [AddCommMonoid H] [Module ℝ H]

/-- For a convex real epigraph, every strict convex combination of a point where `f` takes
the value `⊥` and a point in the effective domain also has value `⊥`. -/
private lemma combo_value_eq_bot_of_left_bot_of_convex_realEpigraph (f : H → EReal)
    (hconv : Convex ℝ (realEpigraph f)) {x y : H} (hfx : f x = ⊥)
    (hy : y ∈ effective_domain f) {α : ℝ} (hα : 0 < α) (hα_lt_one : α < 1) :
    f (α • x + (1 - α) • y) = ⊥ := by
  -- The heights above a bottom-valued point can drive the combined height below any real bound.
  refine (EReal.eq_bot_iff_forall_lt _).2 ?_
  intro r
  rcases exists_mem_realEpigraph_of_mem_effective_domain hy with ⟨ξ, hy_mem⟩
  let η : ℝ := (r - (1 - α) * ξ) / α - 1
  have hx_mem : (x, η) ∈ realEpigraph f := by
    -- Any real height lies above `-∞`.
    rw [mem_realEpigraph, hfx]
    simp
  have hβ : 0 < 1 - α := sub_pos.mpr hα_lt_one
  have hcombo_mem :
      (α • (x, η) + (1 - α) • (y, ξ)) ∈ realEpigraph f := by
    -- Convexity transfers the two epigraph points to their strict convex combination.
    exact (convex_iff_forall_pos.mp hconv) hx_mem hy_mem hα hβ (by ring)
  have hcombo_le :
      f (α • x + (1 - α) • y) ≤ ((α * η + (1 - α) * ξ : ℝ) : EReal) := by
    -- Rewrite the product-space combination into the desired first and second coordinates.
    change f _ ≤ ((_ : ℝ) : EReal) at hcombo_mem
    simpa [Prod.smul_mk, smul_eq_mul, mul_comm, mul_left_comm, mul_assoc] using hcombo_mem
  have hη_eq : α * η + (1 - α) * ξ = r - α := by
    -- The definition of `η` was chosen exactly so that the combined height equals `r - α`.
    dsimp [η]
    field_simp [hα.ne']
    ring
  have hheight_lt : ((α * η + (1 - α) * ξ : ℝ) : EReal) < (r : EReal) := by
    -- Since `α > 0`, the combined height is strictly below the target bound `r`.
    rw [hη_eq]
    exact EReal.coe_lt_coe_iff.mpr (sub_lt_self _ hα)
  exact lt_of_le_of_lt hcombo_le hheight_lt

-- Forward, a bottom endpoint allows arbitrarily low real heights, while finite values
-- yield exact real heights via `toReal`. Reverse, arbitrary epigraph heights bound the
-- endpoint values and give the domain premises for Jensen's inequality.
/-- The real-height epigraph of an extended-real-valued function on a real module is convex
if and only if Jensen's inequality holds for every pair in the effective domain
`{x | f x < ⊤}` and every coefficient strictly between zero and one. -/
theorem convex_epigraph_iff_jensen_on_dom (f : H → EReal) :
    Convex ℝ (realEpigraph f) ↔
      ∀ ⦃x y : H⦄, x ∈ effective_domain f → y ∈ effective_domain f →
        ∀ ⦃α : ℝ⦄, 0 < α → α < 1 →
          f (α • x + (1 - α) • y) ≤
            (α : EReal) * f x + (((1 - α : ℝ) : EReal) * f y) := by
  constructor
  · intro hconv x y hx hy α hα hα_lt_one
    by_cases hfx : f x = ⊥
    · -- If the left endpoint is `-∞`, convexity pushes the whole strict segment value down to `-∞`.
      have hcombo_bot :
          f (α • x + (1 - α) • y) = ⊥ :=
        combo_value_eq_bot_of_left_bot_of_convex_realEpigraph f hconv hfx hy hα hα_lt_one
      rw [hcombo_bot]
      exact bot_le
    · by_cases hfy : f y = ⊥
      · -- The right-endpoint `-∞` case is reduced to the left-endpoint lemma by symmetry.
        have hcombo_bot_swapped :
            f ((1 - α) • y + (1 - (1 - α)) • x) = ⊥ :=
          combo_value_eq_bot_of_left_bot_of_convex_realEpigraph f hconv hfy hx
            (sub_pos.mpr hα_lt_one) (by linarith)
        have hrewrite : 1 - (1 - α) = α := by ring
        have hcombo_bot :
            f (α • x + (1 - α) • y) = ⊥ := by
          simpa [hrewrite, add_comm, add_left_comm, add_assoc] using hcombo_bot_swapped
        rw [hcombo_bot]
        exact bot_le
      · -- Finite endpoint values give exact real epigraph heights.
        have hx_mem : (x, (f x).toReal) ∈ realEpigraph f :=
          mem_realEpigraph_toReal_of_mem_effective_domain_of_ne_bot f hx hfx
        have hy_mem : (y, (f y).toReal) ∈ realEpigraph f :=
          mem_realEpigraph_toReal_of_mem_effective_domain_of_ne_bot f hy hfy
        have hβ : 0 < 1 - α := sub_pos.mpr hα_lt_one
        have hcombo_mem :
            (α • (x, (f x).toReal) + (1 - α) • (y, (f y).toReal)) ∈ realEpigraph f := by
          -- Convexity of the epigraph gives the combined real-height point.
          exact (convex_iff_forall_pos.mp hconv) hx_mem hy_mem hα hβ (by ring)
        have hcombo_le :
            f (α • x + (1 - α) • y) ≤
              ((α * (f x).toReal + (1 - α) * (f y).toReal : ℝ) : EReal) := by
          -- Expand the product-space convex combination into its two coordinates.
          change f _ ≤ ((_ : ℝ) : EReal) at hcombo_mem
          simpa [Prod.smul_mk, smul_eq_mul, mul_comm, mul_left_comm, mul_assoc] using hcombo_mem
        have hxtop : f x ≠ ⊤ := mem_effective_domain_iff_ne_top.mp hx
        have hytop : f y ≠ ⊤ := mem_effective_domain_iff_ne_top.mp hy
        calc
          f (α • x + (1 - α) • y)
              ≤ ((α * (f x).toReal + (1 - α) * (f y).toReal : ℝ) : EReal) := hcombo_le
          _ = (α : EReal) * f x + (((1 - α : ℝ) : EReal) * f y) := by
            rw [EReal.coe_add, EReal.coe_mul, EReal.coe_mul, EReal.coe_toReal hxtop hfx,
              EReal.coe_toReal hytop hfy]
  · intro hJ
    refine (convex_iff_forall_pos).2 ?_
    intro p hp q hq a b ha hb hab
    rcases p with ⟨x, ξ⟩
    rcases q with ⟨y, η⟩
    have hx : x ∈ effective_domain f := mem_effective_domain_of_mem_realEpigraph hp
    have hy : y ∈ effective_domain f := mem_effective_domain_of_mem_realEpigraph hq
    have ha_lt_one : a < 1 := by nlinarith
    have hb_eq : b = 1 - a := by nlinarith
    have haE : 0 < (a : EReal) := EReal.coe_pos.mpr ha
    have hbE : 0 < (b : EReal) := EReal.coe_pos.mpr hb
    have hJxy :
        f (a • x + b • y) ≤ (a : EReal) * f x + ((b : EReal) * f y) := by
      -- Rewrite the Jensen coefficient `1 - a` using `a + b = 1`.
      simpa [hb_eq] using hJ hx hy ha ha_lt_one
    have hx_le :
        (a : EReal) * f x ≤ (a : EReal) * (ξ : EReal) :=
      mul_le_mul_of_nonneg_left (mem_realEpigraph.mp hp) haE.le
    have hy_le :
        (b : EReal) * f y ≤ (b : EReal) * (η : EReal) :=
      mul_le_mul_of_nonneg_left (mem_realEpigraph.mp hq) hbE.le
    have hsum_le :
        (a : EReal) * f x + (b : EReal) * f y ≤
          (a : EReal) * (ξ : EReal) + (b : EReal) * (η : EReal) :=
      add_le_add hx_le hy_le
    have hfinal :
        f (a • x + b • y) ≤ ((a * ξ + b * η : ℝ) : EReal) := by
      -- Compare the Jensen upper bound with the given epigraph heights.
      calc
        f (a • x + b • y)
            ≤ (a : EReal) * f x + (b : EReal) * f y := hJxy
        _ ≤ (a : EReal) * (ξ : EReal) + (b : EReal) * (η : EReal) := hsum_le
        _ = ((a * ξ + b * η : ℝ) : EReal) := by
          rw [← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add]
    -- This is exactly the epigraph membership of the convex combination point.
    change f _ ≤ ((_ : ℝ) : EReal)
    simpa [Prod.smul_mk, smul_eq_mul, mul_comm, mul_left_comm, mul_assoc] using hfinal

/-- If the real-height epigraph of an extended-real-valued function on a real module is convex,
then its sublevel set `{x | f x ≤ (ξ : EReal)}` at every real level `ξ` is convex. -/
theorem convex_lowerLevelSet_of_convex_epigraph (f : H → EReal)
    (hconv : Convex ℝ (realEpigraph f)) (ξ : ℝ) :
    Convex ℝ (realSublevelSet f ξ) := by
  refine (convex_iff_forall_pos).2 ?_
  intro x hx y hy a b ha hb hab
  -- Jensen's inequality applies to endpoints in the effective domain.
  have hx_dom : x ∈ effective_domain f := mem_effective_domain_of_mem_realSublevelSet f hx
  have hy_dom : y ∈ effective_domain f := mem_effective_domain_of_mem_realSublevelSet f hy
  have ha_lt_one : a < 1 := by
    nlinarith
  have hb_eq : b = 1 - a := by
    nlinarith
  have hJensen :
      f (a • x + b • y) ≤ (a : EReal) * f x + (b : EReal) * f y := by
    simpa [hb_eq] using
      ((convex_epigraph_iff_jensen_on_dom f).1 hconv hx_dom hy_dom ha ha_lt_one)
  -- The common bound at the endpoints bounds the Jensen upper bound.
  rw [mem_realSublevelSet]
  exact hJensen.trans <|
    weighted_sum_le_level_of_le_level ξ
      (mem_realSublevelSet.mp hx) (mem_realSublevelSet.mp hy)
      (le_of_lt ha) (le_of_lt hb) hab

end

section

variable [AddCommGroup H] [Module ℝ H]

/-- If the real epigraph is convex, the function value at a finite barycenter is at most the
weighted sum of the real epigraph heights, for nonnegative weights summing to one. -/
lemma weighted_sum_mem_epigraph_of_convex_epigraph (f : H → EReal)
    (hconv : Convex ℝ (realEpigraph f)) {ι : Type v} (t : Finset ι) (w : ι → ℝ) (x : ι → H)
    (ξ : ι → ℝ) (hw₀ : ∀ i ∈ t, 0 ≤ w i) (hw₁ : ∑ i ∈ t, w i = 1)
    (hξ : ∀ i ∈ t, f (x i) ≤ (ξ i : EReal)) :
    f (∑ i ∈ t, w i • x i) ≤ ((∑ i ∈ t, w i * ξ i : ℝ) : EReal) := by
  have hmem : ∀ i ∈ t, (x i, ξ i) ∈ realEpigraph f := by
    -- Each chosen real height places the corresponding point in the epigraph.
    intro i hi
    exact mem_realEpigraph.mpr (hξ i hi)
  have hsum_mem :
      (∑ i ∈ t, w i • (x i, ξ i)) ∈ realEpigraph f :=
    hconv.sum_mem hw₀ hw₁ hmem
  -- Expanding the product-space weighted sum exposes the desired first and second coordinates.
  change f _ ≤ ((_ : ℝ) : EReal) at hsum_mem
  simpa [Prod.fst_sum, Prod.snd_sum, Prod.smul_mk, smul_eq_mul, mul_comm, mul_left_comm,
    mul_assoc] using hsum_mem

/-- For a convex real epigraph, a finite barycenter of effective-domain points has value
`⊥` if a point with value `⊥` has positive weight and all weights are nonnegative and sum
to one. -/
private lemma weighted_sum_value_eq_bot_of_mem_bot_of_convex_epigraph (f : H → EReal)
    (hconv : Convex ℝ (realEpigraph f)) {ι : Type v} (t : Finset ι) (w : ι → ℝ) (x : ι → H)
    {k : ι} (hk : k ∈ t) (hbot : f (x k) = ⊥) (hw₀ : ∀ i ∈ t, 0 ≤ w i) (hwk : 0 < w k)
    (hw₁ : ∑ i ∈ t, w i = 1) (hdom : ∀ i ∈ t, x i ∈ effective_domain f) :
    f (∑ i ∈ t, w i • x i) = ⊥ := by
  classical
  -- At the point with value `-∞`, choose a height that drives the total below any real bound.
  refine (EReal.eq_bot_iff_forall_lt _).2 ?_
  intro r
  have hrest :
      ∀ i ∈ t.erase k, ∃ ξ : ℝ, (x i, ξ) ∈ realEpigraph f := by
    intro i hi
    exact exists_mem_realEpigraph_of_mem_effective_domain (hdom i (Finset.mem_of_mem_erase hi))
  let ξ : ι → ℝ := fun i ↦
    if hi : i ∈ t.erase k then Classical.choose (hrest i hi) else 0
  let s : ℝ := ∑ i ∈ t.erase k, w i * ξ i
  let η : ℝ := (r - s) / w k - 1
  let ξ' : ι → ℝ := fun i ↦ if i = k then η else ξ i
  have hξ' : ∀ i ∈ t, f (x i) ≤ (ξ' i : EReal) := by
    intro i hi
    by_cases hik : i = k
    · -- At the distinguished index, any real height lies above `-∞`.
      subst hik
      rw [hbot]
      simp [ξ']
    · -- Away from `k`, use the chosen finite epigraph witnesses from the effective domain.
      have hi_erase : i ∈ t.erase k := by
        simp [Finset.mem_erase, hik, hi]
      have hξi : f (x i) ≤ (ξ i : EReal) := by
        have hξ_eq : ξ i = Classical.choose (hrest i hi_erase) := by
          dsimp [ξ]
          rw [dite_eq_left hi_erase]
        rw [hξ_eq]
        exact mem_realEpigraph.mp (Classical.choose_spec (hrest i hi_erase))
      simpa [ξ', hik] using hξi
  have hsum_le :
      f (∑ i ∈ t, w i • x i) ≤ ((∑ i ∈ t, w i * ξ' i : ℝ) : EReal) :=
    weighted_sum_mem_epigraph_of_convex_epigraph f hconv t w x ξ'
      hw₀ hw₁ hξ'
  have hsum_real :
      ∑ i ∈ t, w i * ξ' i = w k * η + s := by
    -- Isolate the distinguished index from the remaining finite sum.
    have htail :
        ∑ x ∈ t.erase k, w x * ξ' x = ∑ x ∈ t.erase k, w x * ξ x := by
      refine Finset.sum_congr rfl ?_
      intro i hi
      have hik : i ≠ k := Finset.ne_of_mem_erase hi
      simp [ξ', hik]
    calc
      ∑ i ∈ t, w i * ξ' i = w k * ξ' k + ∑ x ∈ t.erase k, w x * ξ' x := by
        rw [add_comm, Finset.sum_erase_add t (fun i ↦ w i * ξ' i) hk]
      _ = w k * η + ∑ x ∈ t.erase k, w x * ξ x := by
        rw [htail]
        simp [ξ']
      _ = w k * η + s := by
        rfl
  have hη_eq : w k * η + s = r - w k := by
    -- The definition of `η` was chosen to place the total height strictly below `r`.
    dsimp [η]
    field_simp [hwk.ne']
    ring
  have hheight_lt : ((∑ i ∈ t, w i * ξ' i : ℝ) : EReal) < (r : EReal) := by
    rw [hsum_real, hη_eq]
    exact EReal.coe_lt_coe_iff.mpr (sub_lt_self _ hwk)
  exact lt_of_le_of_lt hsum_le hheight_lt

/-- A convex real epigraph gives Jensen's inequality for a finite family with finite function
values and nonnegative weights summing to one. -/
private lemma finite_jensen_of_convex_epigraph_of_ne_bot (f : H → EReal)
    (hconv : Convex ℝ (realEpigraph f)) {ι : Type v} (t : Finset ι) (w : ι → ℝ) (x : ι → H)
    (hw₀ : ∀ i ∈ t, 0 ≤ w i) (hw₁ : ∑ i ∈ t, w i = 1)
    (hdom : ∀ i ∈ t, x i ∈ effective_domain f) (hne_bot : ∀ i ∈ t, f (x i) ≠ ⊥) :
    f (∑ i ∈ t, w i • x i) ≤ ∑ i ∈ t, (w i : EReal) * f (x i) := by
  classical
  let ξ : ι → ℝ := fun i ↦ (f (x i)).toReal
  have hξ : ∀ i ∈ t, f (x i) ≤ (ξ i : EReal) := by
    -- Finite values admit their canonical real representatives via `toReal`.
    intro i hi
    exact EReal.le_coe_toReal (mem_effective_domain_iff_ne_top.mp (hdom i hi))
  have hreal_le :
      f (∑ i ∈ t, w i • x i) ≤ ((∑ i ∈ t, w i * ξ i : ℝ) : EReal) :=
    weighted_sum_mem_epigraph_of_convex_epigraph f hconv t w x ξ hw₀ hw₁ hξ
  have hsum_eq :
      ((∑ i ∈ t, w i * ξ i : ℝ) : EReal) =
        ∑ i ∈ t, (w i : EReal) * f (x i) := by
    -- With no `⊥` values and no `⊤` values on the domain, each term is the cast of a real product.
    classical
    revert hdom hne_bot
    refine Finset.induction_on t ?_ ?_
    · intro _ _
      simp
    · intro i t hi ih hdom hne_bot
      have hdom_t : ∀ j ∈ t, x j ∈ effective_domain f := by
        intro j hj
        exact hdom j (Finset.mem_insert_of_mem hj)
      have hne_bot_t : ∀ j ∈ t, f (x j) ≠ ⊥ := by
        intro j hj
        exact hne_bot j (Finset.mem_insert_of_mem hj)
      have htop_i : f (x i) ≠ ⊤ := mem_effective_domain_iff_ne_top.mp
        (hdom i (Finset.mem_insert_self i t))
      have hbot_i : f (x i) ≠ ⊥ := hne_bot i (Finset.mem_insert_self i t)
      simp [hi, ξ, ih hdom_t hne_bot_t, EReal.coe_add, EReal.coe_mul,
        EReal.coe_toReal htop_i hbot_i]
  exact hreal_le.trans_eq hsum_eq

/-- Jensen's inequality for all finite families in the effective domain with positive weights
summing to one implies the strict two-point Jensen inequality there. -/
private lemma two_point_jensen_of_finite_jensen (f : H → EReal)
    (hfin :
      ∀ {ι : Type v} (t : Finset ι) (w : ι → ℝ) (x : ι → H),
        (∀ i ∈ t, 0 < w i) →
        (∑ i ∈ t, w i = 1) →
        (∀ i ∈ t, x i ∈ effective_domain f) →
        f (∑ i ∈ t, w i • x i) ≤
          ∑ i ∈ t, (w i : EReal) * f (x i))
    {x y : H} (hx : x ∈ effective_domain f) (hy : y ∈ effective_domain f) {α : ℝ} (hα : 0 < α)
    (hα_lt_one : α < 1) :
    f (α • x + (1 - α) • y) ≤
      (α : EReal) * f x + (((1 - α : ℝ) : EReal) * f y) := by
  let w : ULift.{v, 0} (Fin 2) → ℝ := fun i ↦ ![α, 1 - α] i.down
  let z : ULift.{v, 0} (Fin 2) → H := fun i ↦ ![x, y] i.down
  have hw_pos : ∀ i ∈ (Finset.univ : Finset (ULift.{v, 0} (Fin 2))), 0 < w i := by
    intro i _
    rcases i with ⟨i⟩
    fin_cases i <;> simp [w, hα, sub_pos.mpr hα_lt_one]
  have hw_sum : ∑ i ∈ (Finset.univ : Finset (ULift.{v, 0} (Fin 2))), w i = 1 := by
    -- Transport the finite sum over `ULift (Fin 2)` back to `Fin 2`.
    calc
      ∑ i ∈ (Finset.univ : Finset (ULift.{v, 0} (Fin 2))), w i =
          ∑ i : ULift.{v, 0} (Fin 2), w i := by
        simp
      _ = ∑ j : Fin 2, w ⟨j⟩ := by
        exact
          (Equiv.sum_comp ((Equiv.ulift : ULift.{v, 0} (Fin 2) ≃ Fin 2).symm) w).symm
      _ = 1 := by
        simp [w, Fin.sum_univ_two]
  have hz_dom : ∀ i ∈ (Finset.univ : Finset (ULift.{v, 0} (Fin 2))), z i ∈ effective_domain f := by
    intro i _
    rcases i with ⟨i⟩
    fin_cases i
    · simpa [z] using hx
    · simpa [z] using hy
  have htwo :=
    hfin (ι := ULift.{v, 0} (Fin 2))
      (Finset.univ : Finset (ULift.{v, 0} (Fin 2))) w z hw_pos hw_sum hz_dom
  have hsum_left :
      (∑ i : ULift.{v, 0} (Fin 2), w i • z i) = α • x + (1 - α) • y := by
    have hleft_ulift :
        (∑ i : ULift.{v, 0} (Fin 2), w i • z i) = ∑ j : Fin 2, w ⟨j⟩ • z ⟨j⟩ := by
      exact
        (Equiv.sum_comp ((Equiv.ulift : ULift.{v, 0} (Fin 2) ≃ Fin 2).symm)
          (fun i ↦ w i • z i)).symm
    exact hleft_ulift.trans <| by simp [w, z, Fin.sum_univ_two]
  have hsum_right :
      (∑ i : ULift.{v, 0} (Fin 2), (w i : EReal) * f (z i)) =
        (α : EReal) * f x + (((1 - α : ℝ) : EReal) * f y) := by
    have hright_ulift :
        (∑ i : ULift.{v, 0} (Fin 2), (w i : EReal) * f (z i)) =
          ∑ j : Fin 2, (w ⟨j⟩ : EReal) * f (z ⟨j⟩) := by
      exact
        (Equiv.sum_comp ((Equiv.ulift : ULift.{v, 0} (Fin 2) ≃ Fin 2).symm)
          (fun i ↦ (w i : EReal) * f (z i))).symm
    exact hright_ulift.trans <| by simp [w, z, Fin.sum_univ_two]
  -- Simplifying the two-index family recovers the standard binary Jensen inequality.
  simpa [hsum_left, hsum_right] using htwo

-- Forward, take barycenters of real epigraph points. Finite values give exact real heights,
-- and a bottom value with positive weight lets the combined height fall below any real bound.
-- Reverse, use a two-point index set with weights `α` and `1 - α` to obtain binary Jensen.
/-- The real epigraph of an extended-real-valued function is convex if and only if Jensen's
inequality holds for every finite family in its effective domain with strictly positive real
weights summing to one. -/
theorem convex_realEpigraph_iff_finite_jensen_on_effective_domain (f : H → EReal) :
    Convex ℝ (realEpigraph f) ↔
      ∀ {ι : Type v} (t : Finset ι) (w : ι → ℝ) (x : ι → H),
        (∀ i ∈ t, 0 < w i) →
        (∑ i ∈ t, w i = 1) →
        (∀ i ∈ t, x i ∈ effective_domain f) →
        f (∑ i ∈ t, w i • x i) ≤
          ∑ i ∈ t, (w i : EReal) * f (x i) := by
  constructor
  · intro hconv ι t w x hw_pos hw_sum hdom
    by_cases hbot : ∃ i ∈ t, f (x i) = ⊥
    · rcases hbot with ⟨k, hk, hk_bot⟩
      have hleft_bot :
          f (∑ i ∈ t, w i • x i) = ⊥ :=
        weighted_sum_value_eq_bot_of_mem_bot_of_convex_epigraph f hconv t w x hk hk_bot
          (fun i hi ↦ (hw_pos i hi).le) (hw_pos k hk) hw_sum hdom
      have hright_bot :
          ∑ i ∈ t, (w i : EReal) * f (x i) = ⊥ := by
        -- A positive weight multiplying a `-∞` value makes the whole sum equal to `-∞`.
        exact
          (WithBot.sum_eq_bot_iff
            (s := t) (f := fun i ↦ ((w i : EReal) * f (x i)))).2 <| by
              refine ⟨k, hk, ?_⟩
              change (w k : EReal) * f (x k) = (⊥ : EReal)
              rw [hk_bot]
              exact EReal.coe_mul_bot_of_pos (hw_pos k hk)
      simp [hleft_bot, hright_bot]
    · have hne_bot : ∀ i ∈ t, f (x i) ≠ ⊥ := by
        intro i hi
        exact fun hi_bot ↦ hbot ⟨i, hi, hi_bot⟩
      -- Once the `⊥` case is excluded, the finite epigraph barycenter proof rewrites directly.
      exact finite_jensen_of_convex_epigraph_of_ne_bot f hconv t w x
        (fun i hi ↦ (hw_pos i hi).le) hw_sum hdom hne_bot
  · intro hfin
    -- The reverse direction reduces to the two-point Jensen criterion.
    exact (convex_epigraph_iff_jensen_on_dom f).2 <| by
      intro x y hx hy α hα hα_lt_one
      exact two_point_jensen_of_finite_jensen f hfin hx hy hα hα_lt_one

end

end ERealFunction

open scoped BigOperators

namespace ERealFunction

variable {H : Type u} [AddCommGroup H] [Module ℝ H]

/-- If the real epigraph is convex, the value at a finite barycenter of effective-domain
points is at most the weighted sum of their values for positive weights summing to one. -/
theorem finset_jensen_on_effective_domain (f : H → EReal)
    (hconv : Convex ℝ (realEpigraph f)) {ι : Type v} (s : Finset ι) (α : ι → ℝ) (x : ι → H)
    (hα : ∀ i ∈ s, 0 < α i) (hα_sum : ∑ i ∈ s, α i = 1)
    (hdom : ∀ i ∈ s, x i ∈ effective_domain f) :
    f (∑ i ∈ s, α i • x i) ≤ ∑ i ∈ s, (α i : EReal) * f (x i) := by
  by_cases hbot : ∃ i ∈ s, f (x i) = ⊥
  · rcases hbot with ⟨k, hk, hk_bot⟩
    have hleft_bot :
        f (∑ i ∈ s, α i • x i) = ⊥ :=
      weighted_sum_value_eq_bot_of_mem_bot_of_convex_epigraph f hconv s α x hk hk_bot
        (fun i hi ↦ (hα i hi).le) (hα k hk) hα_sum hdom
    rw [hleft_bot]
    exact bot_le
  · have hne_bot : ∀ i ∈ s, f (x i) ≠ ⊥ := by
      intro i hi
      exact fun hi_bot ↦ hbot ⟨i, hi, hi_bot⟩
    -- Once the `⊥` case is excluded, the finite epigraph barycenter proof rewrites directly.
    exact finite_jensen_of_convex_epigraph_of_ne_bot f hconv s α x
      (fun i hi ↦ (hα i hi).le) hα_sum hdom hne_bot

/-- The real epigraph is convex if and only if binary Jensen holds for every pair of
effective-domain points and every weight in `[0, 1]`. -/
theorem convex_epigraph_iff_closedSegment_jensen (f : H → EReal) :
    Convex ℝ (realEpigraph f) ↔
      ∀ x y : H, ∀ α : ℝ, α ∈ Set.Icc (0 : ℝ) 1 →
        x ∈ effective_domain f → y ∈ effective_domain f →
        f (α • x + (1 - α) • y) ≤
          (α : EReal) * f x + (((1 - α : ℝ) : EReal) * f y) := by
  constructor
  · intro hconv x y α hα hx hy
    rcases hα with ⟨hα_nonneg, hα_le_one⟩
    by_cases hα0 : α = 0
    · -- At `α = 0`, the affine combination collapses to the right endpoint.
      subst α
      simp
    by_cases hα1 : α = 1
    · -- At `α = 1`, the affine combination collapses to the left endpoint.
      subst α
      simp
    -- Away from the endpoints, the strict binary criterion gives the open-segment Jensen inequality.
    have hα_pos : 0 < α := lt_of_le_of_ne hα_nonneg (Ne.symm hα0)
    have hα_lt_one : α < 1 := lt_of_le_of_ne hα_le_one hα1
    exact (convex_epigraph_iff_jensen_on_dom f).1 hconv hx hy hα_pos hα_lt_one
  · intro hclosed
    refine (convex_epigraph_iff_jensen_on_dom f).2 ?_
    intro x y hx hy α hα_pos hα_lt_one
    -- The closed-segment formulation applies in particular to coefficients in `]0,1[`.
    exact hclosed x y α ⟨le_of_lt hα_pos, le_of_lt hα_lt_one⟩ hx hy

/-- Finite Jensen for weights in `(0, 1)` summing to one on the effective domain implies
binary Jensen for the same domain and weight interval. -/
private lemma openSegment_jensen_of_finset_jensen (f : H → EReal)
    (hfin :
      ∀ {ι : Type v} (s : Finset ι) (α : ι → ℝ) (x : ι → H),
        (∀ i ∈ s, α i ∈ Set.Ioo (0 : ℝ) 1) →
        (∑ i ∈ s, α i = 1) →
        (∀ i ∈ s, x i ∈ effective_domain f) →
          f (∑ i ∈ s, α i • x i) ≤
            ∑ i ∈ s, (α i : EReal) * f (x i))
    {x y : H} {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hx : x ∈ effective_domain f) (hy : y ∈ effective_domain f) :
    f (α • x + (1 - α) • y) ≤
      (α : EReal) * f x + (((1 - α : ℝ) : EReal) * f y) := by
  let w : ULift.{v, 0} (Fin 2) → ℝ := fun i ↦ ![α, 1 - α] i.down
  let z : ULift.{v, 0} (Fin 2) → H := fun i ↦ ![x, y] i.down
  have hw_mem : ∀ i ∈ (Finset.univ : Finset (ULift.{v, 0} (Fin 2))), w i ∈ Set.Ioo (0 : ℝ) 1 := by
    intro i _
    rcases i with ⟨i⟩
    fin_cases i
    · simpa [w] using hα
    · dsimp [w]
      constructor
      · exact sub_pos.mpr hα.2
      · linarith [hα.1]
  have hw_sum : ∑ i ∈ (Finset.univ : Finset (ULift.{v, 0} (Fin 2))), w i = 1 := by
    -- Transport the `ULift (Fin 2)` sum back to `Fin 2` and evaluate it there.
    calc
      ∑ i ∈ (Finset.univ : Finset (ULift.{v, 0} (Fin 2))), w i =
          ∑ i : ULift.{v, 0} (Fin 2), w i := by
        simp
      _ = ∑ j : Fin 2, w ⟨j⟩ := by
        exact
          (Equiv.sum_comp ((Equiv.ulift : ULift.{v, 0} (Fin 2) ≃ Fin 2).symm) w).symm
      _ = 1 := by
        simp [w, Fin.sum_univ_two]
  have hz_dom : ∀ i ∈ (Finset.univ : Finset (ULift.{v, 0} (Fin 2))), z i ∈ effective_domain f := by
    intro i _
    rcases i with ⟨i⟩
    fin_cases i
    · simpa [z] using hx
    · simpa [z] using hy
  have htwo :=
    hfin (ι := ULift.{v, 0} (Fin 2))
      (Finset.univ : Finset (ULift.{v, 0} (Fin 2))) w z hw_mem hw_sum hz_dom
  have hsum_left :
      (∑ i ∈ (Finset.univ : Finset (ULift.{v, 0} (Fin 2))), w i • z i) =
        α • x + (1 - α) • y := by
    -- The two-point barycenter is exactly the affine combination from the statement.
    calc
      ∑ i ∈ (Finset.univ : Finset (ULift.{v, 0} (Fin 2))), w i • z i =
          ∑ i : ULift.{v, 0} (Fin 2), w i • z i := by
        simp
      _ = ∑ j : Fin 2, w ⟨j⟩ • z ⟨j⟩ := by
        exact
          (Equiv.sum_comp ((Equiv.ulift : ULift.{v, 0} (Fin 2) ≃ Fin 2).symm)
            (fun i ↦ w i • z i)).symm
      _ = α • x + (1 - α) • y := by
        simp [w, z, Fin.sum_univ_two]
  have hsum_right :
      (∑ i ∈ (Finset.univ : Finset (ULift.{v, 0} (Fin 2))), (w i : EReal) * f (z i)) =
        (α : EReal) * f x + (((1 - α : ℝ) : EReal) * f y) := by
    -- The two-term weighted value sum simplifies to the desired right-hand side.
    calc
      ∑ i ∈ (Finset.univ : Finset (ULift.{v, 0} (Fin 2))), (w i : EReal) * f (z i) =
          ∑ i : ULift.{v, 0} (Fin 2), (w i : EReal) * f (z i) := by
        simp
      _ = ∑ j : Fin 2, (w ⟨j⟩ : EReal) * f (z ⟨j⟩) := by
        exact
          (Equiv.sum_comp ((Equiv.ulift : ULift.{v, 0} (Fin 2) ≃ Fin 2).symm)
            (fun i ↦ (w i : EReal) * f (z i))).symm
      _ = (α : EReal) * f x + (((1 - α : ℝ) : EReal) * f y) := by
        simp [w, z, Fin.sum_univ_two]
  -- Simplifying the specialized finite-family inequality gives the binary Jensen inequality.
  simpa [hsum_left, hsum_right] using htwo

/-- Convexity of the real epigraph, finite Jensen on the effective domain for weights
in `(0, 1)` summing to one, and binary Jensen on the effective domain for a weight in
`(0, 1)` are equivalent. -/
theorem convex_realEpigraph_jensen_tfae (f : H → EReal) :
    List.TFAE [
      Convex ℝ (realEpigraph f),
      ∀ {ι : Type v} (s : Finset ι) (α : ι → ℝ) (x : ι → H),
        (∀ i ∈ s, α i ∈ Set.Ioo (0 : ℝ) 1) →
        (∑ i ∈ s, α i = 1) →
        (∀ i ∈ s, x i ∈ effective_domain f) →
          f (∑ i ∈ s, α i • x i) ≤
            ∑ i ∈ s, (α i : EReal) * f (x i),
      ∀ x y : H, ∀ α : ℝ, α ∈ Set.Ioo (0 : ℝ) 1 →
        x ∈ effective_domain f → y ∈ effective_domain f →
        f (α • x + (1 - α) • y) ≤
          (α : EReal) * f x + (((1 - α : ℝ) : EReal) * f y)
    ] := by
  tfae_have 1 → 2 := by
    intro hconv ι s α x hα hs hx
    -- Convexity gives the finite Jensen inequality through the epigraph barycenter argument.
    exact finset_jensen_on_effective_domain f hconv s α x (fun i hi ↦ (hα i hi).1) hs hx
  tfae_have 2 → 3 := by
    intro hfin x y α hα hx hy
    -- Specializing the finite-family inequality to two points recovers the open-segment form.
    exact openSegment_jensen_of_finset_jensen f hfin hα hx hy
  tfae_have 3 → 1 := by
    intro hopen
    -- The strict binary criterion turns the open-segment Jensen inequality back into convexity.
    exact (convex_epigraph_iff_jensen_on_dom f).2 <| by
      intro x y hx hy α hα_pos hα_lt_one
      exact hopen x y α ⟨hα_pos, hα_lt_one⟩ hx hy
  tfae_finish

end ERealFunction

section

variable {E : Type u}

/-- The real epigraph of a pointwise supremum is the intersection of the real epigraphs. -/
lemma realEpigraph_iSup_eq_iInter {ι : Type v} {f : ι → E → EReal} :
    {p : E × ℝ | (⨆ i : ι, f i p.1) ≤ (p.2 : EReal)} =
      ⋂ i : ι, {p : E × ℝ | f i p.1 ≤ (p.2 : EReal)} := by
  -- Normalize the supremum inequality pointwise.
  ext p
  simp [iSup_le_iff]

section

variable {E : Type u}

/-- The real epigraph of a finite pointwise infimum is the union of the real epigraphs. -/
lemma realEpigraph_iInf_of_finite {ι : Type v} [Finite ι] {f : ι → E → EReal} :
    realEpigraph (⨅ i : ι, f i) = ⋃ i : ι, realEpigraph (f i) := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  have hinf (x : E) (y : ℝ) :
      Finset.univ.inf (fun i : ι ↦ f i x) ≤ (y : EReal) ↔
        ∃ i, f i x ≤ (y : EReal) := by
    have h :
        Finset.univ.inf (fun i : ι ↦ f i x) ≤ (y : EReal) ↔
          ∃ i, i ∈ (Finset.univ : Finset ι) ∧ f i x ≤ (y : EReal) :=
      Finset.inf_le_iff (EReal.coe_lt_top y)
    simpa using h
  ext p
  rcases p with ⟨x, y⟩
  constructor
  · intro hp
    rw [mem_realEpigraph] at hp
    have hpx : (⨅ i, f i x) ≤ (y : EReal) := by simpa using hp
    rw [← Finset.inf_univ_eq_iInf (fun i : ι ↦ f i x), hinf] at hpx
    rcases hpx with ⟨i, hi⟩
    exact Set.mem_iUnion.2 ⟨i, by simpa [mem_realEpigraph] using hi⟩
  · intro hp
    rcases Set.mem_iUnion.1 hp with ⟨i, hi⟩
    rw [mem_realEpigraph] at hi ⊢
    have hpx : (⨅ i, f i x) ≤ (y : EReal) := by
      rw [← Finset.inf_univ_eq_iInf (fun i : ι ↦ f i x), hinf]
      exact ⟨i, hi⟩
    simpa using hpx

end

end

section

variable {E : Type u} {V : Type v}
variable [AddCommGroup E] [Module ℝ E]
variable [AddCommGroup V] [Module ℝ V]

/-- The real epigraph of an affine precomposition is the preimage of the real epigraph
under the product of the affine map and the identity on real heights. -/
lemma realEpigraph_precompose_affineMap_eq_preimage {f : V → EReal} (g : E →ᵃ[ℝ] V) :
    {p : E × ℝ | (f ∘ g) p.1 ≤ (p.2 : EReal)} =
      (g.prodMap (AffineMap.id ℝ ℝ)) ⁻¹' {p : V × ℝ | f p.1 ≤ (p.2 : EReal)} := by
  -- Unfold the product affine map on coordinates.
  ext p
  simp [AffineMap.prodMap_apply]

/-- Precomposition by an affine map preserves convexity of an extended-real-valued function. -/
theorem is_convex_function_precompose_affineMap {f : V → EReal}
    (hf : is_convex_function f) (g : E →ᵃ[ℝ] V) :
    is_convex_function (f ∘ g) := by
  rw [is_convex_function_iff_convex_real_epigraph]
  -- Rewrite the target epigraph as an affine preimage of the original epigraph.
  rw [realEpigraph_precompose_affineMap_eq_preimage]
  exact ((is_convex_function_iff_convex_real_epigraph f).1 hf).affine_preimage
    (g.prodMap (AffineMap.id ℝ ℝ))

/-- Precomposition by a linear map followed by a translation preserves convexity of an
extended-real-valued function. -/
theorem is_convex_function_precompose_linearMap_add {f : V → EReal}
    (hf : is_convex_function f) (A : E →ₗ[ℝ] V) (b : V) :
    is_convex_function (fun x ↦ f (A x + b)) := by
  simpa using
    is_convex_function_precompose_affineMap hf (A.toAffineMap + AffineMap.const ℝ E b)

end

section

variable {E : Type u}
variable [AddCommMonoid E] [Module ℝ E]

/-- A finite nonnegative weighted sum of convex extended-real-valued functions is convex
when each selected summand never takes the value `⊥`. -/
theorem is_convex_function_finset_nonneg_weighted_sum {ι : Type v} (s : Finset ι)
    {f : ι → E → EReal} (hf : ∀ i ∈ s, is_convex_function (f i))
    (h_ne_bot : ∀ i ∈ s, ∀ x, f i x ≠ ⊥) (α : ι → NNReal) :
    is_convex_function (fun x ↦ ∑ i ∈ s, (((α i : ℝ) : EReal) * f i x)) := by
  -- Route correction: prove the owner by local zero/scalar/add closure lemmas, rather than
  -- routing back through the later binary wrapper that already depends on this theorem.
  have isConvexFunctionZero : is_convex_function (0 : E → EReal) := by
    -- The real epigraph of the zero function is `Set.univ ×ˢ Set.Ici 0`.
    rw [is_convex_function_iff_convex_real_epigraph]
    have hzeroEpigraph :
        {p : E × ℝ | (0 : E → EReal) p.1 ≤ (p.2 : EReal)} = Set.univ ×ˢ Set.Ici (0 : ℝ) := by
      ext p
      simp [EReal.coe_nonneg]
    rw [hzeroEpigraph]
    exact convex_univ.prod (convex_Ici (0 : ℝ))
  have isConvexFunctionNonnegSmulOfNeBot :
      ∀ {g : E → EReal}, is_convex_function g → (∀ x, g x ≠ ⊥) → ∀ a : NNReal,
        is_convex_function (fun x ↦ (((a : ℝ) : EReal) * g x)) := by
    intro g hg hg_ne_bot a
    by_cases ha : a = 0
    · -- The zero scalar branch reduces to the zero function.
      simpa [ha] using isConvexFunctionZero
    · have ha_pos_nnreal : 0 < a := pos_iff_ne_zero.mpr ha
      have ha_pos : 0 < (a : ℝ) := NNReal.coe_pos.mpr ha_pos_nnreal
      have ha_ne : (a : ℝ) ≠ 0 := by exact_mod_cast ha
      have ha_nonneg_ereal : (0 : EReal) ≤ (((a : ℝ) : EReal)) := by
        exact_mod_cast (show 0 ≤ (a : ℝ) from a.2)
      rw [is_convex_function_iff_convex_real_epigraph] at hg ⊢
      rw [convex_iff_add_mem] at hg ⊢
      intro p hp q hq t u ht hu htu
      rcases p with ⟨x, r⟩
      rcases q with ⟨y, s⟩
      simp only [Prod.smul_mk, Prod.mk_add_mk, Set.mem_ofPred_eq] at hp hq ⊢
      have ha_pos_ereal : (0 : EReal) < (((a : ℝ) : EReal)) := by
        exact_mod_cast ha_pos
      have hx_top : g x ≠ ⊤ := by
        intro hx_top
        have hpTop : (⊤ : EReal) ≤ (r : EReal) := by
          have hp' := hp
          simp [hx_top, EReal.mul_top_of_pos ha_pos_ereal] at hp'
        exact (not_le_of_gt (EReal.coe_lt_top r)) hpTop
      have hy_top : g y ≠ ⊤ := by
        intro hy_top
        have hqTop : (⊤ : EReal) ≤ (s : EReal) := by
          have hq' := hq
          simp [hy_top, EReal.mul_top_of_pos ha_pos_ereal] at hq'
        exact (not_le_of_gt (EReal.coe_lt_top s)) hqTop
      have hx_mul_ne_bot : (((a : ℝ) : EReal) * g x) ≠ ⊥ := by
        rw [EReal.mul_ne_bot]
        constructor
        · exact Or.inl (by simp)
        constructor
        · exact Or.inr (hg_ne_bot x)
        constructor
        · exact Or.inl (by simp)
        · exact Or.inl ha_nonneg_ereal
      have hy_mul_ne_bot : (((a : ℝ) : EReal) * g y) ≠ ⊥ := by
        rw [EReal.mul_ne_bot]
        constructor
        · exact Or.inl (by simp)
        constructor
        · exact Or.inr (hg_ne_bot y)
        constructor
        · exact Or.inl (by simp)
        · exact Or.inl ha_nonneg_ereal
      have hx_real : (a : ℝ) * (g x).toReal ≤ r := by
        have hx_toReal := EReal.toReal_le_toReal hp hx_mul_ne_bot (by simp)
        simpa [EReal.toReal_mul, EReal.toReal_coe] using hx_toReal
      have hy_real : (a : ℝ) * (g y).toReal ≤ s := by
        have hy_toReal := EReal.toReal_le_toReal hq hy_mul_ne_bot (by simp)
        simpa [EReal.toReal_mul, EReal.toReal_coe] using hy_toReal
      have hx_mem : (x, (g x).toReal) ∈ {p : E × ℝ | g p.1 ≤ (p.2 : EReal)} := by
        simpa using EReal.le_coe_toReal hx_top
      have hy_mem : (y, (g y).toReal) ∈ {p : E × ℝ | g p.1 ≤ (p.2 : EReal)} := by
        simpa using EReal.le_coe_toReal hy_top
      have hcombo := hg hx_mem hy_mem ht hu htu
      let z : E := t • x + u • y
      have hz_top : g z ≠ ⊤ := by
        exact ne_top_of_le_ne_top (EReal.coe_ne_top _) (by simpa [z] using! hcombo)
      have hcombo_real :
          (g z).toReal ≤ t * (g x).toReal + u * (g y).toReal := by
        exact EReal.toReal_le_toReal
          (by simpa [z] using hcombo) (hg_ne_bot z) (EReal.coe_ne_top _)
      have hdiv_real :
          t * (g x).toReal + u * (g y).toReal ≤ t * (r / (a : ℝ)) + u * (s / (a : ℝ)) := by
        exact add_le_add
          (mul_le_mul_of_nonneg_left
            (by
              have : (g x).toReal * (a : ℝ) ≤ r := by simpa [mul_comm] using hx_real
              simpa [mul_comm] using (le_div_iff₀ ha_pos).mpr this)
            ht)
          (mul_le_mul_of_nonneg_left
            (by
              have : (g y).toReal * (a : ℝ) ≤ s := by simpa [mul_comm] using hy_real
              simpa [mul_comm] using (le_div_iff₀ ha_pos).mpr this)
            hu)
      have hscaled_real :
          (a : ℝ) * (g z).toReal ≤
            (a : ℝ) * (t * (r / (a : ℝ)) + u * (s / (a : ℝ))) := by
        exact mul_le_mul_of_nonneg_left
          (le_trans hcombo_real hdiv_real) (show 0 ≤ (a : ℝ) by exact a.2)
      have hz_coe : g z = (((g z).toReal : ℝ) : EReal) := by
        exact (EReal.coe_toReal hz_top (hg_ne_bot z)).symm
      calc
        (((a : ℝ) : EReal) * g z)
            = (((a : ℝ) : EReal) * ((((g z).toReal : ℝ)) : EReal)) := by
              exact congrArg (fun w : EReal => (((a : ℝ) : EReal) * w)) hz_coe
        _ = ((((a : ℝ) * (g z).toReal : ℝ)) : EReal) := by
          rw [← EReal.coe_mul]
        _ ≤ (((((a : ℝ) * (t * (r / (a : ℝ)) + u * (s / (a : ℝ)))) : ℝ)) : EReal) := by
          exact_mod_cast hscaled_real
        _ = ((t * r + u * s : ℝ) : EReal) := by
          congr 1
          field_simp [ha_ne]
  have isConvexFunctionAddOfNeBot :
      ∀ {g h : E → EReal}, is_convex_function g → is_convex_function h →
        (∀ x, g x ≠ ⊥) → (∀ x, h x ≠ ⊥) → is_convex_function (fun x ↦ g x + h x) := by
    intro g h hg hh hg_ne_bot hh_ne_bot
    rw [is_convex_function_iff_convex_real_epigraph] at hg hh ⊢
    rw [convex_iff_add_mem] at hg hh ⊢
    intro p hp q hq a b ha hb hab
    rcases p with ⟨x, r⟩
    rcases q with ⟨y, s⟩
    simp only [Prod.smul_mk, Prod.mk_add_mk, Set.mem_ofPred_eq] at hp hq ⊢
    have hxg_top : g x ≠ ⊤ := by
      intro hxg_top
      have hpTop : (⊤ : EReal) ≤ (r : EReal) := by
        have hp' := hp
        simp [hxg_top, EReal.top_add_of_ne_bot (hh_ne_bot x)] at hp'
      exact (not_le_of_gt (EReal.coe_lt_top r)) hpTop
    have hxh_top : h x ≠ ⊤ := by
      intro hxh_top
      have hpTop : (⊤ : EReal) ≤ (r : EReal) := by
        have hp' := hp
        simp [hxh_top, EReal.add_top_of_ne_bot (hg_ne_bot x)] at hp'
      exact (not_le_of_gt (EReal.coe_lt_top r)) hpTop
    have hyg_top : g y ≠ ⊤ := by
      intro hyg_top
      have hqTop : (⊤ : EReal) ≤ (s : EReal) := by
        have hq' := hq
        simp [hyg_top, EReal.top_add_of_ne_bot (hh_ne_bot y)] at hq'
      exact (not_le_of_gt (EReal.coe_lt_top s)) hqTop
    have hyh_top : h y ≠ ⊤ := by
      intro hyh_top
      have hqTop : (⊤ : EReal) ≤ (s : EReal) := by
        have hq' := hq
        simp [hyh_top, EReal.add_top_of_ne_bot (hg_ne_bot y)] at hq'
      exact (not_le_of_gt (EReal.coe_lt_top s)) hqTop
    have hx_real : (g x).toReal + (h x).toReal ≤ r := by
      have hx_toReal := EReal.toReal_le_toReal hp
        (EReal.add_ne_bot_iff.mpr ⟨hg_ne_bot x, hh_ne_bot x⟩) (by simp)
      simpa [EReal.toReal_add hxg_top (hg_ne_bot x) hxh_top (hh_ne_bot x)] using hx_toReal
    have hy_real : (g y).toReal + (h y).toReal ≤ s := by
      have hy_toReal := EReal.toReal_le_toReal hq
        (EReal.add_ne_bot_iff.mpr ⟨hg_ne_bot y, hh_ne_bot y⟩) (by simp)
      simpa [EReal.toReal_add hyg_top (hg_ne_bot y) hyh_top (hh_ne_bot y)] using hy_toReal
    have hxg_mem : (x, (g x).toReal) ∈ {p : E × ℝ | g p.1 ≤ (p.2 : EReal)} := by
      simpa using EReal.le_coe_toReal hxg_top
    have hxh_mem : (x, (h x).toReal) ∈ {p : E × ℝ | h p.1 ≤ (p.2 : EReal)} := by
      simpa using EReal.le_coe_toReal hxh_top
    have hyg_mem : (y, (g y).toReal) ∈ {p : E × ℝ | g p.1 ≤ (p.2 : EReal)} := by
      simpa using EReal.le_coe_toReal hyg_top
    have hyh_mem : (y, (h y).toReal) ∈ {p : E × ℝ | h p.1 ≤ (p.2 : EReal)} := by
      simpa using EReal.le_coe_toReal hyh_top
    have hcombo_g := hg hxg_mem hyg_mem ha hb hab
    have hcombo_h := hh hxh_mem hyh_mem ha hb hab
    calc
      g (a • x + b • y) + h (a • x + b • y)
          ≤ ((((a * (g x).toReal + b * (g y).toReal) : ℝ)) : EReal)
            + ((((a * (h x).toReal + b * (h y).toReal) : ℝ)) : EReal) := by
            exact add_le_add hcombo_g hcombo_h
      _ = (((a * (g x).toReal + b * (g y).toReal)
            + (a * (h x).toReal + b * (h y).toReal) : ℝ) : EReal) := by
        rw [← EReal.coe_add]
      _ = (((a * ((g x).toReal + (h x).toReal)
            + b * ((g y).toReal + (h y).toReal) : ℝ)) : EReal) := by
        congr 1
        ring
      _ ≤ ((a * r + b * s : ℝ) : EReal) := by
        exact_mod_cast add_le_add
          (mul_le_mul_of_nonneg_left hx_real ha)
          (mul_le_mul_of_nonneg_left hy_real hb)
  have weightedSumConvexAndNeBot :
      ∀ t : Finset ι,
        (∀ i ∈ t, is_convex_function (f i)) →
        (∀ i ∈ t, ∀ x, f i x ≠ ⊥) →
        is_convex_function (fun x ↦ ∑ i ∈ t, (((α i : ℝ) : EReal) * f i x))
          ∧ ∀ x, (∑ i ∈ t, (((α i : ℝ) : EReal) * f i x)) ≠ ⊥ := by
    classical
    intro t
    refine Finset.induction_on t ?_ ?_
    · intro _ _
      -- The empty weighted sum is the zero function and never equals `⊥`.
      constructor
      · simpa using isConvexFunctionZero
      · intro x
        simp
    · intro i t hi ih ht_convex ht_ne_bot
      have htail := ih
        (fun j hj ↦ ht_convex j (Finset.mem_insert_of_mem hj))
        (fun j hj x ↦ ht_ne_bot j (Finset.mem_insert_of_mem hj) x)
      have hhead_convex :
          is_convex_function (fun x ↦ (((α i : ℝ) : EReal) * f i x)) := by
        -- The head summand is a nonnegative scalar multiple of a convex function.
        exact isConvexFunctionNonnegSmulOfNeBot (ht_convex i (Finset.mem_insert_self i t))
          (ht_ne_bot i (Finset.mem_insert_self i t)) (α i)
      have hhead_ne_bot :
          ∀ x, (((α i : ℝ) : EReal) * f i x) ≠ ⊥ := by
        intro x
        by_cases hα : α i = 0
        · simp [hα]
        · have hα_pos : 0 < (α i : ℝ) := NNReal.coe_pos.mpr <| pos_iff_ne_zero.mpr hα
          intro hbot
          have : f i x = ⊥ := by
            by_contra hfi
            have hmul_ne_bot : (((α i : ℝ) : EReal) * f i x) ≠ ⊥ := by
              rw [EReal.mul_ne_bot]
              constructor
              · exact Or.inl (by simp)
              constructor
              · exact Or.inr hfi
              constructor
              · exact Or.inl (by simp)
              · exact Or.inl (by exact_mod_cast (show 0 ≤ (α i : ℝ) from (α i).2))
            exact hmul_ne_bot hbot
          exact (ht_ne_bot i (Finset.mem_insert_self i t) x) this
      refine ⟨?_, ?_⟩
      · -- Combine the head summand and the tail sum using the local binary-add closure.
        simpa [Finset.sum_insert hi, Pi.add_apply] using
          isConvexFunctionAddOfNeBot hhead_convex htail.1 hhead_ne_bot htail.2
      · intro x
        have hsum_ne_bot :
            (((α i : ℝ) : EReal) * f i x) + ∑ j ∈ t, (((α j : ℝ) : EReal) * f j x) ≠ ⊥ :=
          (EReal.add_ne_bot_iff.mpr ⟨hhead_ne_bot x, htail.2 x⟩)
        simpa [Finset.sum_insert hi] using hsum_ne_bot
  exact (weightedSumConvexAndNeBot s hf h_ne_bot).1

/-- A nonnegative weighted sum of a finite family of convex extended-real-valued functions
is convex when each summand never takes the value `⊥`. -/
theorem is_convex_function_fintype_nonneg_weighted_sum {ι : Type v} [Fintype ι]
    {f : ι → E → EReal} (hf : ∀ i : ι, is_convex_function (f i))
    (h_ne_bot : ∀ i : ι, ∀ x, f i x ≠ ⊥) (α : ι → NNReal) :
    is_convex_function (fun x ↦ ∑ i : ι, (((α i : ℝ) : EReal) * f i x)) := by
  simpa using
    is_convex_function_finset_nonneg_weighted_sum Finset.univ
      (fun i _ ↦ hf i) (fun i _ x ↦ h_ne_bot i x) α

/-- The pointwise sum of two convex extended-real-valued functions is convex when neither
summand ever takes the value `⊥`. -/
theorem is_convex_function_pointwise_add {f g : E → EReal}
    (hf : is_convex_function f) (hg : is_convex_function g)
    (hf_ne_bot : ∀ x, f x ≠ ⊥) (hg_ne_bot : ∀ x, g x ≠ ⊥) :
    is_convex_function (f + g) := by
  let F : Fin 2 → E → EReal := fun i ↦ if i = 0 then f else g
  have hF : ∀ i : Fin 2, is_convex_function (F i) := by
    intro i
    fin_cases i
    · simpa [F] using hf
    · simpa [F] using hg
  have hF_ne_bot : ∀ i : Fin 2, ∀ x, F i x ≠ ⊥ := by
    intro i x
    fin_cases i
    · simpa [F] using hf_ne_bot x
    · simpa [F] using hg_ne_bot x
  simpa [F, Fin.sum_univ_two, Pi.add_apply] using
    is_convex_function_finset_nonneg_weighted_sum Finset.univ
      (fun i _ ↦ hF i) (fun i _ x ↦ hF_ne_bot i x) (fun _ ↦ 1)

/-- The pointwise supremum of any family of convex extended-real-valued functions is convex. -/
theorem is_convex_function_iSup {ι : Type v} {f : ι → E → EReal}
    (hf : ∀ i : ι, is_convex_function (f i)) :
    is_convex_function (fun x ↦ ⨆ i : ι, f i x) := by
  rw [is_convex_function_iff_convex_real_epigraph]
  -- Normalize the target epigraph to an intersection of known convex epigraphs.
  rw [realEpigraph_iSup_eq_iInter]
  exact convex_iInter fun i ↦ (is_convex_function_iff_convex_real_epigraph (f i)).1 (hf i)

end

namespace ERealFunction

variable {H : Type u}

/-- Multiplying by a strictly positive real preserves the effective domain. -/
private theorem mem_effective_domain_posReal_smul_iff (a : PosReal)
    (f : H → Set.Ioi (⊥ : EReal)) (x : H) :
    x ∈ effective_domain (fun y : H ↦ ((a • f) y : EReal)) ↔
      x ∈ effective_domain (fun y : H ↦ (f y : EReal)) := by
  rw [mem_effective_domain_iff_ne_top, mem_effective_domain_iff_ne_top, posReal_smul_apply]
  constructor
  · intro hmul htop
    -- If the original value were `⊤`, positive scaling would stay `⊤`, contradicting finiteness.
    exact hmul (by simpa [htop] using EReal.coe_mul_top_of_pos a.2)
  · intro hf
    -- Positive scaling cannot create `⊤` from a value already below `⊤`.
    rw [EReal.mul_ne_top]
    refine ⟨Or.inl (EReal.coe_ne_bot (a : ℝ)), Or.inl (EReal.coe_nonneg.mpr a.2.le),
      Or.inl (EReal.coe_ne_top (a : ℝ)), Or.inr hf⟩

variable [AddCommGroup H] [Module ℝ H]

/-- The ordinary pointwise sum of two `]-∞,+∞]`-valued functions has a convex real-height
epigraph if both summands have convex real-height epigraphs. -/
theorem convex_epigraph_pointwiseAdd
    {f g : H → Set.Ioi (⊥ : EReal)}
    (hf : Convex ℝ (realEpigraph fun x : H ↦ (f x : EReal)))
    (hg : Convex ℝ (realEpigraph fun x : H ↦ (g x : EReal))) :
    Convex ℝ (realEpigraph fun x : H ↦ (pointwiseAdd f g x : EReal)) := by
  have hadd := is_convex_function_pointwise_add
    (f := fun x : H ↦ (f x : EReal)) (g := fun x : H ↦ (g x : EReal))
    hf hg (fun x ↦ ne_of_gt (f x).property) (fun x ↦ ne_of_gt (g x).property)
  simpa only [is_convex_function, realEpigraph, Pi.add_apply, pointwiseAdd_apply] using hadd

-- Apply the Jensen inequality on the effective domain, then multiply by the positive
-- scalar and use the same inequality criterion for the scaled function.
/-- Every strictly positive pointwise scalar multiple of a `]-∞,+∞]`-valued function
with a convex real-height epigraph again has a convex real-height epigraph. -/
theorem convex_epigraph_smul
    {f : H → Set.Ioi (⊥ : EReal)}
    (hf : Convex ℝ (realEpigraph fun x : H ↦ (f x : EReal)))
    (a : PosReal) :
    Convex ℝ (realEpigraph fun x : H ↦ ((a • f) x : EReal)) := by
  refine (convex_epigraph_iff_jensen_on_dom _).2 ?_
  intro x y hx hy α hα hα_lt_one
  have hx' := (mem_effective_domain_posReal_smul_iff a f x).1 hx
  have hy' := (mem_effective_domain_posReal_smul_iff a f y).1 hy
  have ha_nonneg : (0 : EReal) ≤ (a : EReal) := EReal.coe_nonneg.mpr a.2.le
  have ha_ne_top : (a : EReal) ≠ ⊤ := EReal.coe_ne_top (a : ℝ)
  have hJ :=
    (convex_epigraph_iff_jensen_on_dom (fun z : H ↦ (f z : EReal))).1 hf
      hx' hy' hα hα_lt_one
  have hscaled :
      (a : EReal) * (f (α • x + (1 - α) • y) : EReal) ≤
        (a : EReal) *
          ((α : EReal) * (f x : EReal) + (((1 - α : ℝ) : EReal) * (f y : EReal))) :=
    mul_le_mul_of_nonneg_left hJ ha_nonneg
  -- Multiply the Jensen inequality by the positive scalar and distribute it across the rhs.
  calc
    ((a • f) (α • x + (1 - α) • y) : EReal)
        = (a : EReal) * (f (α • x + (1 - α) • y) : EReal) := by
            rw [posReal_smul_apply]
    _ ≤ (a : EReal) *
          ((α : EReal) * (f x : EReal) + (((1 - α : ℝ) : EReal) * (f y : EReal))) := hscaled
    _ = (a : EReal) * ((α : EReal) * (f x : EReal)) +
          (a : EReal) * ((((1 - α : ℝ) : EReal) * (f y : EReal))) := by
            rw [EReal.left_distrib_of_nonneg_of_ne_top ha_nonneg ha_ne_top]
    _ = (α : EReal) * ((a • f) x : EReal) +
          (((1 - α : ℝ) : EReal) * ((a • f) y : EReal)) := by
            rw [posReal_smul_apply, posReal_smul_apply]
            simp [mul_assoc, mul_left_comm, mul_comm]

end ERealFunction

section

variable {H : Type u} {I : Type v} [AddCommGroup H] [Module ℝ H]

/-- The supremum of an arbitrary family of extended-real-valued functions with convex
real-height epigraphs again has a convex real-height epigraph. -/
theorem convex_realEpigraph_iSup (f : I → H → EReal)
    (hconv : ∀ i, Convex ℝ (realEpigraph (f i))) :
    Convex ℝ (realEpigraph (⨆ i, f i)) := by
  have hf (i : I) : is_convex_function (f i) :=
    (is_convex_function_iff_convex_real_epigraph (f i)).2 (hconv i)
  have hEpigraph : realEpigraph (⨆ i, f i) = realEpigraph (fun x ↦ ⨆ i, f i x) := by
    ext p
    change (⨆ i, f i) p.1 ≤ (p.2 : EReal) ↔ (⨆ i, f i p.1) ≤ (p.2 : EReal)
    rw [iSup_apply]
  rw [hEpigraph]
  exact (is_convex_function_iff_convex_real_epigraph _).1 (is_convex_function_iSup hf)

end

section

variable {E : Type u} [AddCommMonoid E] [Module ℝ E] {f : E → EReal}

omit [AddCommMonoid E] [Module ℝ E] in
/-- If an extended-real-valued function excludes bottom on its effective domain, its real epigraph
agrees with the epigraph of its real-valued restriction to that domain. -/
theorem realEpigraph_eq_toRealEpigraphOnEffectiveDomain
    (h_ne_bot : ∀ x ∈ effective_domain f, f x ≠ ⊥) :
    {p : E × ℝ | f p.1 ≤ (p.2 : EReal)} =
      {p : E × ℝ | p.1 ∈ effective_domain f ∧ (f p.1).toReal ≤ p.2} := by
  ext p
  constructor
  · intro hp
    -- Any point below a real height is automatically in the effective domain.
    have hp_dom : p.1 ∈ effective_domain f := by
      refine mem_effective_domain.mpr ?_
      exact lt_of_le_of_lt hp (by simp)
    refine ⟨hp_dom, ?_⟩
    -- Once `⊥` and `⊤` are excluded, `toReal` preserves the order relation.
    exact EReal.toReal_le_toReal hp (h_ne_bot _ hp_dom) (by simp)
  · rintro ⟨hp_dom, hp_toReal⟩
    have hp_top : f p.1 ≠ ⊤ := ne_of_lt (mem_effective_domain.mp hp_dom)
    -- Rewrite `f p.1` back to the real coercion of its `toReal` value.
    calc
      f p.1 = (((f p.1).toReal : ℝ) : EReal) := by
        symm
        exact EReal.coe_toReal hp_top (h_ne_bot _ hp_dom)
      _ ≤ (p.2 : EReal) := EReal.coe_le_coe hp_toReal

omit [AddCommMonoid E] [Module ℝ E] in
/-- A weighted sum of two extended-real values in the effective domain equals the coercion of
the corresponding real sum when bottom is excluded on the domain. -/
private theorem weightedValue_eq_coe_toRealCombo
    {x y : E} (hx : x ∈ effective_domain f) (hy : y ∈ effective_domain f)
    (h_ne_bot : ∀ z ∈ effective_domain f, f z ≠ ⊥) {t : ℝ} :
    (t : EReal) * f x + (1 - t : EReal) * f y =
      ((t * (f x).toReal + (1 - t) * (f y).toReal : ℝ) : EReal) := by
  have hx_top : f x ≠ ⊤ := ne_of_lt (mem_effective_domain.mp hx)
  have hy_top : f y ≠ ⊤ := ne_of_lt (mem_effective_domain.mp hy)
  have hsub : (1 - t : EReal) = ((1 - t : ℝ) : EReal) := by
    norm_num
  -- Replace the `EReal` values by coerced real values, then combine the real arithmetic once.
  calc
    (t : EReal) * f x + (1 - t : EReal) * f y =
        (t : EReal) * (((f x).toReal : ℝ) : EReal) +
          (1 - t : EReal) * (((f y).toReal : ℝ) : EReal) := by
      rw [EReal.coe_toReal hx_top (h_ne_bot _ hx), EReal.coe_toReal hy_top (h_ne_bot _ hy)]
    _ = (((t * (f x).toReal : ℝ) : EReal) +
          (((1 - t) * (f y).toReal : ℝ) : EReal)) := by
      rw [hsub, EReal.coe_mul, EReal.coe_mul]
    _ = ((t * (f x).toReal + (1 - t) * (f y).toReal : ℝ) : EReal) := by
      rw [← EReal.coe_add]

/-- A proper extended-real-valued function is convex if and only if its real-valued restriction
is convex on its effective domain. -/
private theorem isConvexFunction_iff_convexOnToRealOfProper
    [IsProperExtendedRealFunction f] :
    is_convex_function f ↔ ConvexOn ℝ (effective_domain f) (fun x ↦ (f x).toReal) := by
  -- Properness supplies the domainwise `⊥` exclusion needed for the epigraph identification.
  rw [is_convex_function_iff_convex_real_epigraph, convexOn_iff_convex_epigraph]
  rw [realEpigraph_eq_toRealEpigraphOnEffectiveDomain (f := f)
    (fun x _ ↦ IsProperExtendedRealFunction.ne_bot (f := f) x)]

/-- A proper extended-real-valued function is convex if and only if it satisfies the two-point
Jensen inequality between effective-domain points with weights in `[0, 1]`. -/
theorem is_convex_function_iff_segment_ineq [IsProperExtendedRealFunction f] :
    is_convex_function f ↔
      ∀ x ∈ effective_domain f, ∀ y ∈ effective_domain f, ∀ {t : ℝ},
        t ∈ Set.Icc (0 : ℝ) 1 →
        f (t • x + (1 - t) • y) ≤ (t : EReal) * f x + (1 - t : EReal) * f y := by
  constructor
  · intro hf x hx y hy t ht
    have hconv :
        ConvexOn ℝ (effective_domain f) (fun z ↦ (f z).toReal) :=
      (isConvexFunction_iff_convexOnToRealOfProper (f := f)).mp hf
    have hsum : t + (1 - t) = 1 := by
      linarith
    have hz : t • x + (1 - t) • y ∈ effective_domain f :=
      hconv.1 hx hy ht.1 (sub_nonneg.mpr ht.2) hsum
    have htoReal :
        (f (t • x + (1 - t) • y)).toReal ≤
          t * (f x).toReal + (1 - t) * (f y).toReal :=
      hconv.2 hx hy ht.1 (sub_nonneg.mpr ht.2) hsum
    -- Translate the real-valued Jensen inequality back into `EReal`.
    calc
      f (t • x + (1 - t) • y) =
          (((f (t • x + (1 - t) • y)).toReal : ℝ) : EReal) := by
        symm
        exact EReal.coe_toReal (ne_of_lt (mem_effective_domain.mp hz))
          (IsProperExtendedRealFunction.ne_bot (f := f) _)
      _ ≤ ((t * (f x).toReal + (1 - t) * (f y).toReal : ℝ) : EReal) :=
        EReal.coe_le_coe htoReal
      _ = (t : EReal) * f x + (1 - t : EReal) * f y := by
        symm
        exact weightedValue_eq_coe_toRealCombo (f := f) hx hy
          (fun z _ ↦ IsProperExtendedRealFunction.ne_bot (f := f) z)
  · intro hseg
    -- Route correction: the reverse implication is rebuilt through `ConvexOn` on the finite-valued
    -- restriction, then transported back via the properness bridge.
    refine (isConvexFunction_iff_convexOnToRealOfProper (f := f)).mpr ?_
    refine ⟨?_, ?_⟩
    · intro x hx y hy a b ha hb hab
      have hab' : 1 - a = b := by
        linarith
      have ht : a ∈ Set.Icc (0 : ℝ) 1 := ⟨ha, by linarith⟩
      have hsegE :
          f (a • x + (1 - a) • y) ≤
            (a : EReal) * f x + (1 - a : EReal) * f y :=
        hseg x hx y hy ht
      have hweighted_eq :
          (a : EReal) * f x + (1 - a : EReal) * f y =
            ((a * (f x).toReal + (1 - a) * (f y).toReal : ℝ) : EReal) :=
        weightedValue_eq_coe_toRealCombo (f := f) hx hy
          (fun z _ ↦ IsProperExtendedRealFunction.ne_bot (f := f) z) (t := a)
      have hweighted_top :
          (a : EReal) * f x + (1 - a : EReal) * f y < ⊤ := by
        rw [hweighted_eq]
        exact EReal.coe_lt_top _
      -- The right-hand side is finite, so the segment point stays in the effective domain.
      have hz :
          a • x + (1 - a) • y ∈ effective_domain f := by
        refine mem_effective_domain.mpr ?_
        exact lt_of_le_of_lt hsegE hweighted_top
      simpa [hab'] using hz
    · intro x hx y hy a b ha hb hab
      have hab' : 1 - a = b := by
        linarith
      have ht : a ∈ Set.Icc (0 : ℝ) 1 := ⟨ha, by linarith⟩
      have hsegE :
          f (a • x + (1 - a) • y) ≤
            (a : EReal) * f x + (1 - a : EReal) * f y :=
        hseg x hx y hy ht
      have hweighted_eq :
          (a : EReal) * f x + (1 - a : EReal) * f y =
            ((a * (f x).toReal + (1 - a) * (f y).toReal : ℝ) : EReal) :=
        weightedValue_eq_coe_toRealCombo (f := f) hx hy
          (fun z _ ↦ IsProperExtendedRealFunction.ne_bot (f := f) z) (t := a)
      have hweighted_ne_top :
          (a : EReal) * f x + (1 - a : EReal) * f y ≠ ⊤ := by
        rw [hweighted_eq]
        exact (EReal.coe_lt_top _).ne
      have hweighted_toReal :
          ((a : EReal) * f x + (1 - a : EReal) * f y).toReal =
            a * (f x).toReal + (1 - a) * (f y).toReal := by
        simpa using! congrArg EReal.toReal hweighted_eq
      have htoReal :
          (f (a • x + (1 - a) • y)).toReal ≤
            a * (f x).toReal + (1 - a) * (f y).toReal :=
        by
          -- Convert the `EReal` Jensen inequality to the real one after normalizing the RHS once.
          simpa [hweighted_toReal] using
            EReal.toReal_le_toReal hsegE
              (IsProperExtendedRealFunction.ne_bot (f := f) _)
              hweighted_ne_top
      simpa [hab'] using htoReal

namespace is_convex_function

/-- A proper convex extended-real-valued function satisfies the two-point Jensen inequality
on its effective domain. -/
theorem segment_ineq [IsProperExtendedRealFunction f] (hf : is_convex_function f)
    {x y : E} (hx : x ∈ effective_domain f) (hy : y ∈ effective_domain f)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    f (t • x + (1 - t) • y) ≤ (t : EReal) * f x + (1 - t : EReal) * f y :=
  (is_convex_function_iff_segment_ineq.mp hf) x hx y hy ht

end is_convex_function

/-- An extended-real-valued function excluding bottom on its effective domain is convex if
and only if its real-valued restriction is convex on that domain. -/
theorem is_convex_function_iff_convexOn_toReal
    (h_ne_bot : ∀ x ∈ effective_domain f, f x ≠ ⊥) :
    is_convex_function f ↔ ConvexOn ℝ (effective_domain f) (fun x ↦ (f x).toReal) := by
  -- Rewrite both notions into convexity of the same epigraph set.
  rw [is_convex_function_iff_convex_real_epigraph, convexOn_iff_convex_epigraph]
  rw [realEpigraph_eq_toRealEpigraphOnEffectiveDomain (f := f) h_ne_bot]

/-- A proper extended-real-valued function is convex if and only if its real-valued restriction
is convex on its effective domain. -/
theorem is_convex_function_iff_convexOn_toReal_of_proper (f : E → EReal)
    [IsProperExtendedRealFunction f] :
    is_convex_function f ↔ ConvexOn ℝ (effective_domain f) (fun x ↦ (f x).toReal) := by
  -- Properness supplies the missing `⊥` exclusion required by the generic bridge.
  simpa using is_convex_function_iff_convexOn_toReal (f := f)
    (fun x _ ↦ IsProperExtendedRealFunction.ne_bot (f := f) x)

/-- If a convex extended-real-valued function never takes the value `-∞` on its effective domain,
then its finite-valued restriction is convex on that domain. -/
theorem convexOn_toReal_of_is_convex_function (hf : is_convex_function f)
    (h_ne_bot : ∀ x ∈ effective_domain f, f x ≠ ⊥) :
    ConvexOn ℝ (effective_domain f) (fun x ↦ (f x).toReal) := by
  -- This is the forward direction of the bridge already proved above.
  exact (is_convex_function_iff_convexOn_toReal (f := f) h_ne_bot).mp hf

/-- If a proper extended-real-valued function is convex, then its finite-valued restriction is
convex on its effective domain. -/
theorem convexOn_toReal_of_is_convex_function_of_proper (f : E → EReal)
    [IsProperExtendedRealFunction f] (hf : is_convex_function f) :
    ConvexOn ℝ (effective_domain f) (fun x ↦ (f x).toReal) := by
  -- Properness turns the generic bridge into a direct equivalence.
  exact (is_convex_function_iff_convexOn_toReal_of_proper (f := f)).mp hf

/-- If an extended-real-valued function is convex, then its effective domain is a convex set. -/
theorem effective_domain_convex_of_is_convex_function (hf : is_convex_function f) :
    Convex ℝ (effective_domain f) := by
  have hf_epi : Convex ℝ (realEpigraph f) := hf
  rw [← fst_image_realEpigraph f]
  simpa only [LinearMap.coe_fst] using hf_epi.linear_image (LinearMap.fst ℝ E ℝ)

/-- The effective domain of a convex extended-real-valued function contains every convex
combination of two of its points with weights in `[0, 1]`. -/
theorem combo_mem_effective_domain_of_is_convex_function (hf : is_convex_function f)
    {x y : E} (hx : x ∈ effective_domain f)
    (hy : y ∈ effective_domain f) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    t • x + (1 - t) • y ∈ effective_domain f := by
  have hconv : Convex ℝ (effective_domain f) :=
    effective_domain_convex_of_is_convex_function hf
  have hsum : t + (1 - t) = 1 := by
    linarith
  -- Apply convexity of the effective domain to the segment coefficients from `ht`.
  exact (convex_iff_add_mem.mp hconv) hx hy ht.1 (sub_nonneg.mpr ht.2) hsum

end

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Subtracting a real linear functional from a convex extended-real-valued function that avoids
bottom preserves convexity. -/
theorem is_convex_function_sub_pairing
    (h : E → EReal) (η : Module.Dual ℝ E)
    (hconvex : is_convex_function h) (h_ne_bot : ∀ z : E, h z ≠ ⊥) :
    is_convex_function (fun z ↦ h z - (η z : EReal)) := by
  have hconvexToReal :
      ConvexOn ℝ (effective_domain h) (fun z ↦ (h z).toReal) :=
    convexOn_toReal_of_is_convex_function hconvex (fun z _ ↦ h_ne_bot z)
  have hpairConcave : ConcaveOn ℝ (effective_domain h) (fun z ↦ η z) := by
    simpa using LinearMap.concaveOn η hconvexToReal.1
  have hshiftConvexToReal :
      ConvexOn ℝ (effective_domain h) (fun z ↦ (h z).toReal - η z) := by
    simpa [Pi.sub_apply] using! hconvexToReal.sub hpairConcave
  have hrewrite :
      Set.EqOn
        (fun z ↦ ((h z - (η z : EReal)).toReal))
        (fun z ↦ (h z).toReal - η z)
        (effective_domain h) := by
    intro z hz
    have hz_top : h z ≠ ⊤ := lt_top_iff_ne_top.mp hz
    simpa [sub_eq_add_neg] using
      (EReal.toReal_add hz_top (h_ne_bot z) (by simp) (by simp :
        (-(η z : EReal)) ≠ ⊥))
  have hshift_ne_bot :
      ∀ z ∈ effective_domain (fun z ↦ h z - (η z : EReal)),
        (fun y ↦ h y - (η y : EReal)) z ≠ ⊥ := by
    intro z hz
    exact sub_pairing_neBot h η h_ne_bot z
  refine
    (is_convex_function_iff_convexOn_toReal hshift_ne_bot).2 ?_
  simpa [effectiveDomain_sub_pairing_eq h η] using
    hshiftConvexToReal.congr hrewrite.symm

end

namespace Function

section

variable {E : Type u} [AddCommMonoid E] [Module ℝ E]

/-- A convex real-valued function remains convex after coercion to `EReal`. -/
theorem toEReal_isConvexFunction
    {ω : E → ℝ} (hω : ConvexOn ℝ Set.univ ω) :
    is_convex_function ω.toEReal := by
  have hne_bot :
      ∀ x ∈ effective_domain ω.toEReal, ω.toEReal x ≠ ⊥ := by
    intro x hx
    simp [Function.toEReal]
  refine (is_convex_function_iff_convexOn_toReal hne_bot).2 ?_
  simpa [effective_domain, Function.toEReal] using hω


end

end Function

open scoped BigOperators
open Set
/-- A finite sum of concave functions is concave on a convex set, including the empty sum. -/
theorem ConcaveOn.finset_sum
    {𝕜 E β ι : Type*} [Semiring 𝕜] [PartialOrder 𝕜]
    [AddCommMonoid E] [SMul 𝕜 E]
    [AddCommMonoid β] [PartialOrder β] [IsOrderedAddMonoid β] [DistribMulAction 𝕜 β]
    {d : Set E} (s : Finset ι) (f : ι → E → β)
    (hd : Convex 𝕜 d) (h : ∀ i ∈ s, ConcaveOn 𝕜 d (f i)) :
    ConcaveOn 𝕜 d (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  revert h
  induction s using Finset.induction_on with
  | empty =>
      intro h
      refine ⟨hd, ?_⟩
      intro x hx y hy a b ha hb hab
      simp
  | @insert i s hi ih =>
      intro h
      have hiConc := h i (Finset.mem_insert_self i s)
      have hsConc := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
      simpa [Finset.sum_insert hi] using! hiConc.add hsConc

/-- A finite nonnegative weighted sum of functions convex on a common convex set is convex
on that set. Convexity of the set also covers the empty sum. -/
theorem ConvexOn.finset_nonneg_weighted_sum
    {𝕜 E β ι : Type*} [CommSemiring 𝕜] [PartialOrder 𝕜]
    [AddCommMonoid E] [SMul 𝕜 E]
    [AddCommMonoid β] [PartialOrder β] [IsOrderedAddMonoid β]
    [Module 𝕜 β] [PosSMulMono 𝕜 β]
    (t : Finset ι) (S : Set E) (f : ι → E → β) (α : ι → 𝕜)
    (hS : Convex 𝕜 S) (hf : ∀ i ∈ t, ConvexOn 𝕜 S (f i)) (hα : ∀ i ∈ t, 0 ≤ α i) :
    ConvexOn 𝕜 S (∑ i ∈ t, α i • f i) := by
  classical
  have hsum :
      ∀ u : Finset ι, (∀ j ∈ u, ConvexOn 𝕜 S (f j)) → (∀ j ∈ u, 0 ≤ α j) →
        ConvexOn 𝕜 S (∑ j ∈ u, α j • f j) := by
    intro u hu hαu
    induction u using Finset.cons_induction_on with
    | empty =>
        rw [Finset.sum_empty]
        change ConvexOn 𝕜 S (fun _ : E ↦ (0 : β))
        exact convexOn_const (0 : β) hS
    | cons j u hj ihu =>
        rw [Finset.forall_mem_cons] at hu hαu
        rw [Finset.sum_cons]
        exact (ConvexOn.smul hαu.1 hu.1).add (ihu hu.2 hαu.2)
  exact hsum t hf hα


section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The line restriction of a convex extended-real-valued function is finite above on the unit
interval whenever both endpoints lie in the effective domain. -/
lemma lineMap_mem_effectiveDomain
    {f : E → EReal} (hf_convex : is_convex_function f) {x y : E}
    (hx : x ∈ effective_domain f) (hy : y ∈ effective_domain f) :
    Set.Icc (0 : ℝ) 1 ⊆ effective_domain (fun t : ℝ ↦ f (AffineMap.lineMap x y t)) := by
  intro t ht
  exact (effective_domain_convex_of_is_convex_function hf_convex).lineMap_mem hx hy ht

/-- A proper convex extended-real-valued function on a finite-dimensional real normed space
has a nonempty relative interior of its effective domain. -/
lemma intrinsicInterior_effectiveDomain_nonempty_of_proper_convex
    [FiniteDimensional ℝ E] {f : E → EReal} (hf_proper : IsProperExtendedRealFunction f)
    (hf_convex : is_convex_function f) :
    (intrinsicInterior ℝ (effective_domain f)).Nonempty := by
  -- Finite-dimensional convex sets with a nonempty effective domain have nonempty relative
  -- interior.
  exact
    Set.Nonempty.intrinsicInterior
      (effective_domain_convex_of_is_convex_function hf_convex)
      hf_proper.effective_domain_nonempty

/-- A convex combination of an effective-domain point and a relative-interior point of that
domain lies in the relative interior when the latter point has positive weight. -/
lemma convexCombo_mem_intrinsicInterior_effectiveDomain
    [FiniteDimensional ℝ E] {f : E → EReal} (hf_convex : is_convex_function f)
    {x z : E} (hx : x ∈ effective_domain f)
    (hz : z ∈ intrinsicInterior ℝ (effective_domain f)) {α : ℝ}
    (hα : α ∈ Set.Ioc (0 : ℝ) 1) :
    (1 - α) • x + α • z ∈ intrinsicInterior ℝ (effective_domain f) := by
  -- Apply the relative-interior line-segment principle with the interior point as the first
  -- endpoint and the effective-domain point as the closure endpoint.
  have hconv := effective_domain_convex_of_is_convex_function hf_convex
  have hx_closure : x ∈ closure (effective_domain f) := subset_closure hx
  have hmem :
      α • z + (1 - α) • x ∈ intrinsicInterior ℝ (effective_domain f) :=
    hconv.combo_intrinsicInterior_closure_mem_intrinsicInterior
      hz hx_closure hα.1 hα.2
  simpa [add_comm, add_left_comm, add_assoc] using hmem

end

section ToRealJensen

variable {E : Type u} [AddCommGroup E] [Module ℝ E] {f : E → EReal}

/-- For a proper convex extended-real-valued function, the real restriction satisfies Jensen's inequality on finite standard-simplex combinations of points in its effective domain. -/
theorem toReal_convex_function_jensen_inequality {k : ℕ} [IsProperExtendedRealFunction f]
    (hf : is_convex_function f) (x : Fin k → E) (hx : ∀ i, x i ∈ effective_domain f)
    (w : standardSimplex ℝ (Fin k)) :
    (f (∑ i, w i • x i)).toReal ≤ ∑ i, w i * (f (x i)).toReal := by
  let hf_toReal := convexOn_toReal_of_is_convex_function_of_proper f hf
  have hJensen :
      (f (∑ i, w i • x i)).toReal ≤ ∑ i, w i • (f (x i)).toReal :=
    hf_toReal.map_sum_le
      (fun i _ ↦ standardSimplex.zero_le w i) (standardSimplex.sum_eq_one w) (fun i _ ↦ hx i)
  simpa [smul_eq_mul] using hJensen

end ToRealJensen

section

variable {E : Type u} [AddCommMonoid E] [Module ℝ E] {f : E → EReal}

omit [AddCommMonoid E] [Module ℝ E] in
/-- A positive simplex weight on a point outside the effective domain forces its weighted value to be `⊤`. -/
private theorem weightedValue_eq_top_of_notMemEffectiveDomain {k : ℕ}
    (x : Fin k → E) (w : standardSimplex ℝ (Fin k)) {i : Fin k}
    (hx : x i ∉ effective_domain f) (hwi : 0 < w i) :
    w i * f (x i) = ⊤ := by
  have htop : f (x i) = ⊤ := by
    rw [mem_effective_domain] at hx
    exact le_antisymm le_top (le_of_not_gt hx)
  -- Outside the effective domain, the function value is `⊤`, and a positive real weight preserves it.
  calc
    w i * f (x i) = (w i : EReal) * ⊤ := by rw [htop]
    _ = ⊤ := by simpa using EReal.coe_mul_top_of_pos hwi

omit [AddCommMonoid E] [Module ℝ E] in
/-- If a point outside the effective domain receives nonzero weight, the weighted extended-real sum is `⊤`. -/
private theorem weightedValueSum_eq_top_of_exists_notMemEffectiveDomain {k : ℕ}
    (h_ne_bot : ∀ z, f z ≠ ⊥) (x : Fin k → E) (w : standardSimplex ℝ (Fin k))
    (hbad : ∃ i, x i ∉ effective_domain f ∧ w i ≠ 0) :
    ∑ i, w i * f (x i) = ⊤ := by
  classical
  obtain ⟨i, hi_dom, hi_ne_zero⟩ := hbad
  have hi_pos : 0 < w i := lt_of_le_of_ne (standardSimplex.zero_le w i) hi_ne_zero.symm
  have hi_top : w i * f (x i) = ⊤ :=
    weightedValue_eq_top_of_notMemEffectiveDomain (f := f) x w hi_dom hi_pos
  have htail_ne_bot :
      Finset.sum (Finset.univ.erase i) (fun j ↦ w j * f (x j)) ≠ ⊥ := by
    intro hsum_bot
    have hsum_bot' :
        ∃ j ∈ Finset.univ.erase i, w j * f (x j) = ⊥ := by
      exact (WithBot.sum_eq_bot_iff).mp hsum_bot
    obtain ⟨j, hj_mem, hj_bot⟩ := hsum_bot'
    have hj_nonneg : (0 : EReal) ≤ (w j : EReal) := EReal.coe_nonneg.mpr (standardSimplex.zero_le w j)
    have hj_term_ne_bot : w j * f (x j) ≠ ⊥ := by
      simpa using
        (EReal.mul_ne_bot (w j) (f (x j))).2
          ⟨Or.inl (by simp), Or.inr (h_ne_bot _), Or.inl (by simp), Or.inl hj_nonneg⟩
    exact hj_term_ne_bot hj_bot
  -- Isolate the offending top term and use that the remaining finite sum cannot be `⊥`.
  calc
    ∑ j, w j * f (x j) =
        Finset.sum (Finset.univ.erase i) (fun j ↦ w j * f (x j)) + w i * f (x i) := by
      simpa using
        (Finset.sum_erase_add Finset.univ (fun j ↦ w j * f (x j)) (Finset.mem_univ i)).symm
    _ = Finset.sum (Finset.univ.erase i) (fun j ↦ w j * f (x j)) + ⊤ := by rw [hi_top]
    _ = ⊤ := EReal.add_top_of_ne_bot htail_ne_bot

omit [AddCommMonoid E] [Module ℝ E] in
/-- If every point outside the effective domain has zero weight, the weights on the effective-domain support sum to `1`. -/
private theorem sum_weights_filter_effectiveDomain_eq_one {k : ℕ}
    (x : Fin k → E) (w : standardSimplex ℝ (Fin k))
    (hzero : ∀ i, ¬ f (x i) < ⊤ → w i = 0) :
    Finset.sum (Finset.univ.filter (fun i ↦ f (x i) < ⊤)) w = 1 := by
  have hcompl :
      Finset.sum (Finset.univ.filter (fun i ↦ ¬ f (x i) < ⊤)) w = 0 := by
    refine Finset.sum_eq_zero ?_
    intro i hi
    exact hzero i (Finset.mem_filter.mp hi).2
  -- Split the simplex sum into the effective-domain support and its zero-weight complement.
  calc
    Finset.sum (Finset.univ.filter (fun i ↦ f (x i) < ⊤)) w =
        Finset.sum (Finset.univ.filter (fun i ↦ f (x i) < ⊤)) w +
          Finset.sum (Finset.univ.filter (fun i ↦ ¬ f (x i) < ⊤)) w := by
      rw [hcompl, add_zero]
    _ = Finset.sum Finset.univ w := by
      simpa using
        (Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun i ↦ f (x i) < ⊤) w)
    _ = 1 := standardSimplex.sum_eq_one w

omit [AddCommMonoid E] [Module ℝ E] in
/-- On the effective domain, a weighted extended-real term is the coercion of the corresponding weighted real `toReal` value. -/
private theorem erealWeightedTerm_eq_coe_mul_toReal_of_memEffectiveDomain
    (h_ne_bot : ∀ z, f z ≠ ⊥) {y : E} (hy : y ∈ effective_domain f) {t : ℝ} :
    t * f y = ((t * (f y).toReal : ℝ) : EReal) := by
  have hy_top : f y ≠ ⊤ := ne_of_lt (mem_effective_domain.mp hy)
  -- On the effective domain, replace the `EReal` value by its real coercion and multiply in `ℝ`.
  calc
    t * f y = (t : EReal) * (((f y).toReal : ℝ) : EReal) := by
      rw [EReal.coe_toReal hy_top (h_ne_bot y)]
    _ = ((t * (f y).toReal : ℝ) : EReal) := by
      rw [← EReal.coe_mul]

omit [AddCommMonoid E] [Module ℝ E] in
/-- On a finite effective-domain support, the weighted extended-real sum is the coercion of the corresponding real sum of `toReal` values. -/
private theorem erealWeightedSum_eq_coe_sum_toReal_of_memEffectiveDomain {k : ℕ}
    (s : Finset (Fin k)) (x : Fin k → E) (a : Fin k → ℝ) (h_ne_bot : ∀ z, f z ≠ ⊥)
    (hs : ∀ i ∈ s, x i ∈ effective_domain f) :
    Finset.sum s (fun i ↦ a i * f (x i)) =
      ((Finset.sum s (fun i ↦ a i * (f (x i)).toReal) : ℝ) : EReal) := by
  classical
  revert hs
  refine Finset.induction_on s ?_ ?_
  · intro _hs
    simp
  · intro i s hi ih hs_mem
    have hi_mem : x i ∈ effective_domain f := hs_mem i (by simp [hi])
    have hs_tail : ∀ j ∈ s, x j ∈ effective_domain f := by
      intro j hj
      exact hs_mem j (by simp [hj])
    -- Normalize the head term and then apply the inductive hypothesis on the tail.
    calc
      Finset.sum (insert i s) (fun j ↦ a j * f (x j)) =
          a i * f (x i) + Finset.sum s (fun j ↦ a j * f (x j)) := by
        simp [hi]
      _ = ((a i * (f (x i)).toReal : ℝ) : EReal) +
            ((Finset.sum s (fun j ↦ a j * (f (x j)).toReal) : ℝ) : EReal) := by
        rw [erealWeightedTerm_eq_coe_mul_toReal_of_memEffectiveDomain (f := f) h_ne_bot hi_mem,
          ih hs_tail]
      _ = ((a i * (f (x i)).toReal + Finset.sum s (fun j ↦ a j * (f (x j)).toReal) : ℝ) :
            EReal) := by
        rw [← EReal.coe_add]
      _ = ((Finset.sum (insert i s) (fun j ↦ a j * (f (x j)).toReal) : ℝ) : EReal) := by
        simp [hi]

-- Proof sketch: use the convexity of the real epigraph from `hf` and show that the convex
-- combination of the points `(x i, f (x i))` with weights `λ` again belongs to the epigraph. The
-- source convention for extended-real-valued functions excludes `-∞`, so the Lean statement keeps
-- the corresponding side condition `h_ne_bot`. The first coordinate is `∑ i, λ i • x i`, while
-- the second coordinate is `∑ i, λ i * f (x i)`, giving the desired inequality.
/-- Jensen's inequality for a convex extended-real-valued function whose values exclude `-∞`, over a finite standard simplex. -/
theorem convex_function_jensen_inequality {k : ℕ} (hf : is_convex_function f)
    (h_ne_bot : ∀ z, f z ≠ ⊥) (x : Fin k → E) (w : standardSimplex ℝ (Fin k)) :
    f (∑ i, w i • x i) ≤ ∑ i, w i * f (x i) := by
  classical
  by_cases hbad : ∃ i, x i ∉ effective_domain f ∧ w i ≠ 0
  · have htop : ∑ i, w i * f (x i) = ⊤ :=
      weightedValueSum_eq_top_of_exists_notMemEffectiveDomain (f := f) h_ne_bot x w hbad
    -- A positive weight outside the effective domain makes the right-hand side equal to `⊤`.
    simpa [htop] using (le_top : f (∑ i, w i • x i) ≤ ⊤)
  · let s : Finset (Fin k) := Finset.univ.filter (fun i ↦ f (x i) < ⊤)
    have hzero : ∀ i, x i ∉ effective_domain f → w i = 0 := by
      intro i hi
      by_contra hwi
      exact hbad ⟨i, hi, hwi⟩
    have hzero_lt : ∀ i, ¬ f (x i) < ⊤ → w i = 0 := by
      intro i hi
      exact hzero i (by simpa [mem_effective_domain] using hi)
    have hsum : Finset.sum s w = 1 :=
      sum_weights_filter_effectiveDomain_eq_one (f := f) x w hzero_lt
    -- Local instance justification (proof-local temporary data): this theorem needs additive inverses only for the finite-sum convexity proof, while the public statement keeps the original monoid assumptions.
    letI := Module.addCommMonoidToAddCommGroup (R := ℝ) (M := E)
    have hconv :
        ConvexOn ℝ (effective_domain f) (fun z ↦ (f z).toReal) :=
      convexOn_toReal_of_is_convex_function hf (fun z _ ↦ h_ne_bot z)
    have hnonneg : ∀ i ∈ s, 0 ≤ w i := by
      intro i _hi
      exact standardSimplex.zero_le w i
    have hmem : ∀ i ∈ s, x i ∈ effective_domain f := by
      intro i hi
      simpa [s, mem_effective_domain] using (Finset.mem_filter.mp hi).2
    have hbary_mem : Finset.sum s (fun i ↦ w i • x i) ∈ effective_domain f :=
      by
        simpa using
          (Convex.sum_mem (s := effective_domain f) (t := s) (w := w) (z := x) hconv.1
            hnonneg hsum hmem)
    have hJensen :
        (f (Finset.sum s (fun i ↦ w i • x i))).toReal ≤
          Finset.sum s (fun i ↦ w i * (f (x i)).toReal) := by
      -- Jensen now applies on the filtered support where every point lies in the effective domain.
      simpa [smul_eq_mul] using hconv.map_sum_le hnonneg hsum hmem
    have hpoint_compl :
        Finset.sum (Finset.univ.filter (fun i ↦ ¬ f (x i) < ⊤)) (fun i ↦ w i • x i) = 0 := by
      exact Finset.sum_eq_zero fun i hi ↦ by
        rw [hzero_lt i (Finset.mem_filter.mp hi).2, zero_smul]
    have hpoint_top :
        Finset.sum (Finset.univ.filter (fun i ↦ f (x i) = ⊤)) (fun i ↦ w i • x i) = 0 := by
      simpa [not_lt] using hpoint_compl
    have hpoint :
        ∑ i, w i • x i = Finset.sum s (fun i ↦ w i • x i) := by
      -- The indices outside the effective domain carry zero weight in the good branch.
      calc
        ∑ i, w i • x i =
            Finset.sum s (fun i ↦ w i • x i) +
              Finset.sum (Finset.univ.filter (fun i ↦ ¬ f (x i) < ⊤)) (fun i ↦ w i • x i) := by
          simpa [s] using
            (Finset.sum_filter_add_sum_filter_not Finset.univ
              (fun i ↦ f (x i) < ⊤) (fun i ↦ w i • x i)).symm
        _ = Finset.sum s (fun i ↦ w i • x i) := by simpa [hpoint_top, not_lt]
    have hvalue_compl :
        Finset.sum (Finset.univ.filter (fun i ↦ ¬ f (x i) < ⊤)) (fun i ↦ w i * f (x i)) = 0 := by
      refine Finset.sum_eq_zero ?_
      intro i hi
      simpa [hzero_lt i (Finset.mem_filter.mp hi).2]
    have hvalue_top :
        Finset.sum (Finset.univ.filter (fun i ↦ f (x i) = ⊤)) (fun i ↦ w i * f (x i)) = 0 := by
      simpa [not_lt] using hvalue_compl
    have hvalue :
        ∑ i, w i * f (x i) = Finset.sum s (fun i ↦ w i * f (x i)) := by
      -- The weighted-value sum has the same support reduction as the point sum.
      calc
        ∑ i, w i * f (x i) =
            Finset.sum s (fun i ↦ w i * f (x i)) +
              Finset.sum (Finset.univ.filter (fun i ↦ ¬ f (x i) < ⊤)) (fun i ↦ w i * f (x i)) := by
          simpa [s] using
            (Finset.sum_filter_add_sum_filter_not Finset.univ
              (fun i ↦ f (x i) < ⊤) (fun i ↦ w i * f (x i))).symm
        _ = Finset.sum s (fun i ↦ w i * f (x i)) := by simpa [hvalue_top, not_lt]
    have hleft :
        ((f (Finset.sum s (fun i ↦ w i • x i))).toReal : EReal) =
          f (Finset.sum s (fun i ↦ w i • x i)) := by
      exact EReal.coe_toReal (ne_of_lt (mem_effective_domain.mp hbary_mem))
        (h_ne_bot (Finset.sum s (fun i ↦ w i • x i)))
    have hright :
        Finset.sum s (fun i ↦ w i * f (x i)) =
          ((Finset.sum s (fun i ↦ w i * (f (x i)).toReal) : ℝ) : EReal) :=
      erealWeightedSum_eq_coe_sum_toReal_of_memEffectiveDomain (f := f) s x w h_ne_bot hmem
    have hJensenEReal :
        f (Finset.sum s (fun i ↦ w i • x i)) ≤ Finset.sum s (fun i ↦ w i * f (x i)) := by
      have hcoe :
          ((f (Finset.sum s (fun i ↦ w i • x i))).toReal : EReal) ≤
            ((Finset.sum s (fun i ↦ w i * (f (x i)).toReal) : ℝ) : EReal) := by
        exact_mod_cast hJensen
      -- Convert the real Jensen inequality back to the extended-real statement on the same support.
      calc
        f (Finset.sum s (fun i ↦ w i • x i)) =
            ((f (Finset.sum s (fun i ↦ w i • x i))).toReal : EReal) := by
          symm
          exact hleft
        _ ≤ ((Finset.sum s (fun i ↦ w i * (f (x i)).toReal) : ℝ) : EReal) := hcoe
        _ = Finset.sum s (fun i ↦ w i * f (x i)) := hright.symm
    -- Rewrite the filtered-support inequality back to the original simplex sums.
    calc
      f (∑ i, w i • x i) = f (Finset.sum s (fun i ↦ w i • x i)) := by rw [hpoint]
      _ ≤ Finset.sum s (fun i ↦ w i * f (x i)) := hJensenEReal
      _ = ∑ i, w i * f (x i) := by rw [← hvalue]

end

section

variable {X : Type*}

/-- A point of the effective domain admits a real epigraph height. -/
private lemma exists_real_ge_of_mem_effective_domain (g : X → EReal) {x : X}
    (hx : x ∈ effective_domain g) :
    ∃ ξ : ℝ, g x ≤ (ξ : EReal) := by
  -- Domain membership means exactly that `g x` lies strictly below `⊤`.
  rw [mem_effective_domain] at hx
  rcases EReal.lt_iff_exists_real_btwn.mp hx with ⟨ξ, hξ, _⟩
  exact ⟨ξ, le_of_lt hξ⟩

/-- A finite-above non-`⊥` value yields a canonical real epigraph
point via `toReal`. -/
private lemma mem_realEpigraph_toReal_of_mem_effective_domain_of_ne_bot
    (g : X → EReal) {x : X} (hx : x ∈ effective_domain g) (hbot : g x ≠ ⊥) :
    (x, (g x).toReal) ∈ realEpigraph g := by
  -- The `toReal` coordinate lands exactly at `g x` once both infinities are excluded.
  have htop : g x ≠ ⊤ := mem_effective_domain_iff_ne_top.mp hx
  simp [mem_realEpigraph, EReal.coe_toReal htop hbot]

variable [AddCommGroup X] [Module ℝ X]

/-- If the left endpoint has value `⊥`, convexity of the epigraph
pushes every strict convex combination with a finite point back to `⊥`. -/
private lemma combo_value_eq_bot_of_left_bot_of_convex_realEpigraph
    (g : X → EReal) (hconv : Convex ℝ (realEpigraph g)) {x y : X} (hgx : g x = ⊥)
    (hy : y ∈ effective_domain g) {α : ℝ} (hα : 0 < α) (hα_lt_one : α < 1) :
    g (α • x + (1 - α) • y) = ⊥ := by
  -- When the left endpoint is `⊥`, use arbitrary real heights above it and
  -- drive the convex-combination height below every prescribed real bound.
  refine (EReal.eq_bot_iff_forall_lt _).2 ?_
  intro r
  rcases exists_real_ge_of_mem_effective_domain g hy with ⟨ξ, hξ⟩
  let η : ℝ := (r - (1 - α) * ξ) / α - 1
  have hx_mem : (x, η) ∈ realEpigraph g := by
    -- Any real ordinate lies above `⊥`.
    rw [mem_realEpigraph, hgx]
    simp
  have hy_mem : (y, ξ) ∈ realEpigraph g := by
    -- The domain witness gives a genuine real-height epigraph point at `y`.
    simpa [mem_realEpigraph] using hξ
  have hβ : 0 < 1 - α := sub_pos.mpr hα_lt_one
  have hcombo_mem :
      (α • (x, η) + (1 - α) • (y, ξ)) ∈ realEpigraph g := by
    -- Convexity propagates membership to the strict convex combination.
    exact (convex_iff_forall_pos.mp hconv) hx_mem hy_mem hα hβ (by ring)
  have hcombo_le :
      g (α • x + (1 - α) • y) ≤ ((α * η + (1 - α) * ξ : ℝ) : EReal) := by
    -- Rewrite product-space convexity into the scalar Jensen inequality.
    exact mem_realEpigraph.mp hcombo_mem
  have hη_eq : α * η + (1 - α) * ξ = r - α := by
    -- The chosen `η` makes the combined height exactly `r - α`.
    dsimp [η]
    field_simp [hα.ne']
    ring
  have hheight_lt : ((α * η + (1 - α) * ξ : ℝ) : EReal) < (r : EReal) := by
    -- Since `α > 0`, the height `r - α` lies strictly below `r`.
    rw [hη_eq]
    exact EReal.coe_lt_coe_iff.mpr (sub_lt_self _ hα)
  exact lt_of_le_of_lt hcombo_le hheight_lt

/-- The real epigraph of an extended-real-valued function is convex exactly when the strict
Jensen inequality holds between any two points of its effective domain, including points where
the function takes the value −∞. -/
theorem convex_realEpigraph_iff_jensen_on_effective_domain (g : X → EReal) :
    Convex ℝ (realEpigraph g) ↔
      ∀ ⦃x y : X⦄, x ∈ effective_domain g → y ∈ effective_domain g → ∀ ⦃α : ℝ⦄, 0 < α → α < 1 →
        g (α • x + (1 - α) • y) ≤
          (α : EReal) * g x + (((1 - α : ℝ) : EReal) * g y) := by
  constructor
  · intro hconv x y hx hy α hα hα_lt_one
    by_cases hgx : g x = ⊥
    · -- If the left endpoint is `⊥`, the whole strict segment value is forced to `⊥`.
      have hcombo_bot :
          g (α • x + (1 - α) • y) = ⊥ :=
        combo_value_eq_bot_of_left_bot_of_convex_realEpigraph g hconv hgx hy hα hα_lt_one
      have hαE : 0 < (α : EReal) := EReal.coe_pos.mpr hα
      rw [hcombo_bot, hgx, EReal.mul_bot_of_pos hαE, EReal.bot_add]
    · by_cases hgy : g y = ⊥
      · -- Swap the two endpoints to reduce to the previous `⊥` case.
        have hcombo_bot_swapped :
            g ((1 - α) • y + (1 - (1 - α)) • x) = ⊥ :=
          combo_value_eq_bot_of_left_bot_of_convex_realEpigraph g hconv hgy hx
            (sub_pos.mpr hα_lt_one) (by linarith)
        have hrewrite : 1 - (1 - α) = α := by ring
        have hcombo_bot :
            g (α • x + (1 - α) • y) = ⊥ := by
          simpa [hrewrite, add_comm, add_left_comm, add_assoc] using hcombo_bot_swapped
        have hβE : 0 < ((1 - α : ℝ) : EReal) := EReal.coe_pos.mpr (sub_pos.mpr hα_lt_one)
        rw [hcombo_bot, hgy, EReal.mul_bot_of_pos hβE, EReal.add_bot]
      · -- Once both endpoint values are finite real numbers, the usual `toReal` argument works.
        have hx_mem : (x, (g x).toReal) ∈ realEpigraph g :=
          mem_realEpigraph_toReal_of_mem_effective_domain_of_ne_bot g hx hgx
        have hy_mem : (y, (g y).toReal) ∈ realEpigraph g :=
          mem_realEpigraph_toReal_of_mem_effective_domain_of_ne_bot g hy hgy
        have hβ : 0 < 1 - α := sub_pos.mpr hα_lt_one
        have hcombo_mem :
            (α • (x, (g x).toReal) + (1 - α) • (y, (g y).toReal)) ∈ realEpigraph g := by
          -- Convexity of the epigraph yields the combined real-height point.
          exact (convex_iff_forall_pos.mp hconv) hx_mem hy_mem hα hβ (by ring)
        have hcombo_le :
            g (α • x + (1 - α) • y) ≤
              ((α * (g x).toReal + (1 - α) * (g y).toReal : ℝ) : EReal) := by
          -- Expand the product-space convex combination into the desired coordinates.
          exact mem_realEpigraph.mp hcombo_mem
        have hxtop : g x ≠ ⊤ := mem_effective_domain_iff_ne_top.mp hx
        have hytop : g y ≠ ⊤ := mem_effective_domain_iff_ne_top.mp hy
        calc
          g (α • x + (1 - α) • y)
              ≤ ((α * (g x).toReal + (1 - α) * (g y).toReal : ℝ) : EReal) := hcombo_le
          _ = (α : EReal) * g x + (((1 - α : ℝ) : EReal) * g y) := by
            rw [EReal.coe_add, EReal.coe_mul, EReal.coe_mul, EReal.coe_toReal hxtop hgx,
              EReal.coe_toReal hytop hgy]
  · intro hJ
    refine (convex_iff_forall_pos).2 ?_
    intro p hp q hq a b ha hb hab
    rcases p with ⟨x, ξ⟩
    rcases q with ⟨y, η⟩
    have hx : x ∈ effective_domain g := mem_effective_domain_of_mem_realEpigraph hp
    have hy : y ∈ effective_domain g := mem_effective_domain_of_mem_realEpigraph hq
    have ha_lt_one : a < 1 := by nlinarith
    have hb_eq : b = 1 - a := by nlinarith
    have haE : 0 < (a : EReal) := EReal.coe_pos.mpr ha
    have hbE : 0 < (b : EReal) := EReal.coe_pos.mpr hb
    have hJxy :
        g (a • x + b • y) ≤ (a : EReal) * g x + ((b : EReal) * g y) := by
      -- Rewrite the second coefficient to fit the Jensen hypothesis.
      simpa [hb_eq] using hJ hx hy ha ha_lt_one
    have hx_le :
        (a : EReal) * g x ≤ (a : EReal) * (ξ : EReal) :=
      mul_le_mul_of_nonneg_left (mem_realEpigraph.mp hp) haE.le
    have hy_le :
        (b : EReal) * g y ≤ (b : EReal) * (η : EReal) :=
      mul_le_mul_of_nonneg_left (mem_realEpigraph.mp hq) hbE.le
    have hsum_le :
        (a : EReal) * g x + (b : EReal) * g y ≤
          (a : EReal) * (ξ : EReal) + (b : EReal) * (η : EReal) :=
      add_le_add hx_le hy_le
    have hfinal :
        g (a • x + b • y) ≤ ((a * ξ + b * η : ℝ) : EReal) := by
      -- Compare the Jensen upper bound with the chosen epigraph heights.
      calc
        g (a • x + b • y)
            ≤ (a : EReal) * g x + (b : EReal) * g y := hJxy
        _ ≤ (a : EReal) * (ξ : EReal) + (b : EReal) * (η : EReal) := hsum_le
        _ = ((a * ξ + b * η : ℝ) : EReal) := by
          rw [← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add]
    -- This is exactly the epigraph condition for the convex combination point.
    exact mem_realEpigraph.mpr hfinal

end
