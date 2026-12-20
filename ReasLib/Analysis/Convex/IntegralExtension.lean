/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Jensen
public import ReasLib.MeasureTheory.Integral.Primitive
public import ReasLib.Analysis.Calculus.ERealDirectionalDerivative
public import ReasLib.Analysis.Convex.DirectionalDerivative.EReal
public import ReasLib.Analysis.Convex.FunctionClosure
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Order.Interval.Set.ProjIcc
import Mathlib.Topology.Sequences
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Convex extensions of integral primitives

The interval integral from a fixed lower endpoint `α` defines a real
primitive on `[α, +∞)`. Extending it by `+∞` below `α` gives an
extended-real function with effective domain `[α, +∞)`. A monotone
integrand gives a convex real epigraph, and a strictly increasing
integrand gives a strictly convex extended function.

For a monotone extended-real profile, the oriented interval integral from a finite
base point takes the value `+∞` whenever the profile is infinite in the open interval
or its real projection fails to be interval integrable. In one coordinate this
primitive is closed convex, vanishes at the base point, and has extended left and
right derivatives that bound the profile from below and above, respectively.

## References

* Heinz H. Bauschke and Patrick L. Combettes, *Convex Analysis and Monotone Operator Theory in
  Hilbert Spaces*, Chapter 8, for the half-line extension of a real primitive.
-/

public section

namespace ERealFunction

/-- The `]-∞,+∞]`-valued extension of `x ↦ ∫ t in α..x, ψ t` that equals `+∞` on `(-∞, α)`. -/
@[expose] noncomputable def integralIciExtension (ψ : ℝ → ℝ) (α : ℝ) : ℝ → Set.Ioi (⊥ : EReal) :=
  fun x ↦
    if α ≤ x then
      ⟨((∫ t in α..x, ψ t : ℝ) : EReal), EReal.bot_lt_coe _⟩
    else
      ⟨(⊤ : EReal), Set.mem_Ioi.mpr bot_lt_top⟩

/-- On the half-line `[α, +∞)`, `integralIciExtension ψ α` is the interval integral of `ψ`. -/
-- Proof sketch: unfold `integralIciExtension`; the branch condition `α ≤ x` selects the integral
-- branch, and the coercion from the subtype `Set.Ioi (⊥ : EReal)` to `EReal` removes the proof
-- field.
@[simp] theorem integralIciExtension_apply_of_le (ψ : ℝ → ℝ) {α x : ℝ} (h : α ≤ x) :
    (integralIciExtension ψ α x : EReal) = ((∫ t in α..x, ψ t : ℝ) : EReal) := by
  -- The lower-half-line condition selects the integral branch of the definition.
  simp [integralIciExtension, h]

/-- On `(-∞, α)`, `integralIciExtension ψ α` takes the value `+∞`. -/
-- Proof sketch: unfold `integralIciExtension`; the hypothesis `x < α` forces the `else` branch,
-- whose value is definitionally `⊤` after coercing the subtype value back to `EReal`.
@[simp] theorem integralIciExtension_apply_of_lt (ψ : ℝ → ℝ) {α x : ℝ} (h : x < α) :
    (integralIciExtension ψ α x : EReal) = ⊤ := by
  -- The strict inequality rules out the integral branch, so the extension equals `+∞`.
  simp [integralIciExtension, not_le.mpr h]

/-- The effective domain of `integralIciExtension ψ α` is exactly the
half-line `[α, +∞)`. -/
@[simp] theorem integralIciExtension_lt_top_iff (ψ : ℝ → ℝ) {α x : ℝ} :
    ((integralIciExtension ψ α x : EReal) < ⊤) ↔ α ≤ x := by
  constructor
  · intro hx
    by_contra hαx
    -- Outside the half-line the extension is `+∞`, contradicting finiteness.
    rw [integralIciExtension_apply_of_lt ψ (lt_of_not_ge hαx)] at hx
    exact lt_irrefl _ hx
  · intro hαx
    -- On `[α, +∞)`, the value is a finite real integral.
    rw [integralIciExtension_apply_of_le ψ hαx]
    exact EReal.coe_lt_top _

/-- For a monotone real function `ψ`, the extension of its primitive from `α` by `+∞`
below `α` has a convex real-height epigraph. -/
theorem convex_realEpigraph_integralIciExtension (ψ : ℝ → ℝ) (α : ℝ) (hψ : Monotone ψ) :
    Convex ℝ (realEpigraph fun x : ℝ ↦ (integralIciExtension ψ α x : EReal)) := by
  refine (convex_epigraph_iff_jensen_on_dom
    (fun x : ℝ ↦ (integralIciExtension ψ α x : EReal))).2 ?_
  intro x y hx hy t ht0 ht1
  have hxα : α ≤ x := (integralIciExtension_lt_top_iff ψ).mp (mem_effective_domain.mp hx)
  have hyα : α ≤ y := (integralIciExtension_lt_top_iff ψ).mp (mem_effective_domain.mp hy)
  have ht : t + (1 - t) = 1 := by rw [add_comm, sub_add_cancel]
  have hzα : α ≤ t • x + (1 - t) • y :=
    (convex_Ici (𝕜 := ℝ) α) hxα hyα ht0.le (sub_nonneg.mpr ht1.le) ht
  rw [integralIciExtension_apply_of_le ψ hzα, integralIciExtension_apply_of_le ψ hxα,
    integralIciExtension_apply_of_le ψ hyα]
  simpa only [smul_eq_mul, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff] using
    intervalIntegral.primitive_jensen_le_from ψ α x y t hψ ht0.le ht1.le

/-- For a strictly increasing real function `ψ`, the extension of its primitive from `α`
by `+∞` below `α` is strictly convex on its effective domain `[α, +∞)`. -/
theorem strictlyConvex_integralIciExtension (ψ : ℝ → ℝ) (α : ℝ) (hψ : StrictMono ψ) :
    StrictlyConvex (integralIciExtension ψ α) := by
  intro x hx y hy hxy t ht0 ht1
  have hxα : α ≤ x := (integralIciExtension_lt_top_iff ψ).mp (mem_effectiveDomain_iff.mp hx)
  have hyα : α ≤ y := (integralIciExtension_lt_top_iff ψ).mp (mem_effectiveDomain_iff.mp hy)
  have ht : t + (1 - t) = 1 := by rw [add_comm, sub_add_cancel]
  have hzα : α ≤ t • x + (1 - t) • y :=
    (convex_Ici (𝕜 := ℝ) α) hxα hyα ht0.le (sub_nonneg.mpr ht1.le) ht
  have hcoef : (1 - (t : EReal)) = ((1 - t : ℝ) : EReal) := by
    rw [EReal.coe_sub, EReal.coe_one]
  rw [integralIciExtension_apply_of_le ψ hzα, integralIciExtension_apply_of_le ψ hxα,
    integralIciExtension_apply_of_le ψ hyα]
  simpa only [smul_eq_mul, hcoef, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_lt_coe_iff] using
    intervalIntegral.primitive_jensen_lt_from ψ α x y t hψ hxy ht0 ht1

/-- The set of points where the extended-real profile `φ` takes a finite value. -/
@[expose] def finiteProfileSet (φ : ℝ → EReal) : Set ℝ :=
  {x | φ x ≠ ⊤ ∧ φ x ≠ ⊥}

/-- The oriented interval-integral primitive from `a` of the real projection of `φ`.
At `x` it equals `+∞` if the profile fails to be finite on the unordered open
interval between `a` and `x` or its real projection is not interval integrable there. -/
@[expose] noncomputable def intervalIntegralPrimitive (φ : ℝ → EReal) (a : ℝ) : ℝ → EReal := by
  classical
  exact fun x ↦
    if _hFiniteOpen : ∀ t ∈ Set.uIoo a x, φ t ≠ ⊤ ∧ φ t ≠ ⊥ then
      if _hInt : IntervalIntegrable (fun t : ℝ ↦ (φ t).toReal) MeasureTheory.volume a x then
        ((∫ t in a..x, (φ t).toReal : ℝ) : EReal)
      else ⊤
    else ⊤

/-- The interval-integral primitive evaluated at the unique coordinate of a point of
`Fin 1 → ℝ`. -/
@[expose] noncomputable def intervalIntegralPrimitiveFinOne (φ : ℝ → EReal) (a : ℝ) :
    (Fin 1 → ℝ) → EReal :=
  fun u ↦ intervalIntegralPrimitive φ a (u 0)

/-- A monotone extended-real profile is finite throughout the unordered closed interval
between two points where it is finite. -/
theorem mem_finiteProfileSet_of_mem_uIcc (φ : ℝ → EReal) (hmono : Monotone φ)
    {x y z : ℝ} (hx : x ∈ finiteProfileSet φ) (hy : y ∈ finiteProfileSet φ)
    (hz : z ∈ Set.uIcc x y) : z ∈ finiteProfileSet φ := by
  have between {l u : ℝ} (hl : l ∈ finiteProfileSet φ) (hu : u ∈ finiteProfileSet φ)
      (hz' : z ∈ Set.Icc l u) : z ∈ finiteProfileSet φ :=
    ⟨ne_of_lt ((hmono hz'.2).trans_lt (lt_top_iff_ne_top.mpr hu.1)),
      ne_of_gt ((bot_lt_iff_ne_bot.mpr hl.2).trans_le (hmono hz'.1))⟩
  rcases le_total x y with hxy | hyx
  · exact between hx hy (Set.uIcc_of_le hxy ▸ hz)
  · exact between hy hx (Set.uIcc_of_ge hyx ▸ hz)

/-- The real projection of a monotone extended-real profile is monotone on every unordered
closed interval with finite profile values at its endpoints. -/
theorem monotoneOn_toReal_uIcc_of_finite (φ : ℝ → EReal) (hmono : Monotone φ)
    {x y : ℝ} (hx : x ∈ finiteProfileSet φ) (hy : y ∈ finiteProfileSet φ) :
    MonotoneOn (fun t : ℝ ↦ (φ t).toReal) (Set.uIcc x y) := by
  intro u hu v hv huv
  exact EReal.toReal_le_toReal (hmono huv)
    (mem_finiteProfileSet_of_mem_uIcc φ hmono hx hy hu).2
    (mem_finiteProfileSet_of_mem_uIcc φ hmono hx hy hv).1

/-- Between two points with finite values of a monotone profile, the guarded primitive
equals the oriented integral of the real projection. -/
theorem intervalIntegralPrimitive_eq_integral_of_finite (φ : ℝ → EReal) (a x : ℝ)
    (hmono : Monotone φ) (ha : a ∈ finiteProfileSet φ) (hx : x ∈ finiteProfileSet φ) :
    intervalIntegralPrimitive φ a x = ((∫ t in a..x, (φ t).toReal : ℝ) : EReal) := by
  have hFiniteOpen : ∀ t ∈ Set.uIoo a x, φ t ≠ ⊤ ∧ φ t ≠ ⊥ :=
    fun t ht ↦ mem_finiteProfileSet_of_mem_uIcc φ hmono ha hx (Set.uIoo_subset_uIcc_self ht)
  have hInt : IntervalIntegrable (fun t : ℝ ↦ (φ t).toReal) MeasureTheory.volume a x :=
    (monotoneOn_toReal_uIcc_of_finite φ hmono ha hx).intervalIntegrable
  simp only [intervalIntegralPrimitive, dite_eq_left hFiniteOpen, dite_eq_left hInt]

/-- For a monotone profile finite at the basepoint `a` and at `x` and `y`, the primitive
increment from `x` to `y` equals the oriented interval integral of the real profile. -/
theorem intervalIntegralPrimitive_sub_eq_integral
    (φ : ℝ → EReal) (a x y : ℝ) (hmono : Monotone φ)
    (ha : a ∈ finiteProfileSet φ)
    (hx : x ∈ finiteProfileSet φ)
    (hy : y ∈ finiteProfileSet φ) :
    intervalIntegralPrimitive φ a y -
      intervalIntegralPrimitive φ a x =
        (((∫ t in x..y, (φ t).toReal) : ℝ) : EReal) := by
  have hIntAy : IntervalIntegrable (fun t : ℝ ↦ (φ t).toReal) MeasureTheory.volume a y :=
    (monotoneOn_toReal_uIcc_of_finite φ hmono ha hy).intervalIntegrable
  have hIntAx : IntervalIntegrable (fun t : ℝ ↦ (φ t).toReal) MeasureTheory.volume a x :=
    (monotoneOn_toReal_uIcc_of_finite φ hmono ha hx).intervalIntegrable
  rw [intervalIntegralPrimitive_eq_integral_of_finite φ a y hmono ha hy,
    intervalIntegralPrimitive_eq_integral_of_finite φ a x hmono ha hx, ← EReal.coe_sub,
    intervalIntegral.integral_interval_sub_left hIntAy hIntAx]

/-- On a finite-valued interval `[x, y]` of a monotone profile, the primitive increment is
bounded below by the left endpoint value times the interval length. -/
theorem left_profile_mul_le_intervalIntegralPrimitive
    (φ : ℝ → EReal) (x y : ℝ) (hmono : Monotone φ)
    (hxy : x < y)
    (hx : x ∈ finiteProfileSet φ)
    (hy : y ∈ finiteProfileSet φ) :
    ((((y - x) * (φ x).toReal : ℝ) : EReal)) ≤
      intervalIntegralPrimitive φ x y := by
  have hMono := monotoneOn_toReal_uIcc_of_finite φ hmono hx hy
  have hLe : (∫ _ in x..y, (φ x).toReal) ≤ ∫ t in x..y, (φ t).toReal :=
    intervalIntegral.integral_mono_on hxy.le (by simp) hMono.intervalIntegrable
      (fun t ht ↦ hMono Set.left_mem_uIcc (Set.Icc_subset_uIcc ht) ht.1)
  rw [intervalIntegralPrimitive_eq_integral_of_finite φ x y hmono hx hy]
  simpa only [intervalIntegral.integral_const, smul_eq_mul, EReal.coe_le_coe_iff] using
    (EReal.coe_le_coe_iff.mpr hLe)

/-- On a finite-valued interval `[x, y]` of a monotone profile, the primitive increment is
bounded above by the right endpoint value times the interval length. -/
theorem intervalIntegralPrimitive_le_right_profile_mul
    (φ : ℝ → EReal) (x y : ℝ) (hmono : Monotone φ)
    (hxy : x < y)
    (hx : x ∈ finiteProfileSet φ)
    (hy : y ∈ finiteProfileSet φ) :
    intervalIntegralPrimitive φ x y ≤
      ((((y - x) * (φ y).toReal : ℝ) : EReal)) := by
  have hMono := monotoneOn_toReal_uIcc_of_finite φ hmono hx hy
  have hLe : (∫ t in x..y, (φ t).toReal) ≤ ∫ _ in x..y, (φ y).toReal :=
    intervalIntegral.integral_mono_on hxy.le hMono.intervalIntegrable (by simp)
      (fun t ht ↦ hMono (Set.Icc_subset_uIcc ht) Set.right_mem_uIcc ht.2)
  rw [intervalIntegralPrimitive_eq_integral_of_finite φ x y hmono hx hy]
  simpa only [intervalIntegral.integral_const, smul_eq_mul, EReal.coe_le_coe_iff] using
    (EReal.coe_le_coe_iff.mpr hLe)

/-- For a monotone profile finite at `a`, `x`, and `x + t`, the positive-step directional
difference quotient of its primitive in the scalar unit direction is bounded below by the
left endpoint value. -/
theorem left_profile_le_primitive_directionalQuotient
    (φ : ℝ → EReal) (a x t : ℝ) (hmono : Monotone φ)
    (ha : a ∈ finiteProfileSet φ)
    (hx : x ∈ finiteProfileSet φ)
    (ht : 0 < t)
    (hxt : x + t ∈ finiteProfileSet φ) :
    (((φ x).toReal : ℝ) : EReal) ≤
      directionalDifferenceQuotientAt (intervalIntegralPrimitiveFinOne φ a)
        (fun _ ↦ x) (fun _ ↦ 1) t := by
  have hSub :
      intervalIntegralPrimitive φ a (x + t) - intervalIntegralPrimitive φ a x =
        intervalIntegralPrimitive φ x (x + t) := by
    rw [intervalIntegralPrimitive_sub_eq_integral φ a x (x + t) hmono ha hx hxt,
      intervalIntegralPrimitive_eq_integral_of_finite φ x (x + t) hmono hx hxt]
  have htPos : (0 : EReal) < (t : EReal) := by exact_mod_cast ht
  have htFinite : (t : EReal) ≠ ⊤ := ne_of_lt (EReal.coe_lt_top t)
  change (↑(φ x).toReal : EReal) ≤
    (intervalIntegralPrimitive φ a (x + t * 1) - intervalIntegralPrimitive φ a x) / (t : EReal)
  rw [mul_one, hSub, EReal.le_div_iff_mul_le htPos htFinite, ← EReal.coe_mul]
  simpa only [add_sub_cancel_left, mul_comm] using
    left_profile_mul_le_intervalIntegralPrimitive φ x (x + t) hmono (lt_add_of_pos_right x ht) hx hxt

/-- For a monotone profile finite at `a`, `x`, and `x + t`, the positive-step directional
difference quotient of its primitive in the scalar unit direction is bounded above by the
right endpoint value. -/
theorem primitive_directionalQuotient_le_right_profile
    (φ : ℝ → EReal) (a x t : ℝ) (hmono : Monotone φ)
    (ha : a ∈ finiteProfileSet φ)
    (hx : x ∈ finiteProfileSet φ)
    (ht : 0 < t)
    (hxt : x + t ∈ finiteProfileSet φ) :
    directionalDifferenceQuotientAt (intervalIntegralPrimitiveFinOne φ a)
        (fun _ ↦ x) (fun _ ↦ 1) t ≤
      (((φ (x + t)).toReal : ℝ) : EReal) := by
  have hSub :
      intervalIntegralPrimitive φ a (x + t) - intervalIntegralPrimitive φ a x =
        intervalIntegralPrimitive φ x (x + t) := by
    rw [intervalIntegralPrimitive_sub_eq_integral φ a x (x + t) hmono ha hx hxt,
      intervalIntegralPrimitive_eq_integral_of_finite φ x (x + t) hmono hx hxt]
  have htPos : (0 : EReal) < (t : EReal) := by exact_mod_cast ht
  have htFinite : (t : EReal) ≠ ⊤ := ne_of_lt (EReal.coe_lt_top t)
  change
    (intervalIntegralPrimitive φ a (x + t * 1) - intervalIntegralPrimitive φ a x) / (t : EReal) ≤
      (↑(φ (x + t)).toReal : EReal)
  rw [mul_one, hSub, EReal.div_le_iff_le_mul htPos htFinite, ← EReal.coe_mul]
  simpa only [add_sub_cancel_left] using
    intervalIntegralPrimitive_le_right_profile_mul φ x (x + t) hmono (lt_add_of_pos_right x ht) hx hxt

/-- For a monotone profile finite at the basepoint `a` and at endpoints `x ≤ y`, its
primitive satisfies Jensen's inequality for every weight `θ ∈ [0, 1]`, including when the
endpoints coincide. -/
theorem intervalIntegralPrimitive_jensen_le
    (φ : ℝ → EReal) (a x y θ : ℝ) (hmono : Monotone φ)
    (ha : a ∈ finiteProfileSet φ)
    (hxy : x ≤ y)
    (hx : x ∈ finiteProfileSet φ)
    (hy : y ∈ finiteProfileSet φ)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    let z := (1 - θ) * x + θ * y
    intervalIntegralPrimitive φ a z ≤
      ((1 - θ : ℝ) : EReal) * intervalIntegralPrimitive φ a x +
        ((θ : ℝ) : EReal) * intervalIntegralPrimitive φ a y := by
  dsimp only
  let z := (1 - θ) * x + θ * y
  change intervalIntegralPrimitive φ a z ≤ _
  have hxz : x ≤ z := by
    dsimp [z]
    nlinarith [mul_nonneg hθ0 (sub_nonneg.mpr hxy)]
  have hzy : z ≤ y := by
    dsimp [z]
    nlinarith [mul_nonneg (sub_nonneg.mpr hθ1) (sub_nonneg.mpr hxy)]
  have hz := mem_finiteProfileSet_of_mem_uIcc φ hmono hx hy (Set.mem_uIcc_of_le hxz hzy)
  let l := min a x
  let u := max a y
  have hlu : l ≤ u := (min_le_left a x).trans (le_max_left a y)
  have hl : l ∈ finiteProfileSet φ := by
    dsimp [l]
    rcases le_total a x with h | h
    · simpa only [min_eq_left h] using ha
    · simpa only [min_eq_right h] using hx
  have hu : u ∈ finiteProfileSet φ := by
    dsimp [u]
    rcases le_total a y with h | h
    · simpa only [max_eq_right h] using hy
    · simpa only [max_eq_left h] using ha
  have ham : a ∈ Set.Icc l u := ⟨min_le_left _ _, le_max_left _ _⟩
  have hxm : x ∈ Set.Icc l u := ⟨min_le_right _ _, hxy.trans (le_max_right _ _)⟩
  have hym : y ∈ Set.Icc l u := ⟨hxm.1.trans hxy, le_max_right _ _⟩
  have hzm : z ∈ Set.Icc l u := ⟨hxm.1.trans hxz, hzy.trans hym.2⟩
  let ψ : Set.Icc l u → ℝ := fun t ↦ (φ t).toReal
  have hMonoOn : MonotoneOn (fun t : ℝ ↦ (φ t).toReal) (Set.Icc l u) := by
    simpa only [Set.uIcc_of_le hlu] using monotoneOn_toReal_uIcc_of_finite φ hmono hl hu
  have hψ : Monotone ψ := fun s t hst ↦ hMonoOn s.property t.property hst
  have hIntegral (b : ℝ) (hb : b ∈ Set.Icc l u) :
      (∫ t in a..b, Set.IccExtend hlu ψ t) = ∫ t in a..b, (φ t).toReal :=
    intervalIntegral.integral_congr
      (fun t ht ↦ Set.IccExtend_of_mem hlu ψ (Set.uIcc_subset_Icc ham hb ht))
  have hJensen :
      (∫ t in a..z, Set.IccExtend hlu ψ t) ≤
        (1 - θ) * (∫ t in a..x, Set.IccExtend hlu ψ t) +
          θ * (∫ t in a..y, Set.IccExtend hlu ψ t) := by
    simpa only [z, add_comm] using
      intervalIntegral.primitive_jensen_le_from (Set.IccExtend hlu ψ) a y x θ
        (hψ.IccExtend hlu) hθ0 hθ1
  rw [hIntegral z hzm, hIntegral x hxm, hIntegral y hym] at hJensen
  rw [intervalIntegralPrimitive_eq_integral_of_finite φ a z hmono ha hz,
    intervalIntegralPrimitive_eq_integral_of_finite φ a x hmono ha hx,
    intervalIntegralPrimitive_eq_integral_of_finite φ a y hmono ha hy,
    ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff]
  exact hJensen

/-- For a monotone profile finite at the basepoint `a` and at strictly ordered endpoints
`x < y`, its primitive satisfies Jensen's inequality for every weight `θ ∈ [0, 1]`. -/
theorem intervalIntegralPrimitive_jensen_le_of_lt
    (φ : ℝ → EReal) (a x y θ : ℝ) (hmono : Monotone φ)
    (ha : a ∈ finiteProfileSet φ)
    (hxy : x < y)
    (hx : x ∈ finiteProfileSet φ)
    (hy : y ∈ finiteProfileSet φ)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    let z := (1 - θ) * x + θ * y
    intervalIntegralPrimitive φ a z ≤
      ((1 - θ : ℝ) : EReal) * intervalIntegralPrimitive φ a x +
        ((θ : ℝ) : EReal) * intervalIntegralPrimitive φ a y := by
  exact intervalIntegralPrimitive_jensen_le φ a x y θ hmono ha hxy.le hx hy hθ0 hθ1

open scoped Topology

private def scalarPoint (x : ℝ) : Fin 1 → ℝ := fun _ => x

private theorem eq_scalarPoint_coord (x : Fin 1 → ℝ) : x = scalarPoint (x 0) := by
  funext i
  change x i = x 0
  rw [Subsingleton.elim i (0 : Fin 1)]

private theorem primitive_apply_scalarPoint (φ : ℝ → EReal) (a x : ℝ) :
    intervalIntegralPrimitiveFinOne φ a (scalarPoint x) = intervalIntegralPrimitive φ a x :=
  rfl

private theorem primitive_ne_bot (φ : ℝ → EReal) (a x : ℝ) :
    intervalIntegralPrimitive φ a x ≠ ⊥ := by
  unfold intervalIntegralPrimitive
  split_ifs <;> simp

private theorem primitiveFinOne_ne_bot (φ : ℝ → EReal) (a : ℝ) (x : Fin 1 → ℝ) :
    intervalIntegralPrimitiveFinOne φ a x ≠ ⊥ :=
  primitive_ne_bot φ a (x 0)

/-- The guarded primitive is finite exactly when the profile is finite on the unordered
open interval from the anchor and its real projection is interval integrable. -/
theorem mem_primitiveDomain_iff (φ : ℝ → EReal) (a x : ℝ) :
    x ∈ scalarEffectiveDomain (intervalIntegralPrimitiveFinOne φ a) ↔
      (∀ t ∈ Set.uIoo a x, φ t ≠ ⊤ ∧ φ t ≠ ⊥) ∧
        IntervalIntegrable (fun t : ℝ => (φ t).toReal) MeasureTheory.volume a x := by
  rw [mem_scalarEffectiveDomain]
  change intervalIntegralPrimitive φ a x < ⊤ ↔ _
  unfold intervalIntegralPrimitive
  split_ifs <;> simp_all

private theorem anchor_mem_primitiveDomain (φ : ℝ → EReal) (a : ℝ) :
    a ∈ scalarEffectiveDomain (intervalIntegralPrimitiveFinOne φ a) := by
  simp [mem_primitiveDomain_iff]

private theorem mem_primitiveDomain_of_finite
    (φ : ℝ → EReal) (a x : ℝ) (hmono : Monotone φ)
    (ha : a ∈ finiteProfileSet φ) (hx : x ∈ finiteProfileSet φ) :
    x ∈ scalarEffectiveDomain (intervalIntegralPrimitiveFinOne φ a) := by
  rw [mem_scalarEffectiveDomain]
  change intervalIntegralPrimitive φ a x < ⊤
  rw [intervalIntegralPrimitive_eq_integral_of_finite φ a x hmono ha hx]
  exact EReal.coe_lt_top _

private theorem primitive_eq_integral_of_mem_domain (φ : ℝ → EReal) (a x : ℝ)
    (hx : x ∈ scalarEffectiveDomain (intervalIntegralPrimitiveFinOne φ a)) :
    intervalIntegralPrimitive φ a x = ((∫ t in a..x, (φ t).toReal : ℝ) : EReal) := by
  obtain ⟨hOpen, hInt⟩ := (mem_primitiveDomain_iff φ a x).mp hx
  simp only [intervalIntegralPrimitive, dite_eq_left hOpen, dite_eq_left hInt]

private theorem primitive_eq_top_of_not_mem_domain (φ : ℝ → EReal) (a x : ℝ)
    (hx : x ∉ scalarEffectiveDomain (intervalIntegralPrimitiveFinOne φ a)) :
    intervalIntegralPrimitiveFinOne φ a (scalarPoint x) = ⊤ := by
  rw [mem_scalarEffectiveDomain, lt_top_iff_ne_top] at hx
  exact not_not.mp hx

private theorem primitive_guards_of_mem_domain (φ : ℝ → EReal) (a x : ℝ)
    (hx : x ∈ scalarEffectiveDomain (intervalIntegralPrimitiveFinOne φ a)) :
    (∀ t ∈ Set.uIoo a x, φ t ≠ ⊤ ∧ φ t ≠ ⊥) ∧
      IntervalIntegrable (fun t : ℝ => (φ t).toReal) MeasureTheory.volume a x :=
  (mem_primitiveDomain_iff φ a x).mp hx

private theorem directionalDifferenceQuotientAt_scalar_one
    (f : (Fin 1 → ℝ) → EReal) (x t : ℝ) :
    directionalDifferenceQuotientAt f (scalarPoint x) (scalarPoint 1) t =
      (f (scalarPoint (x + t)) - f (scalarPoint x)) / (t : EReal) := by
  -- Expanding the `Fin 1` direction `1` identifies the translated endpoint with `scalarPoint (x+t)`.
  have hstep :
      scalarPoint x + t • scalarPoint 1 = scalarPoint (x + t) := by
    ext i
    simp [scalarPoint]
  simp [directionalDifferenceQuotientAt, hstep]

private theorem finiteProfile_of_mem_uIoo_of_mem_domain
    (φ : ℝ → EReal) (a x y t : ℝ)
    (ha : a ∈ finiteProfileSet φ)
    (hxDom : x ∈ scalarEffectiveDomain (intervalIntegralPrimitiveFinOne φ a))
    (hyDom : y ∈ scalarEffectiveDomain (intervalIntegralPrimitiveFinOne φ a))
    (ht : t ∈ Set.uIoo x y) :
    t ∈ finiteProfileSet φ := by
  rcases
      primitive_guards_of_mem_domain
        φ a x hxDom with
    ⟨hOpenX, _⟩
  rcases
      primitive_guards_of_mem_domain
        φ a y hyDom with
    ⟨hOpenY, _⟩
  by_cases hxy : x ≤ y
  · have htIoo : t ∈ Set.Ioo x y := by
      simpa [Set.uIoo_of_le hxy] using ht
    by_cases hta : t < a
    · have hmem : t ∈ Set.uIoo a x := by
        have hxa : x < a := lt_trans htIoo.1 hta
        simpa [Set.uIoo_of_ge hxa.le] using (show t ∈ Set.Ioo x a from ⟨htIoo.1, hta⟩)
      exact hOpenX t hmem
    · by_cases hat : a < t
      · have hmem : t ∈ Set.uIoo a y := by
          have hay : a < y := lt_trans hat htIoo.2
          simpa [Set.uIoo_of_le hay.le] using (show t ∈ Set.Ioo a y from ⟨hat, htIoo.2⟩)
        exact hOpenY t hmem
      · have htaEq : t = a := le_antisymm (le_of_not_gt hat) (le_of_not_gt hta)
        simpa [htaEq] using ha
  · have hyx : y ≤ x := le_of_not_ge hxy
    have htIoo : t ∈ Set.Ioo y x := by
      simpa [Set.uIoo_of_ge hyx] using ht
    by_cases hta : t < a
    · have hmem : t ∈ Set.uIoo a y := by
        have hya : y < a := lt_trans htIoo.1 hta
        simpa [Set.uIoo_of_ge hya.le] using (show t ∈ Set.Ioo y a from ⟨htIoo.1, hta⟩)
      exact hOpenY t hmem
    · by_cases hat : a < t
      · have hmem : t ∈ Set.uIoo a x := by
          have hax : a < x := lt_trans hat htIoo.2
          simpa [Set.uIoo_of_le hax.le] using (show t ∈ Set.Ioo a x from ⟨hat, htIoo.2⟩)
        exact hOpenX t hmem
      · have htaEq : t = a := le_antisymm (le_of_not_gt hat) (le_of_not_gt hta)
        simpa [htaEq] using ha

private theorem intervalIntegrable_of_mem_primitiveDomain
    (φ : ℝ → EReal) (a x y : ℝ)
    (hxDom : x ∈ scalarEffectiveDomain (intervalIntegralPrimitiveFinOne φ a))
    (hyDom : y ∈ scalarEffectiveDomain (intervalIntegralPrimitiveFinOne φ a)) :
    IntervalIntegrable (fun t : ℝ => (φ t).toReal) MeasureTheory.volume x y := by
  rcases
      primitive_guards_of_mem_domain
        φ a x hxDom with
    ⟨_, hIntX⟩
  rcases
      primitive_guards_of_mem_domain
        φ a y hyDom with
    ⟨_, hIntY⟩
  exact hIntX.symm.trans hIntY

private theorem primitive_sub_eq_integral_of_mem_domain
    (φ : ℝ → EReal) (a x y : ℝ)
    (hxDom : x ∈ scalarEffectiveDomain (intervalIntegralPrimitiveFinOne φ a))
    (hyDom : y ∈ scalarEffectiveDomain (intervalIntegralPrimitiveFinOne φ a)) :
    intervalIntegralPrimitive φ a y -
      intervalIntegralPrimitive φ a x =
        (((∫ t in x..y, (φ t).toReal) : ℝ) : EReal) := by
  rcases
      primitive_guards_of_mem_domain
        φ a x hxDom with
    ⟨_, hIntX⟩
  rcases
      primitive_guards_of_mem_domain
        φ a y hyDom with
    ⟨_, hIntY⟩
  have hSub :
      (((∫ t in a..y, (φ t).toReal : ℝ) : ℝ) : EReal) -
          (((∫ t in a..x, (φ t).toReal : ℝ) : ℝ) : EReal) =
        (((((∫ t in a..y, (φ t).toReal : ℝ) : ℝ) -
            ∫ t in a..x, (φ t).toReal : ℝ) : ℝ) : EReal) := by
    simp [EReal.coe_sub]
  calc
    intervalIntegralPrimitive φ a y -
        intervalIntegralPrimitive φ a x
      = (((∫ t in a..y, (φ t).toReal) : ℝ) : EReal) -
          (((∫ t in a..x, (φ t).toReal) : ℝ) : EReal) := by
          rw [primitive_eq_integral_of_mem_domain
                φ a y hyDom,
              primitive_eq_integral_of_mem_domain
                φ a x hxDom]
    _ = (((((∫ t in a..y, (φ t).toReal) : ℝ) -
            ∫ t in a..x, (φ t).toReal) : ℝ) : EReal) := hSub
    _ = (((∫ t in x..y, (φ t).toReal) : ℝ) : EReal) := by
      exact congrArg (fun r : ℝ => (r : EReal))
        (intervalIntegral.integral_interval_sub_left hIntY hIntX)

private theorem integral_le_profile_mul_sub
    (φ : ℝ → EReal) (a x z : ℝ) (hmono : Monotone φ)
    (ha : a ∈ finiteProfileSet φ)
    (hxDom : x ∈ scalarEffectiveDomain (intervalIntegralPrimitiveFinOne φ a))
    (hzDom : z ∈ scalarEffectiveDomain (intervalIntegralPrimitiveFinOne φ a))
    (hzFinite : z ∈ finiteProfileSet φ)
    (hxz : x < z) :
    (((∫ t in x..z, (φ t).toReal) : ℝ) : EReal) ≤
      ((((z - x) * (φ z).toReal : ℝ) : EReal)) := by
  have hIntxz :
      IntervalIntegrable (fun t : ℝ => (φ t).toReal) MeasureTheory.volume x z :=
    intervalIntegrable_of_mem_primitiveDomain φ a x z hxDom hzDom
  have hLeReal :
      (∫ t in x..z, (φ t).toReal) ≤ (z - x) * (φ z).toReal := by
    have hLe :
        (∫ t in x..z, (φ t).toReal) ≤ ∫ t in x..z, (φ z).toReal := by
      refine intervalIntegral.integral_mono_on_of_le_Ioo
        (μ := MeasureTheory.volume) (a := x) (b := z)
        (f := fun t : ℝ => (φ t).toReal) (g := fun _ : ℝ => (φ z).toReal)
        (le_of_lt hxz) hIntxz ?_ ?_
      · simp
      · intro t ht
        have htFinite :
            t ∈ finiteProfileSet φ :=
          finiteProfile_of_mem_uIoo_of_mem_domain
            φ a x z t ha hxDom hzDom (by simpa [Set.uIoo_of_lt hxz] using ht)
        exact EReal.toReal_le_toReal (hmono (le_of_lt ht.2)) htFinite.2 hzFinite.1
    calc
      (∫ t in x..z, (φ t).toReal) ≤ ∫ t in x..z, (φ z).toReal := hLe
      _ = (z - x) * (φ z).toReal := by
        norm_num [intervalIntegral.integral_const, hxz.le, sub_eq_add_neg, add_comm,
          add_left_comm, add_assoc, mul_comm, mul_left_comm, mul_assoc]
  exact_mod_cast hLeReal

private theorem profile_mul_sub_le_integral
    (φ : ℝ → EReal) (a z y : ℝ) (hmono : Monotone φ)
    (ha : a ∈ finiteProfileSet φ)
    (hzDom : z ∈ scalarEffectiveDomain (intervalIntegralPrimitiveFinOne φ a))
    (hyDom : y ∈ scalarEffectiveDomain (intervalIntegralPrimitiveFinOne φ a))
    (hzFinite : z ∈ finiteProfileSet φ)
    (hzy : z < y) :
    ((((y - z) * (φ z).toReal : ℝ) : EReal)) ≤
      (((∫ t in z..y, (φ t).toReal) : ℝ) : EReal) := by
  have hIntzy :
      IntervalIntegrable (fun t : ℝ => (φ t).toReal) MeasureTheory.volume z y :=
    intervalIntegrable_of_mem_primitiveDomain φ a z y hzDom hyDom
  have hLeReal :
      (y - z) * (φ z).toReal ≤ (∫ t in z..y, (φ t).toReal) := by
    have hLe :
        (∫ t in z..y, (φ z).toReal) ≤ ∫ t in z..y, (φ t).toReal := by
      refine intervalIntegral.integral_mono_on_of_le_Ioo
        (μ := MeasureTheory.volume) (a := z) (b := y)
        (f := fun _ : ℝ => (φ z).toReal) (g := fun t : ℝ => (φ t).toReal)
        (le_of_lt hzy) ?_ hIntzy ?_
      · simp
      · intro t ht
        have htFinite :
            t ∈ finiteProfileSet φ :=
          finiteProfile_of_mem_uIoo_of_mem_domain
            φ a z y t ha hzDom hyDom (by simpa [Set.uIoo_of_lt hzy] using ht)
        exact EReal.toReal_le_toReal (hmono (le_of_lt ht.1)) hzFinite.2 htFinite.1
    calc
      (y - z) * (φ z).toReal = ∫ t in z..y, (φ z).toReal := by
        norm_num [intervalIntegral.integral_const, hzy.le, sub_eq_add_neg, add_comm,
          add_left_comm, add_assoc, mul_comm, mul_left_comm, mul_assoc]
      _ ≤ (∫ t in z..y, (φ t).toReal) := hLe
  exact_mod_cast hLeReal

private theorem not_mem_primitiveDomain_of_profile_top
    (φ : ℝ → EReal) (a x y : ℝ) (hmono : Monotone φ)
    (ha : a ∈ finiteProfileSet φ)
    (hxDom : x ∈ scalarEffectiveDomain (intervalIntegralPrimitiveFinOne φ a))
    (hxy : x < y) (hxTop : φ x = (⊤ : EReal)) :
    y ∉ scalarEffectiveDomain (intervalIntegralPrimitiveFinOne φ a) := by
  intro hyDom
  let z : ℝ := (x + y) / 2
  have hzIoo : z ∈ Set.Ioo x y := by
    dsimp [z]
    constructor <;> linarith
  have hzOpen : z ∈ Set.uIoo x y := by
    simpa [Set.uIoo_of_lt hxy] using hzIoo
  have hzFinite :
      z ∈ finiteProfileSet φ :=
    finiteProfile_of_mem_uIoo_of_mem_domain
      φ a x y z ha hxDom hyDom hzOpen
  have hzTop : φ z = (⊤ : EReal) := by
    exact top_le_iff.mp (hxTop ▸ hmono (le_of_lt hzIoo.1))
  exact hzFinite.1 hzTop

private theorem not_mem_primitiveDomain_of_profile_bot
    (φ : ℝ → EReal) (a x y : ℝ) (hmono : Monotone φ)
    (ha : a ∈ finiteProfileSet φ)
    (hxDom : x ∈ scalarEffectiveDomain (intervalIntegralPrimitiveFinOne φ a))
    (hyx : y < x) (hxBot : φ x = (⊥ : EReal)) :
    y ∉ scalarEffectiveDomain (intervalIntegralPrimitiveFinOne φ a) := by
  intro hyDom
  let z : ℝ := (x + y) / 2
  have hzIoo : z ∈ Set.Ioo y x := by
    dsimp [z]
    constructor <;> linarith
  have hzOpen : z ∈ Set.uIoo y x := by
    simpa [Set.uIoo_of_lt hyx] using hzIoo
  have hzFinite :
      z ∈ finiteProfileSet φ :=
    finiteProfile_of_mem_uIoo_of_mem_domain
      φ a y x z ha hyDom hxDom hzOpen
  have hzLeBot : φ z ≤ (⊥ : EReal) := by
    simpa [hxBot] using hmono (le_of_lt hzIoo.2)
  have hzBot : φ z = (⊥ : EReal) := le_bot_iff.mp hzLeBot
  exact hzFinite.2 hzBot

private theorem primitive_jensen_of_domain_lt
    (φ : ℝ → EReal) (a x y θ : ℝ) (hmono : Monotone φ)
    (ha : a ∈ finiteProfileSet φ)
    (hxy : x < y)
    (hxDom : x ∈ scalarEffectiveDomain (intervalIntegralPrimitiveFinOne φ a))
    (hyDom : y ∈ scalarEffectiveDomain (intervalIntegralPrimitiveFinOne φ a))
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    let z := (1 - θ) * x + θ * y
    intervalIntegralPrimitive φ a z ≤
      ((1 - θ : ℝ) : EReal) * intervalIntegralPrimitive φ a x +
        ((θ : ℝ) : EReal) * intervalIntegralPrimitive φ a y := by
  dsimp
  let z := (1 - θ) * x + θ * y
  by_cases hθx : θ = 0
  · subst hθx
    simp
  by_cases hθy : θ = 1
  · subst hθy
    have hz1 : ((1 - (1 : ℝ)) * x + (1 : ℝ) * y) = y := by
      ring
    have hzeroR : ((1 : ℝ) - 1) = 0 := by
      ring
    have hzero : (1 - ((1 : ℝ) : EReal)) = (0 : EReal) := by
      exact_mod_cast hzeroR
    rw [hz1, hzero]
    simp
  have hθlt : 0 < θ := lt_of_le_of_ne hθ0 (Ne.symm hθx)
  have hθgt : θ < 1 := lt_of_le_of_ne hθ1 hθy
  have hz_repr : z = x + θ * (y - x) := by
    dsimp [z]
    ring
  have hxz : x < z := by
    rw [hz_repr]
    nlinarith
  have hzy : z < y := by
    rw [hz_repr]
    nlinarith
  have hzOpen : z ∈ Set.uIoo x y := by
    simpa [z, Set.uIoo_of_lt hxy] using (show z ∈ Set.Ioo x y from ⟨hxz, hzy⟩)
  have hzFinite :
      z ∈ finiteProfileSet φ :=
    finiteProfile_of_mem_uIoo_of_mem_domain
      φ a x y z ha hxDom hyDom hzOpen
  have hzDom :
      z ∈ scalarEffectiveDomain (intervalIntegralPrimitiveFinOne φ a) :=
    mem_primitiveDomain_of_finite
      φ a z hmono ha hzFinite
  let Fx : ℝ := ∫ t in a..x, (φ t).toReal
  let Fy : ℝ := ∫ t in a..y, (φ t).toReal
  let Fz : ℝ := ∫ t in a..z, (φ t).toReal
  have hUpperE :
      (((∫ t in x..z, (φ t).toReal) : ℝ) : EReal) ≤
        ((((z - x) * (φ z).toReal : ℝ) : EReal)) :=
    integral_le_profile_mul_sub
      φ a x z hmono ha hxDom hzDom hzFinite hxz
  have hLowerE :
      ((((y - z) * (φ z).toReal : ℝ) : EReal)) ≤
        (((∫ t in z..y, (φ t).toReal) : ℝ) : EReal) :=
    profile_mul_sub_le_integral
      φ a z y hmono ha hzDom hyDom hzFinite hzy
  have hUpper :
      ∫ t in x..z, (φ t).toReal ≤ (z - x) * (φ z).toReal := by
    exact_mod_cast hUpperE
  have hLower :
      (y - z) * (φ z).toReal ≤ ∫ t in z..y, (φ t).toReal := by
    exact_mod_cast hLowerE
  have hzEq1 : z - x = θ * (y - x) := by
    dsimp [z]
    ring
  have hzEq2 : y - z = (1 - θ) * (y - x) := by
    dsimp [z]
    ring
  have hBalance : (1 - θ) * (z - x) = θ * (y - z) := by
    rw [hzEq1, hzEq2]
    ring
  have hWeighted :
      (1 - θ) * (∫ t in x..z, (φ t).toReal) ≤
        θ * (∫ t in z..y, (φ t).toReal) := by
    have h1 :
        (1 - θ) * (∫ t in x..z, (φ t).toReal) ≤
          (1 - θ) * ((z - x) * (φ z).toReal) :=
      mul_le_mul_of_nonneg_left hUpper (sub_nonneg.mpr hθ1)
    have h2 :
        θ * ((y - z) * (φ z).toReal) ≤
          θ * (∫ t in z..y, (φ t).toReal) :=
      mul_le_mul_of_nonneg_left hLower hθ0
    calc
      (1 - θ) * (∫ t in x..z, (φ t).toReal)
        ≤ (1 - θ) * ((z - x) * (φ z).toReal) := h1
      _ = ((1 - θ) * (z - x)) * (φ z).toReal := by ring
      _ = (θ * (y - z)) * (φ z).toReal := by rw [hBalance]
      _ = θ * ((y - z) * (φ z).toReal) := by ring
      _ ≤ θ * (∫ t in z..y, (φ t).toReal) := h2
  rcases
      primitive_guards_of_mem_domain
        φ a z hzDom with
    ⟨_, hIntAz⟩
  rcases
      primitive_guards_of_mem_domain
        φ a y hyDom with
    ⟨_, hIntAy⟩
  rcases
      primitive_guards_of_mem_domain
        φ a x hxDom with
    ⟨_, hIntAx⟩
  have hSub1 : Fz - Fx = ∫ t in x..z, (φ t).toReal := by
    dsimp [Fx, Fz]
    exact intervalIntegral.integral_interval_sub_left hIntAz hIntAx
  have hSub2 : Fy - Fz = ∫ t in z..y, (φ t).toReal := by
    dsimp [Fy, Fz]
    exact intervalIntegral.integral_interval_sub_left hIntAy hIntAz
  have hReal :
      Fz ≤ (1 - θ) * Fx + θ * Fy := by
    have hWeighted' : (1 - θ) * (Fz - Fx) ≤ θ * (Fy - Fz) := by
      simpa [hSub1, hSub2] using hWeighted
    nlinarith
  have hFx :
      intervalIntegralPrimitive φ a x = ((Fx : ℝ) : EReal) := by
    dsimp [Fx]
    exact primitive_eq_integral_of_mem_domain
      φ a x hxDom
  have hFy :
      intervalIntegralPrimitive φ a y = ((Fy : ℝ) : EReal) := by
    dsimp [Fy]
    exact primitive_eq_integral_of_mem_domain
      φ a y hyDom
  have hFz :
      intervalIntegralPrimitive φ a z = ((Fz : ℝ) : EReal) := by
    dsimp [Fz]
    exact primitive_eq_integral_of_mem_domain
      φ a z hzDom
  rw [hFx, hFy, hFz]
  exact_mod_cast hReal

private theorem primitive_jensen_of_domain_le
    (φ : ℝ → EReal) (a x y θ : ℝ) (hmono : Monotone φ)
    (ha : a ∈ finiteProfileSet φ)
    (hxy : x ≤ y)
    (hxDom : x ∈ scalarEffectiveDomain (intervalIntegralPrimitiveFinOne φ a))
    (hyDom : y ∈ scalarEffectiveDomain (intervalIntegralPrimitiveFinOne φ a))
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    let z := (1 - θ) * x + θ * y
    intervalIntegralPrimitive φ a z ≤
      ((1 - θ : ℝ) : EReal) * intervalIntegralPrimitive φ a x +
        ((θ : ℝ) : EReal) * intervalIntegralPrimitive φ a y := by
  rcases lt_or_eq_of_le hxy with hxy' | rfl
  · simpa using
      primitive_jensen_of_domain_lt
        φ a x y θ hmono ha hxy' hxDom hyDom hθ0 hθ1
  · dsimp
    let Fx : ℝ := ∫ t in a..x, (φ t).toReal
    have hFx :
        intervalIntegralPrimitive φ a x = ((Fx : ℝ) : EReal) := by
      dsimp [Fx]
      exact primitive_eq_integral_of_mem_domain
        φ a x hxDom
    have hReal :
        Fx ≤ (1 - θ) * Fx + θ * Fx := by
      have hEq : (1 - θ) * Fx + θ * Fx = Fx := by ring
      rw [hEq]
    have hzEq : ((1 - θ) * x + θ * x) = x := by ring
    calc
      intervalIntegralPrimitive φ a ((1 - θ) * x + θ * x)
        = ((Fx : ℝ) : EReal) := by
            rw [hzEq, hFx]
      _ ≤ ((1 - θ : ℝ) : EReal) * ((Fx : ℝ) : EReal) +
            ((θ : ℝ) : EReal) * ((Fx : ℝ) : EReal) := by
              exact_mod_cast hReal
      _ = ((1 - θ : ℝ) : EReal) * intervalIntegralPrimitive φ a x +
            ((θ : ℝ) : EReal) * intervalIntegralPrimitive φ a x := by
            rw [hFx]

private theorem primitiveDomain_convex
    (φ : ℝ → EReal) (a : ℝ) (hmono : Monotone φ)
    (ha : a ∈ finiteProfileSet φ) :
    Convex ℝ (scalarEffectiveDomain (intervalIntegralPrimitiveFinOne φ a)) := by
  refine convex_iff_ordConnected.mpr (Set.ordConnected_of_Ioo ?_)
  intro x hx y hy hxy z hz
  apply mem_primitiveDomain_of_finite φ a z hmono ha
  exact finiteProfile_of_mem_uIoo_of_mem_domain
    φ a x y z ha hx hy (by simpa only [Set.uIoo_of_lt hxy] using hz)

private theorem primitive_exterior_of_not_mem_domain
    (φ : ℝ → EReal) (a x : ℝ) (hmono : Monotone φ)
    (ha : a ∈ finiteProfileSet φ)
    (hxOff : x ∉ scalarEffectiveDomain (intervalIntegralPrimitiveFinOne φ a)) :
    IsRightOfScalarEffectiveDomain (intervalIntegralPrimitiveFinOne φ a) x ∨
      IsLeftOfScalarEffectiveDomain (intervalIntegralPrimitiveFinOne φ a) x := by
  let f : (Fin 1 → ℝ) → EReal := intervalIntegralPrimitiveFinOne φ a
  have haDom : a ∈ scalarEffectiveDomain f :=
    anchor_mem_primitiveDomain φ a
  have hconv : Convex ℝ (scalarEffectiveDomain f) :=
    primitiveDomain_convex φ a hmono ha
  by_cases hax : a ≤ x
  · left
    intro y hy
    by_contra hxy
    have hxy' : x ≤ y := le_of_not_gt hxy
    have hxDom : x ∈ scalarEffectiveDomain f :=
      hconv.ordConnected.out haDom hy ⟨hax, hxy'⟩
    exact hxOff hxDom
  · right
    intro y hy
    by_contra hyx
    have hyx' : y ≤ x := le_of_not_gt hyx
    have hxa : x ≤ a := le_of_not_ge hax
    have hxDom : x ∈ scalarEffectiveDomain f :=
      hconv.ordConnected.out hy haDom ⟨hyx', hxa⟩
    exact hxOff hxDom

/-- The coordinate lift of the guarded interval-integral primitive of a monotone profile
with a finite anchor value is convex. The Jensen inequality holds on the effective domain,
and a strictly weighted exterior endpoint contributes `+∞`. -/
theorem intervalIntegralPrimitive_convex
    (φ : ℝ → EReal) (a : ℝ) (hmono : Monotone φ)
    (ha : a ∈ finiteProfileSet φ) :
    ConvexFunction (intervalIntegralPrimitiveFinOne φ a) := by
  classical
  let f : (Fin 1 → ℝ) → EReal := intervalIntegralPrimitiveFinOne φ a
  have hnotbot : ∀ x ∈ (Set.univ : Set (Fin 1 → ℝ)), f x ≠ (⊥ : EReal) := by
    intro x hx
    exact primitiveFinOne_ne_bot φ a x
  refine
    (convexFunctionOn_iff_segment_inequality (C := (Set.univ : Set (Fin 1 → ℝ))) (f := f)
      (hC := convex_univ) (hnotbot := hnotbot)).2 ?_
  intro x hx y hy t ht0 ht1
  have hxScalar : x = scalarPoint (x 0) :=
    eq_scalarPoint_coord x
  have hyScalar : y = scalarPoint (y 0) :=
    eq_scalarPoint_coord y
  have hzScalar :
      (1 - t) • x + t • y = scalarPoint ((1 - t) * (x 0) + t * (y 0)) := by
    ext i
    fin_cases i
    simp [scalarPoint, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hzScalar' :
      (1 - t) • scalarPoint (x 0) + t • scalarPoint (y 0) =
        scalarPoint ((1 - t) * (x 0) + t * (y 0)) := by
    ext i
    fin_cases i
    simp [scalarPoint, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hxDom : x 0 ∈ scalarEffectiveDomain f
  · by_cases hyDom : y 0 ∈ scalarEffectiveDomain f
    · by_cases hxy : x 0 ≤ y 0
      · rw [hxScalar, hyScalar, hzScalar']
        simpa [f, primitive_apply_scalarPoint] using
          primitive_jensen_of_domain_le
            φ a (x 0) (y 0) t hmono ha hxy hxDom hyDom (le_of_lt ht0) (le_of_lt ht1)
      · have hyx : y 0 ≤ x 0 := le_of_not_ge hxy
        have hseg :=
          primitive_jensen_of_domain_le
            φ a (y 0) (x 0) (1 - t) hmono ha hyx hyDom hxDom
            (sub_nonneg.mpr (le_of_lt ht1)) (by linarith : 1 - t ≤ 1)
        have hzEq :
            (1 - (1 - t)) * (y 0) + (1 - t) * (x 0) = (1 - t) * (x 0) + t * (y 0) := by
          ring
        rw [hxScalar, hyScalar, hzScalar']
        simpa [f, hzEq, add_comm, add_left_comm, add_assoc,
          primitive_apply_scalarPoint] using hseg
    · have hyTop : f y = (⊤ : EReal) := by
        by_contra hyNotTop
        have hyLtTop : f y < (⊤ : EReal) := (lt_top_iff_ne_top).2 hyNotTop
        have hyEff :
            y ∈ _root_.effectiveDomain (Set.univ : Set (Fin 1 → ℝ)) f := by
          simpa [_root_.effectiveDomain_eq] using
            (show y ∈ {u | u ∈ (Set.univ : Set (Fin 1 → ℝ)) ∧ f u < (⊤ : EReal)} from
              ⟨by simp, hyLtTop⟩)
        have hyDom' : y 0 ∈ scalarEffectiveDomain f := by
          change scalarPoint (y 0) ∈ _root_.effectiveDomain (Set.univ : Set (Fin 1 → ℝ)) f
          exact hyScalar ▸ hyEff
        exact hyDom hyDom'
      have hxterm_ne_bot : ((1 - t : ℝ) : EReal) * f x ≠ (⊥ : EReal) := by
        rw [EReal.mul_ne_bot]
        refine ⟨Or.inl ?_, Or.inr ?_, Or.inl ?_, Or.inl ?_⟩
        · exact EReal.coe_ne_bot (1 - t)
        · exact hnotbot x hx
        · exact EReal.coe_ne_top (1 - t)
        · exact_mod_cast sub_nonneg.mpr (le_of_lt ht1)
      have hyterm_top : ((t : ℝ) : EReal) * f y = (⊤ : EReal) := by
        simpa [hyTop] using (EReal.mul_top_of_pos ((EReal.coe_pos).2 ht0))
      have hsumTop :
          ((1 - t : ℝ) : EReal) * f x + ((t : ℝ) : EReal) * f y = (⊤ : EReal) := by
        rw [hyterm_top]
        exact EReal.add_top_of_ne_bot hxterm_ne_bot
      calc
        f ((1 - t) • x + t • y) ≤ (⊤ : EReal) := le_top
        _ = ((1 - t : ℝ) : EReal) * f x + ((t : ℝ) : EReal) * f y := by
          symm
          exact hsumTop
  · have hxTop : f x = (⊤ : EReal) := by
      by_contra hxNotTop
      have hxLtTop : f x < (⊤ : EReal) := (lt_top_iff_ne_top).2 hxNotTop
      have hxEff :
          x ∈ _root_.effectiveDomain (Set.univ : Set (Fin 1 → ℝ)) f := by
        simpa [_root_.effectiveDomain_eq] using
          (show x ∈ {u | u ∈ (Set.univ : Set (Fin 1 → ℝ)) ∧ f u < (⊤ : EReal)} from
            ⟨by simp, hxLtTop⟩)
      have hxDom' : x 0 ∈ scalarEffectiveDomain f := by
        change scalarPoint (x 0) ∈ _root_.effectiveDomain (Set.univ : Set (Fin 1 → ℝ)) f
        exact hxScalar ▸ hxEff
      exact hxDom hxDom'
    have hyterm_ne_bot : ((t : ℝ) : EReal) * f y ≠ (⊥ : EReal) := by
      rw [EReal.mul_ne_bot]
      refine ⟨Or.inl ?_, Or.inr ?_, Or.inl ?_, Or.inl ?_⟩
      · exact EReal.coe_ne_bot t
      · exact hnotbot y hy
      · exact EReal.coe_ne_top t
      · exact_mod_cast le_of_lt ht0
    have hxterm_top : ((1 - t : ℝ) : EReal) * f x = (⊤ : EReal) := by
      simpa [hxTop] using (EReal.mul_top_of_pos ((EReal.coe_pos).2 (sub_pos.mpr ht1)))
    have hsumTop :
        ((1 - t : ℝ) : EReal) * f x + ((t : ℝ) : EReal) * f y = (⊤ : EReal) := by
      rw [hxterm_top]
      exact EReal.top_add_of_ne_bot hyterm_ne_bot
    calc
      f ((1 - t) • x + t • y) ≤ (⊤ : EReal) := le_top
      _ = ((1 - t : ℝ) : EReal) * f x + ((t : ℝ) : EReal) * f y := by
        symm
        exact hsumTop

/-- For a monotone profile finite at the anchor and at `x`, the value of the profile at `x`
is a lower bound for the extended right derivative of its guarded primitive. -/
theorem profile_le_rightDerivative_of_finite
    (φ : ℝ → EReal) (a x : ℝ) (hmono : Monotone φ)
    (ha : a ∈ finiteProfileSet φ)
    (hx : x ∈ finiteProfileSet φ) :
    (((φ x).toReal : ℝ) : EReal) ≤
      rightDerivativeExtension (intervalIntegralPrimitiveFinOne φ a) x := by
  classical
  let f : (Fin 1 → ℝ) → EReal := intervalIntegralPrimitiveFinOne φ a
  have hxDom : x ∈ scalarEffectiveDomain f :=
    mem_primitiveDomain_of_finite φ a x hmono ha hx
  have hconv : ConvexFunction f := by
    simpa [f] using intervalIntegralPrimitive_convex φ a hmono ha
  have hxFiniteF : f (scalarPoint x) ≠ (⊤ : EReal) ∧ f (scalarPoint x) ≠ (⊥ : EReal) := by
    refine ⟨?_, ?_⟩
    · exact (mem_scalarEffectiveDomain.mp hxDom).ne
    · exact primitiveFinOne_ne_bot φ a (scalarPoint x)
  have hxFiniteVal :
      intervalIntegralPrimitive φ a x ≠ (⊤ : EReal) ∧
        intervalIntegralPrimitive φ a x ≠ (⊥ : EReal) := by
    exact hxFiniteF
  rcases convex_directionalDerivative_monotone_exists_and_sublinear
      f hconv (scalarPoint x) hxFiniteF with
    ⟨hdirRight, _hposRight, _hconvRight, _hzeroRight, _hsymmRight⟩
  have hquotLower :
      ∀ {t : ℝ}, 0 < t →
        (((φ x).toReal : ℝ) : EReal) ≤
          directionalDifferenceQuotientAt f (scalarPoint x) (scalarPoint 1) t := by
    intro t ht
    let y : ℝ := x + t
    by_cases hyDom : y ∈ scalarEffectiveDomain f
    · have hyEq : y - x = t := by
        dsimp [y]
        ring
      have hySub : ((((y - x) * (φ x).toReal : ℝ) : EReal)) =
          (((φ x).toReal : ℝ) : EReal) * (t : EReal) := by
        simp [hyEq, mul_comm]
      have hMulLe :
          (((φ x).toReal : ℝ) : EReal) * (t : EReal) ≤
            intervalIntegralPrimitive φ a y -
              intervalIntegralPrimitive φ a x := by
        calc
          (((φ x).toReal : ℝ) : EReal) * (t : EReal)
            = ((((y - x) * (φ x).toReal : ℝ) : EReal)) := by
                simpa using hySub.symm
          _ ≤ (((∫ s in x..y, (φ s).toReal) : ℝ) : EReal) :=
            profile_mul_sub_le_integral
              φ a x y hmono ha hxDom hyDom hx (by dsimp [y]; linarith)
          _ =
              intervalIntegralPrimitive φ a y -
                intervalIntegralPrimitive φ a x := by
                symm
                exact primitive_sub_eq_integral_of_mem_domain
                  φ a x y hxDom hyDom
      have htPosE : (0 : EReal) < (t : EReal) := by
        exact_mod_cast ht
      have htNeTop : (t : EReal) ≠ (⊤ : EReal) := by
        simp
      have hDQ :
          directionalDifferenceQuotientAt f (scalarPoint x) (scalarPoint 1) t =
            (intervalIntegralPrimitive φ a y -
                intervalIntegralPrimitive φ a x) / (t : EReal) := by
        dsimp [y]
        rw [directionalDifferenceQuotientAt_scalar_one]
        simp [f, primitive_apply_scalarPoint]
      rw [hDQ]
      exact (EReal.le_div_iff_mul_le htPosE htNeTop).2 hMulLe
    · have hyTop : f (scalarPoint y) = (⊤ : EReal) := by
        dsimp [y, f]
        exact primitive_eq_top_of_not_mem_domain
          φ a (x + t) hyDom
      rw [directionalDifferenceQuotientAt_scalar_one, hyTop]
      rw [EReal.top_sub hxFiniteF.1]
      have htPosE : (0 : EReal) < (t : EReal) := by
        exact_mod_cast ht
      rw [EReal.top_div_of_pos_ne_top htPosE (by simp : (t : EReal) ≠ (⊤ : EReal))]
      exact le_top
  have hnonempty :
      ((Set.Ioi (0 : ℝ)).image fun t : ℝ =>
        directionalDifferenceQuotientAt f (scalarPoint x) (scalarPoint 1) t).Nonempty := by
    refine ⟨directionalDifferenceQuotientAt f (scalarPoint x) (scalarPoint 1) 1, ?_⟩
    exact ⟨1, by simp, rfl⟩
  have hlower :
      (((φ x).toReal : ℝ) : EReal) ≤
        sInf ((Set.Ioi (0 : ℝ)).image fun t : ℝ =>
          directionalDifferenceQuotientAt f (scalarPoint x) (scalarPoint 1) t) := by
    refine le_csInf hnonempty ?_
    intro q hq
    rcases hq with ⟨t, ht, rfl⟩
    exact hquotLower ht
  have hupper :
      (((φ x).toReal : ℝ) : EReal) ≤ upperDirectionalDerivativeAt f (scalarPoint x) (scalarPoint 1) := by
    simpa [(hdirRight (scalarPoint 1)).2.2] using hlower
  rw [rightDerivativeExtension_of_mem hxDom]
  exact hupper

/-- For a monotone profile finite at the anchor and at `x`, the extended left derivative
of its guarded primitive is bounded above by the profile value at `x`. -/
theorem leftDerivative_le_profile_of_finite
    (φ : ℝ → EReal) (a x : ℝ) (hmono : Monotone φ)
    (ha : a ∈ finiteProfileSet φ)
    (hx : x ∈ finiteProfileSet φ) :
    leftDerivativeExtension (intervalIntegralPrimitiveFinOne φ a) x ≤
      (((φ x).toReal : ℝ) : EReal) := by
  classical
  let f : (Fin 1 → ℝ) → EReal := intervalIntegralPrimitiveFinOne φ a
  have hxDom : x ∈ scalarEffectiveDomain f :=
    mem_primitiveDomain_of_finite φ a x hmono ha hx
  have hconv : ConvexFunction f := by
    simpa [f] using intervalIntegralPrimitive_convex φ a hmono ha
  have hxFiniteF : f (scalarPoint x) ≠ (⊤ : EReal) ∧ f (scalarPoint x) ≠ (⊥ : EReal) := by
    refine ⟨?_, ?_⟩
    · exact (mem_scalarEffectiveDomain.mp hxDom).ne
    · exact primitiveFinOne_ne_bot φ a (scalarPoint x)
  have hxFiniteVal :
      intervalIntegralPrimitive φ a x ≠ (⊤ : EReal) ∧
        intervalIntegralPrimitive φ a x ≠ (⊥ : EReal) := by
    exact hxFiniteF
  rcases convex_directionalDerivative_monotone_exists_and_sublinear
      f hconv (scalarPoint x) hxFiniteF with
    ⟨hdirLeft, _hposLeft, _hconvLeft, _hzeroLeft, _hsymmLeft⟩
  have hquotLower :
      ∀ {t : ℝ}, 0 < t →
        -((((φ x).toReal : ℝ) : EReal)) ≤
          directionalDifferenceQuotientAt f (scalarPoint x) (scalarPoint (-1)) t := by
    intro t ht
    let y : ℝ := x - t
    have htPosE : (0 : EReal) < (t : EReal) := by
      exact_mod_cast ht
    have htNeTop : (t : EReal) ≠ (⊤ : EReal) := by
      simp
    have hDQ :
        directionalDifferenceQuotientAt f (scalarPoint x) (scalarPoint (-1)) t =
          (intervalIntegralPrimitive φ a y -
              intervalIntegralPrimitive φ a x) / (t : EReal) := by
      have hstepToY : scalarPoint x + t • scalarPoint (-1) = scalarPoint y := by
        ext i
        fin_cases i
        simp [scalarPoint, y, sub_eq_add_neg, add_comm, add_left_comm, add_assoc]
      rw [directionalDifferenceQuotientAt, hstepToY]
      simp [f, primitive_apply_scalarPoint]
    by_cases hyDom : y ∈ scalarEffectiveDomain f
    · have hIncLe :
          intervalIntegralPrimitive φ a x -
              intervalIntegralPrimitive φ a y ≤
            (t : EReal) * ((((φ x).toReal : ℝ) : EReal)) := by
        have hyx : y < x := by
          dsimp [y]
          linarith
        have hIntLe :
            (((∫ s in y..x, (φ s).toReal) : ℝ) : EReal) ≤
              ((((x - y) * (φ x).toReal : ℝ) : EReal)) :=
          integral_le_profile_mul_sub
            φ a y x hmono ha hyDom hxDom hx hyx
        calc
          intervalIntegralPrimitive φ a x -
              intervalIntegralPrimitive φ a y
            = (((∫ s in y..x, (φ s).toReal) : ℝ) : EReal) := by
                exact primitive_sub_eq_integral_of_mem_domain
                  φ a y x hyDom hxDom
          _ ≤ ((((x - y) * (φ x).toReal : ℝ) : EReal)) := hIntLe
          _ = (t : EReal) * ((((φ x).toReal : ℝ) : EReal)) := by
              have hyEq : x - y = t := by
                dsimp [y]
                ring
              simp [hyEq, mul_comm]
      have hyFiniteF : f (scalarPoint y) ≠ (⊤ : EReal) ∧ f (scalarPoint y) ≠ (⊥ : EReal) := by
        refine ⟨?_, ?_⟩
        · exact (mem_scalarEffectiveDomain.mp hyDom).ne
        · exact primitiveFinOne_ne_bot φ a (scalarPoint y)
      have hyFiniteVal :
          intervalIntegralPrimitive φ a y ≠ (⊤ : EReal) ∧
            intervalIntegralPrimitive φ a y ≠ (⊥ : EReal) := by
        exact hyFiniteF
      have hnegDQ :
          -directionalDifferenceQuotientAt f (scalarPoint x) (scalarPoint (-1)) t =
            (intervalIntegralPrimitive φ a x -
                intervalIntegralPrimitive φ a y) / (t : EReal) := by
        rw [hDQ]
        have htmp :
            -((intervalIntegralPrimitive φ a y -
                  intervalIntegralPrimitive φ a x) / (t : EReal)) =
              (intervalIntegralPrimitive φ a x -
                  intervalIntegralPrimitive φ a y) / (t : EReal) := by
          rw [EReal.div_eq_inv_mul, EReal.div_eq_inv_mul, neg_mul_eq_mul_neg]
          rw [EReal.neg_sub (Or.inl hyFiniteVal.2) (Or.inl hyFiniteVal.1)]
          simp [sub_eq_add_neg, add_comm]
        exact htmp
      have hnegDQLe :
          -directionalDifferenceQuotientAt f (scalarPoint x) (scalarPoint (-1)) t ≤
            (((φ x).toReal : ℝ) : EReal) := by
        rw [hnegDQ]
        exact (EReal.div_le_iff_le_mul htPosE htNeTop).2 hIncLe
      rw [← EReal.neg_le_neg_iff, neg_neg]
      exact hnegDQLe
    · have hyTop : f (scalarPoint y) = (⊤ : EReal) := by
        dsimp [y, f]
        exact primitive_eq_top_of_not_mem_domain
          φ a (x - t) hyDom
      have hyTop' : intervalIntegralPrimitive φ a y = (⊤ : EReal) := by
        exact hyTop
      rw [hDQ, hyTop', EReal.top_sub hxFiniteVal.1]
      rw [EReal.top_div_of_pos_ne_top htPosE htNeTop]
      exact le_top
  have hnonempty :
      ((Set.Ioi (0 : ℝ)).image fun t : ℝ =>
        directionalDifferenceQuotientAt f (scalarPoint x) (scalarPoint (-1)) t).Nonempty := by
    refine ⟨directionalDifferenceQuotientAt f (scalarPoint x) (scalarPoint (-1)) 1, ?_⟩
    exact ⟨1, by simp, rfl⟩
  have hlower :
      -((((φ x).toReal : ℝ) : EReal)) ≤
        sInf ((Set.Ioi (0 : ℝ)).image fun t : ℝ =>
          directionalDifferenceQuotientAt f (scalarPoint x) (scalarPoint (-1)) t) := by
    refine le_csInf hnonempty ?_
    intro q hq
    rcases hq with ⟨t, ht, rfl⟩
    exact hquotLower ht
  have hupper :
      -((((φ x).toReal : ℝ) : EReal)) ≤
        upperDirectionalDerivativeAt f (scalarPoint x) (scalarPoint (-1)) := by
    simpa [(hdirLeft (scalarPoint (-1))).2.2] using hlower
  rw [leftDerivativeExtension_of_mem hxDom]
  rw [← EReal.neg_le_neg_iff, neg_neg]
  exact hupper

/-- For a monotone profile with a finite anchor value, a profile value of `+∞` at a point
of the primitive's effective domain forces its extended right derivative to be `+∞`. -/
theorem rightDerivative_eq_top_of_profile_eq_top
    (φ : ℝ → EReal) (a x : ℝ) (hmono : Monotone φ)
    (ha : a ∈ finiteProfileSet φ)
    (hxDom : x ∈ scalarEffectiveDomain (intervalIntegralPrimitiveFinOne φ a))
    (hxTop : φ x = (⊤ : EReal)) :
    rightDerivativeExtension (intervalIntegralPrimitiveFinOne φ a) x = (⊤ : EReal) := by
  classical
  let f : (Fin 1 → ℝ) → EReal := intervalIntegralPrimitiveFinOne φ a
  have hconv : ConvexFunction f := by
    simpa [f] using intervalIntegralPrimitive_convex φ a hmono ha
  have hxFiniteF : f (scalarPoint x) ≠ (⊤ : EReal) ∧ f (scalarPoint x) ≠ (⊥ : EReal) := by
    refine ⟨?_, ?_⟩
    · exact (mem_scalarEffectiveDomain.mp hxDom).ne
    · exact primitiveFinOne_ne_bot φ a (scalarPoint x)
  have hxFiniteVal :
      intervalIntegralPrimitive φ a x ≠ (⊤ : EReal) ∧
        intervalIntegralPrimitive φ a x ≠ (⊥ : EReal) := by
    exact hxFiniteF
  rcases convex_directionalDerivative_monotone_exists_and_sublinear
      f hconv (scalarPoint x) hxFiniteF with
    ⟨hdirRight, _hposRight, _hconvRight, _hzeroRight, _hsymmRight⟩
  have hquotTop :
      ∀ {t : ℝ}, 0 < t →
        directionalDifferenceQuotientAt f (scalarPoint x) (scalarPoint 1) t = (⊤ : EReal) := by
    intro t ht
    have hyOff : x + t ∉ scalarEffectiveDomain f := by
      exact
        not_mem_primitiveDomain_of_profile_top
          φ a x (x + t) hmono ha hxDom (by linarith) hxTop
    have hyTop :
        intervalIntegralPrimitive φ a (x + t) = (⊤ : EReal) := by
      exact primitive_eq_top_of_not_mem_domain
        φ a (x + t) hyOff
    rw [directionalDifferenceQuotientAt_scalar_one]
    change
      (intervalIntegralPrimitive φ a (x + t) -
          intervalIntegralPrimitive φ a x) / (t : EReal) = (⊤ : EReal)
    rw [hyTop]
    rw [EReal.top_sub hxFiniteVal.1]
    rw [EReal.top_div_of_pos_ne_top (by exact_mod_cast ht) (by simp : (t : EReal) ≠ (⊤ : EReal))]
  have hSet :
      ((Set.Ioi (0 : ℝ)).image fun t : ℝ =>
        directionalDifferenceQuotientAt f (scalarPoint x) (scalarPoint 1) t) = ({⊤} : Set EReal) := by
    ext q
    constructor
    · intro hq
      rcases hq with ⟨t, ht, rfl⟩
      simp [hquotTop ht]
    · intro hq
      simp at hq
      subst hq
      refine ⟨1, by simp, ?_⟩
      exact hquotTop (by norm_num)
  have hupperTop :
      upperDirectionalDerivativeAt f (scalarPoint x) (scalarPoint 1) = (⊤ : EReal) := by
    rw [(hdirRight (scalarPoint 1)).2.2, hSet]
    simp
  exact (rightDerivativeExtension_of_mem hxDom).trans hupperTop

/-- For a monotone profile with a finite anchor value, a profile value of `-∞` at a point
of the primitive's effective domain forces its extended left derivative to be `-∞`. -/
theorem leftDerivative_eq_bot_of_profile_eq_bot
    (φ : ℝ → EReal) (a x : ℝ) (hmono : Monotone φ)
    (ha : a ∈ finiteProfileSet φ)
    (hxDom : x ∈ scalarEffectiveDomain (intervalIntegralPrimitiveFinOne φ a))
    (hxBot : φ x = (⊥ : EReal)) :
    leftDerivativeExtension (intervalIntegralPrimitiveFinOne φ a) x = (⊥ : EReal) := by
  classical
  let f : (Fin 1 → ℝ) → EReal := intervalIntegralPrimitiveFinOne φ a
  have hconv : ConvexFunction f := by
    simpa [f] using intervalIntegralPrimitive_convex φ a hmono ha
  have hxFiniteF : f (scalarPoint x) ≠ (⊤ : EReal) ∧ f (scalarPoint x) ≠ (⊥ : EReal) := by
    refine ⟨?_, ?_⟩
    · exact (mem_scalarEffectiveDomain.mp hxDom).ne
    · exact primitiveFinOne_ne_bot φ a (scalarPoint x)
  have hxFiniteVal :
      intervalIntegralPrimitive φ a x ≠ (⊤ : EReal) ∧
        intervalIntegralPrimitive φ a x ≠ (⊥ : EReal) := by
    exact hxFiniteF
  rcases convex_directionalDerivative_monotone_exists_and_sublinear
      f hconv (scalarPoint x) hxFiniteF with
    ⟨hdirLeft, _hposLeft, _hconvLeft, _hzeroLeft, _hsymmLeft⟩
  have hquotTop :
      ∀ {t : ℝ}, 0 < t →
        directionalDifferenceQuotientAt f (scalarPoint x) (scalarPoint (-1)) t = (⊤ : EReal) := by
    intro t ht
    let y : ℝ := x - t
    have hyOff : y ∉ scalarEffectiveDomain f := by
      exact
        not_mem_primitiveDomain_of_profile_bot
          φ a x y hmono ha hxDom (by dsimp [y]; linarith) hxBot
    have hyTop :
        intervalIntegralPrimitive φ a y = (⊤ : EReal) := by
      exact primitive_eq_top_of_not_mem_domain
        φ a y hyOff
    have hDQ :
        directionalDifferenceQuotientAt f (scalarPoint x) (scalarPoint (-1)) t =
          (intervalIntegralPrimitive φ a y -
              intervalIntegralPrimitive φ a x) / (t : EReal) := by
      have hstepToY : scalarPoint x + t • scalarPoint (-1) = scalarPoint y := by
        ext i
        fin_cases i
        simp [scalarPoint, y, sub_eq_add_neg]
      rw [directionalDifferenceQuotientAt, hstepToY]
      simp [f, primitive_apply_scalarPoint]
    rw [hDQ, hyTop, EReal.top_sub hxFiniteVal.1]
    rw [EReal.top_div_of_pos_ne_top (by exact_mod_cast ht) (by simp : (t : EReal) ≠ (⊤ : EReal))]
  have hSet :
      ((Set.Ioi (0 : ℝ)).image fun t : ℝ =>
        directionalDifferenceQuotientAt f (scalarPoint x) (scalarPoint (-1)) t) = ({⊤} : Set EReal) := by
    ext q
    constructor
    · intro hq
      rcases hq with ⟨t, ht, rfl⟩
      simp [hquotTop ht]
    · intro hq
      simp at hq
      subst hq
      refine ⟨1, by simp, ?_⟩
      exact hquotTop (by norm_num)
  have hupperTop :
      upperDirectionalDerivativeAt f (scalarPoint x) (scalarPoint (-1)) = (⊤ : EReal) := by
    rw [(hdirLeft (scalarPoint (-1))).2.2, hSet]
    simp
  exact (leftDerivativeExtension_of_mem hxDom).trans
    ((congrArg (fun z : EReal => -z) hupperTop).trans EReal.neg_top)

/-- On the effective domain of the guarded primitive of a monotone profile with a finite
anchor value, the profile lies between the extended left and right derivatives. -/
theorem intervalIntegralPrimitive_derivativeBand
    (φ : ℝ → EReal) (a x : ℝ) (hmono : Monotone φ)
    (ha : a ∈ finiteProfileSet φ)
    (hxDom : x ∈ scalarEffectiveDomain (intervalIntegralPrimitiveFinOne φ a)) :
    leftDerivativeExtension (intervalIntegralPrimitiveFinOne φ a) x ≤ φ x ∧
      φ x ≤ rightDerivativeExtension (intervalIntegralPrimitiveFinOne φ a) x := by
  classical
  by_cases hxTop : φ x = (⊤ : EReal)
  · constructor
    · rw [hxTop]
      exact le_top
    · rw [hxTop,
        rightDerivative_eq_top_of_profile_eq_top
          φ a x hmono ha hxDom hxTop]
  · by_cases hxBot : φ x = (⊥ : EReal)
    · constructor
      · rw [leftDerivative_eq_bot_of_profile_eq_bot
          φ a x hmono ha hxDom hxBot, hxBot]
      · rw [hxBot]
        exact bot_le
    · have hxFinite : x ∈ finiteProfileSet φ := ⟨hxTop, hxBot⟩
      have hxCoe : (((φ x).toReal : ℝ) : EReal) = φ x := EReal.coe_toReal hxTop hxBot
      constructor
      · simpa [hxCoe] using
          leftDerivative_le_profile_of_finite
            φ a x hmono ha hxFinite
      · simpa [hxCoe] using
          profile_le_rightDerivative_of_finite
            φ a x hmono ha hxFinite

/-- The guarded primitive of a monotone profile with a finite anchor value is lower
semicontinuous strictly to the right of its effective domain, including at an excluded
right endpoint. At such an endpoint, bounded integrals along an approaching sequence
would force integrability up to the endpoint after subtracting the anchor profile value. -/
theorem lowerSemicontinuousAt_intervalIntegralPrimitive_of_right
    (φ : ℝ → EReal) (a x : ℝ) (hmono : Monotone φ)
    (ha : a ∈ finiteProfileSet φ)
    (hxRight : IsRightOfScalarEffectiveDomain (intervalIntegralPrimitiveFinOne φ a) x) :
    LowerSemicontinuousAt (intervalIntegralPrimitive φ a) x := by
  classical
  let f : (Fin 1 → ℝ) → EReal := intervalIntegralPrimitiveFinOne φ a
  let F : ℝ → EReal := intervalIntegralPrimitive φ a
  have haDom : a ∈ scalarEffectiveDomain f :=
    anchor_mem_primitiveDomain φ a
  have hax : a < x := hxRight a haDom
  have hxOff : x ∉ scalarEffectiveDomain f := by
    intro hxDom
    exact (lt_irrefl x) (hxRight x hxDom)
  have hxTop : F x = (⊤ : EReal) := by
    exact
      primitive_eq_top_of_not_mem_domain φ a x hxOff
  intro b hb
  have hbTop : b < (⊤ : EReal) := hxTop ▸ hb
  by_cases hbBot : b = (⊥ : EReal)
  · subst hbBot
    refine Filter.mem_of_superset Filter.univ_mem ?_
    intro z _hz
    simpa [F] using
      (bot_lt_iff_ne_bot.2 (primitive_ne_bot φ a z))
  have hbCoe : (((b.toReal : ℝ) : EReal)) = b := by
    simpa using (EReal.coe_toReal hbTop.ne hbBot)
  by_cases hgap : ∃ y, y ∈ Set.Ioo a x ∧ y ∉ scalarEffectiveDomain f
  · rcases hgap with ⟨y, hy, hyOff⟩
    have hyRight :
        IsRightOfScalarEffectiveDomain f y := by
      rcases
          primitive_exterior_of_not_mem_domain
            φ a y hmono ha hyOff with
        hyRight | hyLeft
      · exact hyRight
      · exfalso
        exact (not_lt_of_ge hy.1.le) (hyLeft a haDom)
    refine Filter.mem_of_superset (Ioi_mem_nhds hy.2) ?_
    intro z hz
    have hzOff : z ∉ scalarEffectiveDomain f := by
      intro hzDom
      exact (not_lt_of_ge hz.le) (hyRight z hzDom)
    have hzTop : F z = (⊤ : EReal) := by
      exact
        primitive_eq_top_of_not_mem_domain φ a z hzOff
    simpa [F, hzTop] using hbTop
  · have hAllDom : ∀ y ∈ Set.Ioo a x, y ∈ scalarEffectiveDomain f := by
      intro y hy
      by_contra hyOff
      exact hgap ⟨y, hy, hyOff⟩
    by_contra hNotEventually
    have hfreqLe : ∃ᶠ z in nhds x, F z ≤ ((b.toReal : ℝ) : EReal) := by
      have hfreqNot : ∃ᶠ z in nhds x, ¬ b < F z :=
        (Filter.not_eventually.1 hNotEventually)
      exact hfreqNot.mono (fun z hz => by simpa [hbCoe] using not_lt.mp hz)
    have hfreqBounded :
        ∃ᶠ z in nhds x, z ∈ {z : ℝ | F z ≤ ((b.toReal : ℝ) : EReal)} ∩ Set.Ioi a := by
      exact
        (hfreqLe.and_eventually (Ioi_mem_nhds hax)).mono
          (fun z hz => ⟨hz.1, hz.2⟩)
    have hxClosure :
        x ∈ closure ({z : ℝ | F z ≤ ((b.toReal : ℝ) : EReal)} ∩ Set.Ioi a) :=
      (mem_closure_iff_frequently.2 hfreqBounded)
    rcases (mem_closure_iff_seq_limit.1 hxClosure) with ⟨u, hu_mem, hu_tend⟩
    have hu_a : ∀ n, a < u n := fun n => (hu_mem n).2
    have hu_le :
        ∀ n, F (u n) ≤ ((b.toReal : ℝ) : EReal) := fun n => (hu_mem n).1
    have huDom : ∀ n, u n ∈ scalarEffectiveDomain f := by
      intro n
      have huLtTop : F (u n) < (⊤ : EReal) :=
        lt_of_le_of_lt (hu_le n) (by simp)
      exact mem_scalarEffectiveDomain.mpr huLtTop
    have hu_lt_x : ∀ n, u n < x := fun n => hxRight (u n) (huDom n)
    let c : ℝ := (φ a).toReal
    let ψ : ℝ → ℝ := fun t => (φ t).toReal - c
    have hfi : ∀ n, MeasureTheory.IntegrableOn ψ (Set.Ioc a (u n)) := by
      intro n
      have hInt :
          IntervalIntegrable (fun t : ℝ => (φ t).toReal) MeasureTheory.volume a (u n) :=
        (primitive_guards_of_mem_domain
          φ a (u n) (huDom n)).2
      have hConst :
          IntervalIntegrable (fun _ : ℝ => c) MeasureTheory.volume a (u n) := by
        simpa using (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => c)
          MeasureTheory.volume a (u n))
      have hPsi : IntervalIntegrable ψ MeasureTheory.volume a (u n) := hInt.sub hConst
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (hu_a n).le] at hPsi
      simpa [ψ] using hPsi
    have hbound :
        ∀ᶠ n in Filter.atTop,
          (∫ t in Set.Ioc a (u n), ‖ψ t‖) ≤ b.toReal + |c| * (x - a) := by
      refine Filter.Eventually.of_forall ?_
      intro n
      have hOpenUn :
          ∀ t ∈ Set.uIoo a (u n), φ t ≠ (⊤ : EReal) ∧ φ t ≠ (⊥ : EReal) :=
        (primitive_guards_of_mem_domain
          φ a (u n) (huDom n)).1
      have hNormEq :
          ∫ t in Set.Ioc a (u n), ‖ψ t‖ = ∫ t in Set.Ioc a (u n), ψ t := by
        calc
          ∫ t in Set.Ioc a (u n), ‖ψ t‖ =
              ∫ t in Set.Ioo a (u n), ‖ψ t‖ := by
                simpa using
                  (MeasureTheory.integral_Ioc_eq_integral_Ioo
                    (μ := MeasureTheory.volume) (f := fun t : ℝ => ‖ψ t‖)
                    (x := a) (y := u n))
          _ = ∫ t in Set.Ioo a (u n), ψ t := by
                refine MeasureTheory.integral_congr_ae ?_
                refine (MeasureTheory.ae_restrict_iff' measurableSet_Ioo).2 ?_
                refine Filter.Eventually.of_forall ?_
                intro t ht
                have htFinite :
                    t ∈ finiteProfileSet φ :=
                  hOpenUn t (by
                    simpa [Set.uIoo_of_lt (hu_a n)] using ht)
                have hnonneg : 0 ≤ ψ t := by
                  dsimp [ψ, c]
                  exact sub_nonneg.mpr
                    (EReal.toReal_le_toReal (hmono ht.1.le) ha.2 htFinite.1)
                simp [Real.norm_eq_abs, ψ, abs_of_nonneg hnonneg]
          _ = ∫ t in Set.Ioc a (u n), ψ t := by
                symm
                simpa using
                  (MeasureTheory.integral_Ioc_eq_integral_Ioo
                    (μ := MeasureTheory.volume) (f := ψ)
                    (x := a) (y := u n))
      have huEq :
          F (u n) = (((∫ t in a..u n, (φ t).toReal) : ℝ) : EReal) := by
        simpa [F, f] using
          primitive_eq_integral_of_mem_domain
            φ a (u n) (huDom n)
      have hIntLe :
          ∫ t in a..u n, (φ t).toReal ≤ b.toReal := by
        have hE :
            (((∫ t in a..u n, (φ t).toReal) : ℝ) : EReal) ≤ ((b.toReal : ℝ) : EReal) := by
          simpa [huEq] using hu_le n
        exact EReal.toReal_le_toReal hE (by simp) (by simp)
      let I : ℝ := ∫ t in a..u n, (φ t).toReal
      have hIntLe' : I ≤ b.toReal := by
        simpa [I] using hIntLe
      have hEqInterval :
          ∫ t in Set.Ioc a (u n), ψ t = ∫ t in a..u n, ψ t := by
        symm
        exact intervalIntegral.integral_of_le (hu_a n).le
      have hEqDiff :
          ∫ t in a..u n, ψ t =
            I - c * (u n - a) := by
        have hConstInt :
            IntervalIntegrable (fun _ : ℝ => c) MeasureTheory.volume a (u n) := by
          simpa using (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => c)
            MeasureTheory.volume a (u n))
        have hConstEval :
            ∫ t in a..u n, (fun _ : ℝ => c) t = c * (u n - a) := by
          rw [intervalIntegral.integral_const]
          simpa [smul_eq_mul, sub_mul, mul_comm]
        rw [show ψ = fun t : ℝ => (φ t).toReal - (fun _ : ℝ => c) t by
          funext t
          simp [ψ]]
        rw [intervalIntegral.integral_sub
          ((primitive_guards_of_mem_domain
            φ a (u n) (huDom n)).2) hConstInt]
        rw [hConstEval]
      have hlen_nonneg : 0 ≤ u n - a := sub_nonneg.mpr (hu_a n).le
      have hlen_le : u n - a ≤ x - a := by
        exact sub_le_sub_right (hu_lt_x n).le a
      have hterm :
          -(c * (u n - a)) ≤ |c| * (x - a) := by
        have hterm1 : (-c) * (u n - a) ≤ |c| * (u n - a) := by
          exact mul_le_mul_of_nonneg_right (neg_le_abs c) hlen_nonneg
        have hterm2 : |c| * (u n - a) ≤ |c| * (x - a) := by
          exact mul_le_mul_of_nonneg_left hlen_le (abs_nonneg c)
        simpa [neg_mul] using le_trans hterm1 hterm2
      calc
        ∫ t in Set.Ioc a (u n), ‖ψ t‖ = ∫ t in a..u n, ψ t := by
          rw [hNormEq, hEqInterval]
        _ = I - c * (u n - a) := hEqDiff
        _ ≤ b.toReal - c * (u n - a) := by
          exact sub_le_sub_right hIntLe' (c * (u n - a))
        _ ≤ b.toReal + |c| * (x - a) := by
          simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using
            (add_le_add_left hterm b.toReal)
    have hIntOn :
        MeasureTheory.IntegrableOn ψ (Set.Ioc a x) := by
      exact
        MeasureTheory.integrableOn_Ioc_of_intervalIntegral_norm_bounded_right
          (I := b.toReal + |c| * (x - a)) (a := a) (b₀ := x)
          (f := ψ) hfi hu_tend hbound
    have hConstOn : MeasureTheory.IntegrableOn (fun _ : ℝ => c) (Set.Ioc a x) := by
      simpa using
        (MeasureTheory.integrableOn_const (s := Set.Ioc a x) (C := c) (μ := MeasureTheory.volume))
    have hToRealOn :
        MeasureTheory.IntegrableOn (fun t : ℝ => (φ t).toReal) (Set.Ioc a x) := by
      have hEq :
          (fun t : ℝ => (φ t).toReal) = fun t : ℝ => ψ t + c := by
        funext t
        dsimp [ψ, c]
        ring
      rw [hEq]
      exact hIntOn.add hConstOn
    have hFiniteOpenX :
        ∀ t ∈ Set.uIoo a x, φ t ≠ (⊤ : EReal) ∧ φ t ≠ (⊥ : EReal) := by
      intro t ht
      have htIoo : t ∈ Set.Ioo a x := by
        simpa [Set.uIoo_of_lt hax] using ht
      let y : ℝ := (t + x) / 2
      have hyIoo : y ∈ Set.Ioo a x := by
        dsimp [y]
        constructor <;> nlinarith [htIoo.1, htIoo.2]
      have hyDom : y ∈ scalarEffectiveDomain f := hAllDom y hyIoo
      have hOpenY :
          ∀ s ∈ Set.uIoo a y, φ s ≠ (⊤ : EReal) ∧ φ s ≠ (⊥ : EReal) :=
        (primitive_guards_of_mem_domain
          φ a y hyDom).1
      exact hOpenY t (by
        have hty : t < y := by
          dsimp [y]
          nlinarith [htIoo.2]
        simpa [Set.uIoo_of_lt (lt_trans htIoo.1 hty)] using (show t ∈ Set.Ioo a y from ⟨htIoo.1, hty⟩))
    have hIntX :
        IntervalIntegrable (fun t : ℝ => (φ t).toReal) MeasureTheory.volume a x := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hax.le]
      exact hToRealOn
    have hxVal :
        F x = (((∫ t in a..x, (φ t).toReal) : ℝ) : EReal) := by
      dsimp [F, intervalIntegralPrimitive]
      rw [ite_eq_left hFiniteOpenX, ite_eq_left hIntX]
    have hxNotTop' : F x ≠ (⊤ : EReal) := by
      rw [hxVal]
      simp
    exact hxNotTop' hxTop

/-- The guarded primitive of a monotone profile with a finite anchor value is lower
semicontinuous strictly to the left of its effective domain, including at an excluded
left endpoint. Bounded primitive values approaching that endpoint from the right would
force the defining integral to extend to it. -/
theorem lowerSemicontinuousAt_intervalIntegralPrimitive_of_left
    (φ : ℝ → EReal) (a x : ℝ) (hmono : Monotone φ)
    (ha : a ∈ finiteProfileSet φ)
    (hxLeft : IsLeftOfScalarEffectiveDomain (intervalIntegralPrimitiveFinOne φ a) x) :
    LowerSemicontinuousAt (intervalIntegralPrimitive φ a) x := by
  classical
  let f : (Fin 1 → ℝ) → EReal := intervalIntegralPrimitiveFinOne φ a
  let F : ℝ → EReal := intervalIntegralPrimitive φ a
  have haDom : a ∈ scalarEffectiveDomain f :=
    anchor_mem_primitiveDomain φ a
  have hxa : x < a := hxLeft a haDom
  have hxOff : x ∉ scalarEffectiveDomain f := by
    intro hxDom
    exact (lt_irrefl x) (hxLeft x hxDom)
  have hxTop : F x = (⊤ : EReal) := by
    exact
      primitive_eq_top_of_not_mem_domain φ a x hxOff
  intro b hb
  have hbTop : b < (⊤ : EReal) := hxTop ▸ hb
  by_cases hbBot : b = (⊥ : EReal)
  · subst hbBot
    refine Filter.mem_of_superset Filter.univ_mem ?_
    intro z _hz
    simpa [F] using
      (bot_lt_iff_ne_bot.2 (primitive_ne_bot φ a z))
  have hbCoe : (((b.toReal : ℝ) : EReal)) = b := by
    simpa using (EReal.coe_toReal hbTop.ne hbBot)
  by_cases hgap : ∃ y, y ∈ Set.Ioo x a ∧ y ∉ scalarEffectiveDomain f
  · rcases hgap with ⟨y, hy, hyOff⟩
    have hyLeft :
        IsLeftOfScalarEffectiveDomain f y := by
      rcases
          primitive_exterior_of_not_mem_domain
            φ a y hmono ha hyOff with
        hyRight | hyLeft
      · exfalso
        exact (not_lt_of_ge hy.2.le) (hyRight a haDom)
      · exact hyLeft
    refine Filter.mem_of_superset (Iio_mem_nhds hy.1) ?_
    intro z hz
    have hzOff : z ∉ scalarEffectiveDomain f := by
      intro hzDom
      exact (not_lt_of_ge hz.le) (hyLeft z hzDom)
    have hzTop : F z = (⊤ : EReal) := by
      exact
        primitive_eq_top_of_not_mem_domain φ a z hzOff
    simpa [F, hzTop] using hbTop
  · have hAllDom : ∀ y ∈ Set.Ioo x a, y ∈ scalarEffectiveDomain f := by
      intro y hy
      by_contra hyOff
      exact hgap ⟨y, hy, hyOff⟩
    by_contra hNotEventually
    have hfreqLe : ∃ᶠ z in nhds x, F z ≤ ((b.toReal : ℝ) : EReal) := by
      have hfreqNot : ∃ᶠ z in nhds x, ¬ b < F z :=
        (Filter.not_eventually.1 hNotEventually)
      exact hfreqNot.mono (fun z hz => by simpa [hbCoe] using not_lt.mp hz)
    have hfreqBounded :
        ∃ᶠ z in nhds x, z ∈ {z : ℝ | F z ≤ ((b.toReal : ℝ) : EReal)} ∩ Set.Iio a := by
      exact
        (hfreqLe.and_eventually (Iio_mem_nhds hxa)).mono
          (fun z hz => ⟨hz.1, hz.2⟩)
    have hxClosure :
        x ∈ closure ({z : ℝ | F z ≤ ((b.toReal : ℝ) : EReal)} ∩ Set.Iio a) :=
      (mem_closure_iff_frequently.2 hfreqBounded)
    rcases (mem_closure_iff_seq_limit.1 hxClosure) with ⟨u, hu_mem, hu_tend⟩
    have hu_a : ∀ n, u n < a := fun n => (hu_mem n).2
    have hu_le :
        ∀ n, F (u n) ≤ ((b.toReal : ℝ) : EReal) := fun n => (hu_mem n).1
    have huDom : ∀ n, u n ∈ scalarEffectiveDomain f := by
      intro n
      have huLtTop : F (u n) < (⊤ : EReal) :=
        lt_of_le_of_lt (hu_le n) (by simp)
      exact mem_scalarEffectiveDomain.mpr huLtTop
    have hx_lt_u : ∀ n, x < u n := fun n => hxLeft (u n) (huDom n)
    let c : ℝ := (φ a).toReal
    let ψ : ℝ → ℝ := fun t => c - (φ t).toReal
    have hfi : ∀ n, MeasureTheory.IntegrableOn ψ (Set.Ioc (u n) a) := by
      intro n
      have hInt :
          IntervalIntegrable (fun t : ℝ => (φ t).toReal) MeasureTheory.volume (u n) a :=
        (primitive_guards_of_mem_domain
          φ a (u n) (huDom n)).2.symm
      have hConst :
          IntervalIntegrable (fun _ : ℝ => c) MeasureTheory.volume (u n) a := by
        simpa using (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => c)
          MeasureTheory.volume (u n) a)
      have hPsi : IntervalIntegrable ψ MeasureTheory.volume (u n) a := hConst.sub hInt
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (hu_a n).le] at hPsi
      simpa [ψ] using hPsi
    have hbound :
        ∀ᶠ n in Filter.atTop,
          (∫ t in Set.Ioc (u n) a, ‖ψ t‖) ≤ b.toReal + |c| * (a - x) := by
      refine Filter.Eventually.of_forall ?_
      intro n
      have hOpenUn :
          ∀ t ∈ Set.uIoo a (u n), φ t ≠ (⊤ : EReal) ∧ φ t ≠ (⊥ : EReal) :=
        (primitive_guards_of_mem_domain
          φ a (u n) (huDom n)).1
      have hNormEq :
          ∫ t in Set.Ioc (u n) a, ‖ψ t‖ = ∫ t in Set.Ioc (u n) a, ψ t := by
        calc
          ∫ t in Set.Ioc (u n) a, ‖ψ t‖ =
              ∫ t in Set.Ioo (u n) a, ‖ψ t‖ := by
                simpa using
                  (MeasureTheory.integral_Ioc_eq_integral_Ioo
                    (μ := MeasureTheory.volume) (f := fun t : ℝ => ‖ψ t‖)
                    (x := u n) (y := a))
          _ = ∫ t in Set.Ioo (u n) a, ψ t := by
                refine MeasureTheory.integral_congr_ae ?_
                refine (MeasureTheory.ae_restrict_iff' measurableSet_Ioo).2 ?_
                refine Filter.Eventually.of_forall ?_
                intro t ht
                have htFinite :
                    t ∈ finiteProfileSet φ :=
                  hOpenUn t (by
                    simpa [Set.uIoo_of_ge (hu_a n).le] using ht)
                have hnonneg : 0 ≤ ψ t := by
                  dsimp [ψ, c]
                  exact sub_nonneg.mpr
                    (EReal.toReal_le_toReal (hmono ht.2.le) htFinite.2 ha.1)
                simp [Real.norm_eq_abs, ψ, abs_of_nonneg hnonneg]
          _ = ∫ t in Set.Ioc (u n) a, ψ t := by
                symm
                simpa using
                  (MeasureTheory.integral_Ioc_eq_integral_Ioo
                    (μ := MeasureTheory.volume) (f := ψ)
                    (x := u n) (y := a))
      have huEq :
          F (u n) = (((∫ t in a..u n, (φ t).toReal) : ℝ) : EReal) := by
        simpa [F, f] using
          primitive_eq_integral_of_mem_domain
            φ a (u n) (huDom n)
      have hIntLe :
          ∫ t in a..u n, (φ t).toReal ≤ b.toReal := by
        have hE :
            (((∫ t in a..u n, (φ t).toReal) : ℝ) : EReal) ≤ ((b.toReal : ℝ) : EReal) := by
          simpa [huEq] using hu_le n
        exact EReal.toReal_le_toReal hE (by simp) (by simp)
      let I : ℝ := ∫ t in a..u n, (φ t).toReal
      have hIntLe' : I ≤ b.toReal := by
        simpa [I] using hIntLe
      have hEqInterval :
          ∫ t in Set.Ioc (u n) a, ψ t = ∫ t in u n..a, ψ t := by
        symm
        exact intervalIntegral.integral_of_le (hu_a n).le
      have hEqDiff :
          ∫ t in u n..a, ψ t = c * (a - u n) + I := by
        have hConstInt :
            IntervalIntegrable (fun _ : ℝ => c) MeasureTheory.volume (u n) a := by
          simpa using (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => c)
            MeasureTheory.volume (u n) a)
        have hConstEval :
            ∫ t in u n..a, (fun _ : ℝ => c) t = c * (a - u n) := by
          rw [intervalIntegral.integral_const]
          simp [smul_eq_mul, mul_comm]
        rw [show ψ = fun t : ℝ => (fun _ : ℝ => c) t - (φ t).toReal by
          funext t
          simp [ψ]]
        rw [intervalIntegral.integral_sub hConstInt
          ((primitive_guards_of_mem_domain
            φ a (u n) (huDom n)).2.symm)]
        rw [hConstEval]
        have hSymm :
            ∫ t in u n..a, (φ t).toReal = -I := by
          rw [intervalIntegral.integral_symm]
        rw [hSymm]
        ring
      have hlen_nonneg : 0 ≤ a - u n := sub_nonneg.mpr (hu_a n).le
      have hlen_le : a - u n ≤ a - x := by
        exact sub_le_sub_left (hx_lt_u n).le a
      have hterm :
          c * (a - u n) ≤ |c| * (a - x) := by
        have hterm1 : c * (a - u n) ≤ |c| * (a - u n) := by
          exact mul_le_mul_of_nonneg_right (le_abs_self c) hlen_nonneg
        have hterm2 : |c| * (a - u n) ≤ |c| * (a - x) := by
          exact mul_le_mul_of_nonneg_left hlen_le (abs_nonneg c)
        exact le_trans hterm1 hterm2
      calc
        ∫ t in Set.Ioc (u n) a, ‖ψ t‖ = ∫ t in u n..a, ψ t := by
          rw [hNormEq, hEqInterval]
        _ = c * (a - u n) + I := hEqDiff
        _ ≤ c * (a - u n) + b.toReal := by
          linarith
        _ ≤ b.toReal + |c| * (a - x) := by
          linarith
    have hIntOn :
        MeasureTheory.IntegrableOn ψ (Set.Ioc x a) := by
      exact
        MeasureTheory.integrableOn_Ioc_of_intervalIntegral_norm_bounded_left
          (I := b.toReal + |c| * (a - x)) (a := u) (a₀ := x) (b := a)
          (f := ψ) hfi hu_tend hbound
    have hConstOn : MeasureTheory.IntegrableOn (fun _ : ℝ => c) (Set.Ioc x a) := by
      simpa using
        (MeasureTheory.integrableOn_const (s := Set.Ioc x a) (C := c) (μ := MeasureTheory.volume))
    have hToRealOn :
        MeasureTheory.IntegrableOn (fun t : ℝ => (φ t).toReal) (Set.Ioc x a) := by
      have hEq :
          (fun t : ℝ => (φ t).toReal) = fun t : ℝ => c - ψ t := by
        funext t
        dsimp [ψ, c]
        ring
      rw [hEq]
      exact hConstOn.sub hIntOn
    have hFiniteOpenX :
        ∀ t ∈ Set.uIoo a x, φ t ≠ (⊤ : EReal) ∧ φ t ≠ (⊥ : EReal) := by
      intro t ht
      have htIoo : t ∈ Set.Ioo x a := by
        simpa [Set.uIoo_of_gt hxa] using ht
      let y : ℝ := (x + t) / 2
      have hyIoo : y ∈ Set.Ioo x a := by
        dsimp [y]
        constructor <;> nlinarith [htIoo.1, htIoo.2]
      have hyDom : y ∈ scalarEffectiveDomain f := hAllDom y hyIoo
      have hOpenY :
          ∀ s ∈ Set.uIoo a y, φ s ≠ (⊤ : EReal) ∧ φ s ≠ (⊥ : EReal) :=
        (primitive_guards_of_mem_domain
          φ a y hyDom).1
      exact hOpenY t (by
        have hyt : y < t := by
          dsimp [y]
          nlinarith [htIoo.1]
        simpa [Set.uIoo_of_ge hyIoo.2.le] using (show t ∈ Set.Ioo y a from ⟨hyt, htIoo.2⟩))
    have hIntX' :
        IntervalIntegrable (fun t : ℝ => (φ t).toReal) MeasureTheory.volume x a := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hxa.le]
      exact hToRealOn
    have hIntX :
        IntervalIntegrable (fun t : ℝ => (φ t).toReal) MeasureTheory.volume a x := hIntX'.symm
    have hxVal :
        F x = (((∫ t in a..x, (φ t).toReal) : ℝ) : EReal) := by
      dsimp [F, intervalIntegralPrimitive]
      rw [ite_eq_left hFiniteOpenX, ite_eq_left hIntX]
    have hxNotTop' : F x ≠ (⊤ : EReal) := by
      rw [hxVal]
      simp
    exact hxNotTop' hxTop


/-- Between two points of its effective domain, the guarded primitive is continuous
on the entire unordered closed interval joining them. -/
theorem continuousOn_intervalIntegralPrimitive_uIcc
    (φ : ℝ → EReal) (a x y : ℝ) (hmono : Monotone φ)
    (ha : a ∈ finiteProfileSet φ)
    (hx : x ∈ scalarEffectiveDomain (intervalIntegralPrimitiveFinOne φ a))
    (hy : y ∈ scalarEffectiveDomain (intervalIntegralPrimitiveFinOne φ a)) :
    ContinuousOn (intervalIntegralPrimitive φ a) (Set.uIcc x y) := by
  have hInt := intervalIntegrable_of_mem_primitiveDomain φ a x y hx hy
  have hCont :
      ContinuousOn (fun z : ℝ => ∫ t in x..z, (φ t).toReal) (Set.uIcc x y) :=
    intervalIntegral.continuousOn_primitive_interval' hInt (by simp)
  have hModel :
      ContinuousOn
        (fun z : ℝ => (((∫ t in x..z, (φ t).toReal) +
          (intervalIntegralPrimitive φ a x).toReal : ℝ) : EReal)) (Set.uIcc x y) :=
    continuous_coe_real_ereal.comp_continuousOn (hCont.add continuousOn_const)
  apply hModel.congr
  intro z hz
  have hzDom := (primitiveDomain_convex φ a hmono ha).ordConnected.uIcc_subset hx hy hz
  have hxCoe :
      ((intervalIntegralPrimitive φ a x).toReal : EReal) = intervalIntegralPrimitive φ a x := by
    rw [primitive_eq_integral_of_mem_domain φ a x hx, EReal.toReal_coe]
  have hSub := primitive_sub_eq_integral_of_mem_domain φ a x z hx hzDom
  calc
    intervalIntegralPrimitive φ a z =
        (intervalIntegralPrimitive φ a z - ((intervalIntegralPrimitive φ a x).toReal : EReal)) +
          ((intervalIntegralPrimitive φ a x).toReal : EReal) :=
      (EReal.sub_add_cancel
        (a := intervalIntegralPrimitive φ a z) (b := (intervalIntegralPrimitive φ a x).toReal)).symm
    _ = _ := by
      dsimp only
      rw [EReal.coe_add, hxCoe, hSub]

private theorem primitive_lowerSemicontinuousAt_of_mem_domain
    (φ : ℝ → EReal) (a x : ℝ) (hmono : Monotone φ)
    (ha : a ∈ finiteProfileSet φ)
    (hx : x ∈ scalarEffectiveDomain (intervalIntegralPrimitiveFinOne φ a)) :
    LowerSemicontinuousAt (intervalIntegralPrimitive φ a) x := by
  let D := scalarEffectiveDomain (intervalIntegralPrimitiveFinOne φ a)
  let F := intervalIntegralPrimitive φ a
  have hLeft : LowerSemicontinuousWithinAt F (Set.Iio x) x := by
    by_cases h : ∃ y ∈ D, y < x
    · obtain ⟨y, hy, hyx⟩ := h
      have hCont := continuousOn_intervalIntegralPrimitive_uIcc φ a y x hmono ha hy hx
      have hAt : ContinuousWithinAt F (Set.uIcc y x) x :=
        hCont.continuousWithinAt (by
          rw [Set.uIcc_of_le hyx.le]
          exact ⟨hyx.le, le_rfl⟩)
      have hMem : Set.uIcc y x ∈ nhdsWithin x (Set.Iio x) := by
        rw [Set.uIcc_of_le hyx.le]
        exact nhdsWithin_mono x Set.Iio_subset_Iic_self (Icc_mem_nhdsLE hyx)
      exact (hAt.mono_of_mem_nhdsWithin hMem).lowerSemicontinuousWithinAt
    · intro b hb
      refine Filter.mem_of_superset self_mem_nhdsWithin ?_
      intro z hz
      have hzOff : z ∉ D := fun hzDom => h ⟨z, hzDom, hz⟩
      change b < F z
      rw [show F z = ⊤ from primitive_eq_top_of_not_mem_domain φ a z hzOff]
      exact hb.trans_le le_top
  have hRight : LowerSemicontinuousWithinAt F (Set.Ici x) x := by
    by_cases h : ∃ y ∈ D, x < y
    · obtain ⟨y, hy, hxy⟩ := h
      have hCont := continuousOn_intervalIntegralPrimitive_uIcc φ a x y hmono ha hx hy
      have hAt : ContinuousWithinAt F (Set.uIcc x y) x :=
        hCont.continuousWithinAt (by
          rw [Set.uIcc_of_le hxy.le]
          exact ⟨le_rfl, hxy.le⟩)
      have hMem : Set.uIcc x y ∈ nhdsWithin x (Set.Ici x) := by
        rw [Set.uIcc_of_le hxy.le]
        exact Icc_mem_nhdsGE hxy
      exact (hAt.mono_of_mem_nhdsWithin hMem).lowerSemicontinuousWithinAt
    · intro b hb
      refine Filter.mem_of_superset self_mem_nhdsWithin ?_
      intro z hz
      rcases eq_or_lt_of_le (Set.mem_Ici.mp hz) with rfl | hxz
      · exact hb
      · have hzOff : z ∉ D := fun hzDom => h ⟨z, hzDom, hxz⟩
        change b < F z
        rw [show F z = ⊤ from primitive_eq_top_of_not_mem_domain φ a z hzOff]
        exact hb.trans_le le_top
  intro b hb
  have hSplit : nhdsWithin x (Set.Iio x) ⊔ nhdsWithin x (Set.Ici x) = nhds x := by
    simpa [nhdsWithin_univ] using
      (nhdsWithinLT_sup_nhdsWithinGE (s := (Set.univ : Set ℝ)) x)
  rw [← hSplit]
  exact Filter.mem_sup.mpr ⟨hLeft b hb, hRight b hb⟩

private theorem primitive_global_scalarBand
    (φ : ℝ → EReal) (a x : ℝ) (hmono : Monotone φ) (ha : a ∈ finiteProfileSet φ) :
    leftDerivativeExtension (intervalIntegralPrimitiveFinOne φ a) x ≤ φ x ∧
      φ x ≤ rightDerivativeExtension (intervalIntegralPrimitiveFinOne φ a) x := by
  let f := intervalIntegralPrimitiveFinOne φ a
  have haDom : a ∈ scalarEffectiveDomain f := anchor_mem_primitiveDomain φ a
  by_cases hx : x ∈ scalarEffectiveDomain f
  · exact intervalIntegralPrimitive_derivativeBand φ a x hmono ha hx
  · have hxNotFinite : x ∉ finiteProfileSet φ :=
      fun h => hx (mem_primitiveDomain_of_finite φ a x hmono ha h)
    rcases primitive_exterior_of_not_mem_domain φ a x hmono ha hx with hRight | hLeft
    · have hNotBot : φ x ≠ ⊥ := by
        intro hBot
        exact ha.2 (le_bot_iff.mp (hBot ▸ hmono (hRight a haDom).le))
      have hTop : φ x = ⊤ := not_not.mp (fun h => hxNotFinite ⟨h, hNotBot⟩)
      simp [leftDerivativeExtension, rightDerivativeExtension, hRight, hTop]
    · have hNotTop : φ x ≠ ⊤ := by
        intro hTop
        exact ha.1 (top_le_iff.mp (hTop ▸ hmono (hLeft a haDom).le))
      have hBot : φ x = ⊥ := not_not.mp (fun h => hxNotFinite ⟨hNotTop, h⟩)
      have hNotRight :
          ¬ IsRightOfScalarEffectiveDomain (intervalIntegralPrimitiveFinOne φ a) x :=
        fun hRight => (lt_asymm (hLeft a haDom)) (hRight a haDom)
      simp [leftDerivativeExtension, rightDerivativeExtension, hNotRight, hLeft, hBot]

/-- For a monotone extended-real profile finite at its anchor, the guarded integral
primitive on `Fin 1 → ℝ` is closed convex, vanishes at the anchor, and brackets the
profile between its left and right derivative extensions at every real point. -/
theorem intervalIntegralPrimitive_closed_normalized_scalarBand
    (φ : ℝ → EReal) (a : ℝ) (hmono : Monotone φ)
    (ha : a ∈ finiteProfileSet φ) :
    let f : (Fin 1 → ℝ) → EReal := intervalIntegralPrimitiveFinOne φ a
    ClosedConvexFunction f ∧
      f (fun _ => a) = 0 ∧
      (∀ x : ℝ, leftDerivativeExtension f x ≤ φ x ∧ φ x ≤ rightDerivativeExtension f x) := by
  have hLsc : LowerSemicontinuous (intervalIntegralPrimitive φ a) := by
    intro x
    by_cases hx : x ∈ scalarEffectiveDomain (intervalIntegralPrimitiveFinOne φ a)
    · exact primitive_lowerSemicontinuousAt_of_mem_domain φ a x hmono ha hx
    · rcases primitive_exterior_of_not_mem_domain φ a x hmono ha hx with hRight | hLeft
      · exact lowerSemicontinuousAt_intervalIntegralPrimitive_of_right φ a x hmono ha hRight
      · exact lowerSemicontinuousAt_intervalIntegralPrimitive_of_left φ a x hmono ha hLeft
  refine ⟨⟨intervalIntegralPrimitive_convex φ a hmono ha, hLsc.comp (continuous_apply 0)⟩,
    ?_, fun x => primitive_global_scalarBand φ a x hmono ha⟩
  change intervalIntegralPrimitive φ a a = 0
  rw [primitive_eq_integral_of_mem_domain φ a a (anchor_mem_primitiveDomain φ a)]
  simp

end ERealFunction
