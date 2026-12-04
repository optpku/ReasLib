/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
-/

module

public import ReasLib.Analysis.Convex.Jensen
public import ReasLib.MeasureTheory.Integral.Primitive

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

end ERealFunction
