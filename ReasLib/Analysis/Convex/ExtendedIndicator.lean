/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Xuran Sun, Zaiwen Wen, Zhiyan Wang, Siyuan Shao, Yunxi Duan
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Tactic.Ring
public import Mathlib.Topology.Instances.EReal.Lemmas
public import ReasLib.Analysis.Convex.EffectiveDomain
public import ReasLib.Analysis.Convex.Set
public import ReasLib.Data.Real.Positive
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.GroupWithZero.Action.Pointwise.Set
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import ReasLib.LinearAlgebra.Matrix.Dual
import Mathlib.Topology.Instances.Matrix

/-!
# Extended-real indicator functions

The extended indicator of a set is zero on the set and positive infinity off it.
Its real-height epigraph is the product of the set with the nonnegative ray. Convexity and
closedness of the set correspond to convexity and lower semicontinuity of the indicator.
Adding the indicator to an objective imposes the set constraint, and real affine minorants
of the indicator describe halfspaces containing the set.

## References

* Amir Beck, *First-Order Methods in Optimization*, Chapter 2.
* R. Tyrrell Rockafellar, *Convex Analysis*, Sections 4, 12, and 13.
-/

@[expose] public section

universe u

variable {α : Type u}

/-- The extended-real-valued indicator function of a set, equal to `0` on the set and `⊤`
outside it. -/
noncomputable def extendedIndicator (C : Set α) : α → EReal :=
  open scoped Classical in
  Set.indicator Cᶜ (fun _ ↦ (⊤ : EReal))

@[inherit_doc] notation "δ_ " C:arg => extendedIndicator C

/-- The extended indicator vanishes at every point of the set. -/
@[simp] theorem extendedIndicator_of_mem {C : Set α} {x : α} (hx : x ∈ C) :
    (δ_ C) x = 0 := by
  simp [extendedIndicator, hx]

/-- The extended indicator is positive infinity at every point outside the set. -/
@[simp] theorem extendedIndicator_of_not_mem {C : Set α} {x : α} (hx : x ∉ C) :
    (δ_ C) x = ⊤ := by
  simp [extendedIndicator, hx]

/-- Extended indicators determine their sets by their zero and positive-infinity values. -/
theorem extendedIndicator_injective : Function.Injective (extendedIndicator (α := α)) := by
  intro A B h
  ext x
  have hx := congrFun h x
  by_cases ha : x ∈ A <;> by_cases hb : x ∈ B <;> simp_all

/-- `δ_C` is the standard indicator of `Cᶜ` with value `⊤`. -/
theorem extendedIndicator_eq_indicator_compl (C : Set α) :
    δ_ C = Set.indicator Cᶜ (fun _ ↦ (⊤ : EReal)) :=
  rfl

/-- Positive scaling does not change the indicator `δ_ C` of a set `C`. -/
theorem smul_extendedIndicator_eq (C : Set α) (μ : PosReal) :
    (((μ : EReal) • δ_ C) : α → EReal) = δ_ C := by
  funext x
  by_cases hx : x ∈ C
  · simp [extendedIndicator, hx, Pi.smul_apply, smul_eq_mul]
  · simp [extendedIndicator, hx, Pi.smul_apply, smul_eq_mul, EReal.coe_mul_top_of_pos μ.2]

/-- The effective domain of the indicator function `δ_C` is exactly the set `C`. -/
@[simp] theorem effective_domain_extendedIndicator (C : Set α) :
    effective_domain (δ_ C) = C := by
  ext x
  by_cases hx : x ∈ C <;> simp [effective_domain, extendedIndicator, hx]

/-- A point belongs to the effective domain of the extended indicator exactly when it belongs
to the underlying set. -/
@[simp] theorem mem_effective_domain_extendedIndicator {C : Set α} {x : α} :
    x ∈ effective_domain (δ_ C) ↔ x ∈ C := by
  simp [effective_domain_extendedIndicator]

/-- The set of points above the extended indicator at real heights is the product of the
underlying set and the nonnegative real ray. -/
theorem extendedIndicator_real_epigraph_set_eq (C : Set α) :
    {p : α × ℝ | (δ_ C) p.1 ≤ (p.2 : EReal)} = C ×ˢ Set.Ici (0 : ℝ) := by
  ext p
  by_cases hp : p.1 ∈ C <;> simp [extendedIndicator, hp]

/-- The real-height epigraph of the extended indicator of a subset of a real module is
convex if and only if the subset is convex. -/
theorem extendedIndicator_convex_real_epigraph_iff_convex
    [AddCommMonoid α] [Module ℝ α] (C : Set α) :
    Convex ℝ (realEpigraph (extendedIndicator C)) ↔ Convex ℝ C := by
  rw [realEpigraph, extendedIndicator_real_epigraph_set_eq]
  constructor
  · exact convex_of_prod_right_nonempty ⟨0, le_rfl⟩ C
  · intro hC
    exact hC.prod (convex_Ici (0 : ℝ))

section

variable [TopologicalSpace α]

/-- The set of points above the extended indicator at real heights is closed if and only if
the underlying set is closed. -/
theorem extendedIndicator_isClosed_real_epigraph_iff_isClosed (C : Set α) :
    IsClosed {p : α × ℝ | (δ_ C) p.1 ≤ (p.2 : EReal)} ↔ IsClosed C := by
  rw [extendedIndicator_real_epigraph_set_eq]
  constructor
  · intro h
    have hslice : (fun x : α ↦ (x, (0 : ℝ))) ⁻¹' (C ×ˢ Set.Ici (0 : ℝ)) = C := by
      ext x
      simp
    have hclosed : IsClosed ((fun x : α ↦ (x, (0 : ℝ))) ⁻¹'
        (C ×ˢ Set.Ici (0 : ℝ))) :=
      h.preimage (continuous_id.prodMk continuous_const)
    simpa only [hslice] using hclosed
  · intro hC
    exact hC.prod isClosed_Ici

/-- The indicator function `δ_C` is closed, equivalently lower
semicontinuous, if and only if the underlying set `C` is closed. -/
theorem extendedIndicator_lowerSemicontinuous_iff_isClosed (C : Set α) :
    LowerSemicontinuous (δ_ C) ↔ IsClosed C := by
  constructor
  · intro h
    have hslice :
        (fun x : α ↦ (x, (0 : EReal))) ⁻¹'
            {p : α × EReal | (δ_ C) p.1 ≤ p.2} = C := by
      ext x
      by_cases hx : x ∈ C <;> simp [extendedIndicator, hx]
    have hclosed :
        IsClosed ((fun x : α ↦ (x, (0 : EReal))) ⁻¹'
          {p : α × EReal | (δ_ C) p.1 ≤ p.2}) :=
      h.isClosed_epigraph.preimage (by continuity)
    simpa [hslice] using hclosed
  · intro hC
    have hopen : IsOpen Cᶜ := hC.isOpen_compl
    simpa [extendedIndicator_eq_indicator_compl] using
      hopen.lowerSemicontinuous_indicator (by simp)

/-- A closed set has a lower semicontinuous extended indicator function. -/
theorem IsClosed.lowerSemicontinuous_extendedIndicator {C : Set α} (hC : IsClosed C) :
    LowerSemicontinuous (δ_ C) :=
  (extendedIndicator_lowerSemicontinuous_iff_isClosed C).2 hC

end

section

variable {E : Type u}

/-- On the set `C`, adding its extended indicator to `f` leaves the value of `f` unchanged. -/
lemma add_extendedIndicator_apply_of_mem
    (f : E → EReal) (C : Set E) {x : E} (hx : x ∈ C) :
    (f + δ_ C) x = f x := by
  -- On points of `C`, the complement indicator vanishes.
  rw [Pi.add_apply, extendedIndicator_of_mem hx, add_zero]

/-- On `C`, adding its extended indicator to `ω` preserves the real part of `ω`. -/
lemma toReal_addIndicator_eq_of_mem
    {ω : E → EReal} {C : Set E} {xk : E} (hxC : xk ∈ C) :
    ((ω + δ_ C) xk).toReal = (ω xk).toReal :=
  congrArg EReal.toReal (add_extendedIndicator_apply_of_mem ω C hxC)

/-- Outside `C`, the sum of `f` and the extended indicator of `C` is `⊤` if `f`
never takes the value `⊥`. -/
lemma add_extendedIndicator_apply_of_not_mem
    (f : E → EReal) (C : Set E) (hbot : ∀ x, f x ≠ ⊥) {x : E} (hx : x ∉ C) :
    (f + δ_ C) x = ⊤ := by
  rw [Pi.add_apply, extendedIndicator_of_not_mem hx, EReal.add_top_of_ne_bot (hbot x)]

/-- The real-height epigraph of one plus the extended indicator of `C` is
`C ×ˢ Set.Ici 1`. -/
theorem realEpigraph_one_add_extendedIndicator (C : Set α) :
    realEpigraph ((fun _ ↦ (1 : EReal)) + extendedIndicator C) = C ×ˢ Set.Ici (1 : ℝ) := by
  ext ⟨x, t⟩
  rw [mem_realEpigraph, Set.mem_prod, Set.mem_Ici]
  by_cases hx : x ∈ C
  · rw [add_extendedIndicator_apply_of_mem (fun _ ↦ (1 : EReal)) C hx]
    change ((1 : ℝ) : EReal) ≤ (t : EReal) ↔ x ∈ C ∧ 1 ≤ t
    simp only [EReal.coe_le_coe_iff, hx, true_and]
  · rw [add_extendedIndicator_apply_of_not_mem (fun _ ↦ (1 : EReal)) C
      (fun _ ↦ EReal.coe_ne_bot 1) hx]
    simp only [top_le_iff, EReal.coe_ne_top, hx, false_and]

/-- If `C` is convex, then one plus its extended indicator has a convex real-height epigraph. -/
theorem convex_realEpigraph_one_add_extendedIndicator [AddCommGroup α] [Module ℝ α]
    (C : Set α) (hC : Convex ℝ C) :
    Convex ℝ (realEpigraph ((fun _ ↦ (1 : EReal)) + extendedIndicator C)) := by
  rw [realEpigraph_one_add_extendedIndicator C]
  exact hC.prod (convex_Ici (1 : ℝ))

/-- Adding the extended indicator of `C` to a function that avoids `⊥` preserves
that property. -/
lemma add_extendedIndicator_apply_ne_bot
    (f : E → EReal) (C : Set E) (hbot : ∀ x, f x ≠ ⊥) (x : E) :
    (f + δ_ C) x ≠ ⊥ := by
  -- Membership in `C` determines whether the value is `f x` or `⊤`.
  by_cases hx : x ∈ C
  · rw [add_extendedIndicator_apply_of_mem f C hx]
    exact hbot x
  · rw [add_extendedIndicator_apply_of_not_mem f C hbot hx]
    simp

/-- If `f` avoids `⊥` and is finite on `C`, then a weighted sum of its values at two
points in `C`, with real weights `t` and `1 - t`, is strictly below `⊤`. -/
private lemma weighted_sum_lt_top_of_finite_endpoints
    (f : E → EReal) (C : Set E) (hbot : ∀ x, f x ≠ ⊥)
    (hCdom : ∀ ⦃x : E⦄, x ∈ C → f x < ⊤)
    {x y : E} (hx : x ∈ C) (hy : y ∈ C) (t : ℝ) :
    (t : EReal) * f x + ((1 - t : ℝ) : EReal) * f y < ⊤ := by
  -- The hypotheses on `C` let us rewrite both values as genuine real numbers.
  have hfx : ((f x).toReal : EReal) = f x := EReal.coe_toReal (hCdom hx).ne (hbot x)
  have hfy : ((f y).toReal : EReal) = f y := EReal.coe_toReal (hCdom hy).ne (hbot y)
  rw [← hfx, ← hfy, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add]
  exact EReal.coe_lt_top _

/-- If `f` avoids `⊥`, a strictly finite value of its sum with the extended indicator
of `C` forces the point to belong to `C`. -/
lemma mem_of_add_extendedIndicator_lt_top
    (f : E → EReal) (C : Set E) (hbot : ∀ x, f x ≠ ⊥) {z : E}
    (hz : (f + δ_ C) z < ⊤) :
    z ∈ C := by
  -- Off `C` the augmented function is exactly `⊤`, so strict finiteness forces `z ∈ C`.
  by_contra hzC
  rw [add_extendedIndicator_apply_of_not_mem f C hbot hzC] at hz
  exact not_top_lt hz

section

variable [AddCommMonoid E] [Module ℝ E]

/-- The Jensen inequality for `f + δ_ C` holds when the left endpoint is outside `C`,
provided `f` avoids `⊥` and the left weight lies in `[0, 1]`. -/
private lemma jensen_add_extendedIndicator_of_not_mem_left
    (f : E → EReal) (C : Set E) (hbot : ∀ x, f x ≠ ⊥)
    {x y : E} (hx : x ∉ C) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (f + δ_ C) (t • x + (1 - t) • y) ≤
      (t : EReal) * (f + δ_ C) x +
        ((1 - t : ℝ) : EReal) * (f + δ_ C) y := by
  let g : E → EReal := f + δ_ C
  by_cases hzero : t = 0
  · -- If the left coefficient vanishes, the inequality is the identity `g y ≤ g y`.
    subst hzero
    simp
  · -- Otherwise the left endpoint contributes `⊤`, so the right-hand side is `⊤`.
    have hpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm hzero)
    have hgx_top : g x = ⊤ := by
      simpa [g] using add_extendedIndicator_apply_of_not_mem f C hbot hx
    have hgy_ne_bot : g y ≠ ⊥ := by
      simpa [g] using add_extendedIndicator_apply_ne_bot f C hbot y
    have hsecond_ne_bot : (((1 - t : ℝ) : EReal) * g y) ≠ ⊥ := by
      rw [EReal.mul_ne_bot]
      refine ⟨Or.inl (EReal.coe_ne_bot (1 - t)), Or.inr hgy_ne_bot,
        Or.inl (EReal.coe_ne_top (1 - t)), Or.inl ?_⟩
      · exact EReal.coe_nonneg.2 (sub_nonneg.mpr ht.2)
    calc
      g (t • x + (1 - t) • y) ≤ ⊤ := le_top
      _ = (t : EReal) * g x + ((1 - t : ℝ) : EReal) * g y := by
        rw [hgx_top, EReal.mul_top_of_pos (EReal.coe_pos.mpr hpos),
          EReal.top_add_of_ne_bot hsecond_ne_bot]

/-- The Jensen inequality for `f + δ_ C` holds when the right endpoint is outside `C`,
provided `f` avoids `⊥` and the left weight lies in `[0, 1]`. -/
private lemma jensen_add_extendedIndicator_of_not_mem_right
    (f : E → EReal) (C : Set E) (hbot : ∀ x, f x ≠ ⊥)
    {x y : E} (hy : y ∉ C) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (f + δ_ C) (t • x + (1 - t) • y) ≤
      (t : EReal) * (f + δ_ C) x +
        ((1 - t : ℝ) : EReal) * (f + δ_ C) y := by
  let g : E → EReal := f + δ_ C
  by_cases hone : t = 1
  · -- If the right coefficient vanishes, the inequality is the identity `g x ≤ g x`.
    subst hone
    simp
  · -- Otherwise the right endpoint contributes `⊤`, so the right-hand side is `⊤`.
    have hlt : t < 1 := lt_of_le_of_ne ht.2 hone
    have hpos : 0 < 1 - t := sub_pos.mpr hlt
    have hgy_top : g y = ⊤ := by
      simpa [g] using add_extendedIndicator_apply_of_not_mem f C hbot hy
    have hgx_ne_bot : g x ≠ ⊥ := by
      simpa [g] using add_extendedIndicator_apply_ne_bot f C hbot x
    have hfirst_ne_bot : ((t : EReal) * g x) ≠ ⊥ := by
      rw [EReal.mul_ne_bot]
      refine ⟨Or.inl (EReal.coe_ne_bot t), Or.inr hgx_ne_bot,
        Or.inl (EReal.coe_ne_top t), Or.inl ?_⟩
      · exact EReal.coe_nonneg.2 ht.1
    calc
      g (t • x + (1 - t) • y) ≤ ⊤ := le_top
      _ = (t : EReal) * g x + ((1 - t : ℝ) : EReal) * g y := by
        rw [hgy_top, EReal.mul_top_of_pos (EReal.coe_pos.mpr hpos),
          EReal.add_top_of_ne_bot hfirst_ne_bot]

-- Proof sketch: for the forward implication, apply the global convexity inequality to points of
-- `C`; the finiteness hypothesis on `C` shows the right-hand side is finite, forcing the
-- convex combination to remain in `C`, and then the same inequality reduces to the convexity inequality for
-- `f` on `C`. For the reverse implication, split according to whether the endpoints lie in `C`;
-- bottom exclusion rules out the indeterminate case coming from `⊥ + ⊤`, so outside `C` the indicator
-- term makes the right-hand side equal to `⊤`, while inside `C` the claim is exactly the convexity
-- inequality for `f` on `C`.
/-- For an extended-real-valued function `f` on a real module with no `⊥` values and
finite on `C`, the sum `f + δ_ C` satisfies Jensen’s inequality on the whole space
exactly when `C` is convex and `f` satisfies Jensen’s inequality on `C`. -/
theorem convex_add_extendedIndicator_iff
    (f : E → EReal) (C : Set E) (hbot : ∀ x, f x ≠ ⊥)
    (hCdom : ∀ ⦃x : E⦄, x ∈ C → f x < ⊤) :
    (∀ ⦃x y : E⦄, ∀ ⦃t : ℝ⦄, t ∈ Set.Icc (0 : ℝ) 1 →
      (f + δ_ C) (t • x + (1 - t) • y) ≤
        (t : EReal) * (f + δ_ C) x +
          ((1 - t : ℝ) : EReal) * (f + δ_ C) y) ↔
      Convex ℝ C ∧
        ∀ ⦃x : E⦄, x ∈ C → ∀ ⦃y : E⦄, y ∈ C → ∀ ⦃t : ℝ⦄, t ∈ Set.Icc (0 : ℝ) 1 →
          f (t • x + (1 - t) • y) ≤ (t : EReal) * f x + ((1 - t : ℝ) : EReal) * f y := by
  let g : E → EReal := f + δ_ C
  constructor
  · intro hg
    have hg' : ∀ ⦃x y : E⦄, ∀ ⦃t : ℝ⦄, t ∈ Set.Icc (0 : ℝ) 1 →
        g (t • x + (1 - t) • y) ≤ (t : EReal) * g x + ((1 - t : ℝ) : EReal) * g y := by
      intro x y t ht
      simpa [g] using (hg (x := x) (y := y) (t := t) ht)
    have hconvC : Convex ℝ C := by
      -- The forward inequality shows that points with finite augmented value stay inside `C`.
      rw [convex_iff_add_mem]
      intro x hx y hy a b ha hb hab
      have haIcc : a ∈ Set.Icc (0 : ℝ) 1 := ⟨ha, by linarith⟩
      have hineq :
          g (a • x + (1 - a) • y) ≤ (a : EReal) * g x + ((1 - a : ℝ) : EReal) * g y :=
        hg' haIcc
      have hlt_rhs : (a : EReal) * g x + ((1 - a : ℝ) : EReal) * g y < ⊤ := by
        -- On `C`, the indicator disappears, so the right-hand side is finite.
        simpa [g, add_extendedIndicator_apply_of_mem f C hx, add_extendedIndicator_apply_of_mem f C hy]
          using weighted_sum_lt_top_of_finite_endpoints f C hbot hCdom hx hy a
      have hcombo : a • x + (1 - a) • y ∈ C := by
        apply mem_of_add_extendedIndicator_lt_top f C hbot
        exact lt_of_le_of_lt hineq hlt_rhs
      have hb_eq : b = 1 - a := by linarith
      simpa [hb_eq] using hcombo
    refine ⟨hconvC, ?_⟩
    intro x hx y hy t ht
    have hcombo : t • x + (1 - t) • y ∈ C := by
      -- Once convexity of `C` is known, the combination point lies back in `C`.
      exact (convex_iff_add_mem.mp hconvC) hx hy ht.1 (sub_nonneg.mpr ht.2) (by linarith)
    have hineq := hg' (x := x) (y := y) (t := t) ht
    -- On `C`, the augmented inequality is exactly the desired inequality for `f`.
    simpa [g, add_extendedIndicator_apply_of_mem f C hx, add_extendedIndicator_apply_of_mem f C hy,
      add_extendedIndicator_apply_of_mem f C hcombo] using hineq
  · rintro ⟨hconvC, hfC⟩
    intro x y t ht
    by_cases hx : x ∈ C
    · by_cases hy : y ∈ C
      · -- Inside `C`, the indicator vanishes and the claim reduces to the hypothesis on `f`.
        have hcombo : t • x + (1 - t) • y ∈ C := by
          exact (convex_iff_add_mem.mp hconvC) hx hy ht.1 (sub_nonneg.mpr ht.2) (by linarith)
        have hineq := hfC hx hy ht
        simpa [g, add_extendedIndicator_apply_of_mem f C hx, add_extendedIndicator_apply_of_mem f C hy,
          add_extendedIndicator_apply_of_mem f C hcombo] using hineq
      · -- The right endpoint contributes only when its weight is positive.
        simpa [g] using jensen_add_extendedIndicator_of_not_mem_right f C hbot hy ht
    · -- The left endpoint contributes only when its weight is positive.
      simpa [g] using jensen_add_extendedIndicator_of_not_mem_left f C hbot hx ht

end

end

open scoped Pointwise in
/-- Evaluation of the extended indicator of a nonzero dilation is evaluation of the
original indicator at the inversely scaled point. -/
theorem extendedIndicator_smul_image {E : Type*} [AddCommGroup E] [Module ℝ E]
    {C : Set E} {lam : ℝ} (hlam : lam ≠ 0) (x : E) :
    extendedIndicator ((fun y => lam • y) '' C) x =
      extendedIndicator C (lam⁻¹ • x) := by
  have hmem : x ∈ (fun y => lam • y) '' C ↔ lam⁻¹ • x ∈ C :=
    Set.mem_smul_set_iff_inv_smul_mem₀ hlam C x
  by_cases hx : lam⁻¹ • x ∈ C
  · rw [extendedIndicator_of_mem (hmem.mpr hx), extendedIndicator_of_mem hx]
  · rw [extendedIndicator_of_not_mem (fun h => hx (hmem.mp h)), extendedIndicator_of_not_mem hx]

/-- The singleton indicator plus a real constant equals that constant at the point. -/
lemma extendedIndicator_singleton_add_const_apply (a : α) (c : ℝ) :
    extendedIndicator ({a} : Set α) a + (c : EReal) = (c : EReal) := by
  rw [extendedIndicator_of_mem (Set.mem_singleton a), zero_add]

/-- A bound at `a` implies a global bound by the singleton indicator shifted by a real constant. -/
lemma le_extendedIndicator_singleton_add_const {h : α → EReal}
    (a : α) (c : ℝ) (ha : h a ≤ (c : EReal)) :
    h ≤ fun x => extendedIndicator ({a} : Set α) x + (c : EReal) := by
  intro x
  by_cases hx : x = a
  · subst x
    simpa only [extendedIndicator_singleton_add_const_apply] using ha
  · have hx' : x ∉ ({a} : Set α) := by simpa only [Set.mem_singleton_iff] using hx
    change h x ≤ extendedIndicator ({a} : Set α) x + (c : EReal)
    rw [extendedIndicator_of_not_mem hx', EReal.top_add_of_ne_bot (EReal.coe_ne_bot c)]
    exact le_top

/-- A real-valued function coerced to `EReal` lies below the extended indicator of `C`
exactly when it is nonpositive on `C`. -/
theorem coe_le_extendedIndicator_iff {C : Set α} {g : α → ℝ} :
    (fun x => (g x : EReal)) ≤ extendedIndicator C ↔ ∀ x ∈ C, g x ≤ 0 := by
  constructor
  · intro h x hx
    have hle := h x
    rw [extendedIndicator_of_mem hx, ← EReal.coe_zero] at hle
    exact EReal.coe_le_coe_iff.mp hle
  · intro h x
    change (g x : EReal) ≤ extendedIndicator C x
    by_cases hx : x ∈ C
    · rw [extendedIndicator_of_mem hx, ← EReal.coe_zero]
      exact EReal.coe_le_coe_iff.mpr (h x hx)
    · rw [extendedIndicator_of_not_mem hx]
      exact le_top

open scoped Matrix

/-- The inequality `x ⬝ᵥ b - β ≤ 0` on `C` is equivalent to the half-space containment
`C ⊆ {x | x ⬝ᵥ b ≤ β}`. -/
private lemma forall_mem_sub_le_zero_iff_subset_halfspace {n : Nat} {C : Set (Fin n → Real)}
    (b : Fin n → Real) (β : Real) :
    (∀ x, x ∈ C → x ⬝ᵥ b - β ≤ 0) ↔ C ⊆ {x : Fin n → Real | x ⬝ᵥ b ≤ β} := by
  constructor
  · intro h x hx
    have : x ⬝ᵥ b - β ≤ 0 := h x hx
    have : x ⬝ᵥ b ≤ β := (sub_nonpos.1 this)
    simpa [Set.mem_ofPred_eq] using this
  · intro h x hx
    have hx' : x ∈ {x : Fin n → Real | x ⬝ᵥ b ≤ β} := h hx
    have : x ⬝ᵥ b ≤ β := by
      simpa [Set.mem_ofPred_eq] using hx'
    exact (sub_nonpos.2 this)

/-- For a convex set `C`, the real affine function `x ↦ x ⬝ᵥ b - β` lies below its
extended-real indicator exactly when `C` is contained in the closed half-space `x ⬝ᵥ b ≤ β`. -/
theorem affine_le_extendedIndicator_iff_subset_halfspace {n : Nat} {C : Set (Fin n → Real)}
    (hC : Convex ℝ C) (b : Fin n → Real) (β : Real) :
    (fun x : Fin n → Real => ((x ⬝ᵥ b - β : Real) : EReal)) ≤ extendedIndicator C ↔
      C ⊆ {x : Fin n → Real | x ⬝ᵥ b ≤ β} := by
  have _ := hC
  exact (coe_le_extendedIndicator_iff (C := C) (g := fun x => x ⬝ᵥ b - β)).trans
    (forall_mem_sub_le_zero_iff_subset_halfspace b β)

/-- A real affine map majorized by the extended indicator of a set is nonpositive
on the closure of that set. -/
theorem AffineMap.nonpos_on_closure_of_le_extendedIndicator {n : ℕ} {C : Set (Fin n → ℝ)}
    (h : AffineMap ℝ (Fin n → ℝ) ℝ)
    (hh : (fun y => (h y : EReal)) ≤ extendedIndicator C) :
    ∀ x ∈ closure C, h x ≤ 0 := by
  obtain ⟨b, β, hb⟩ := affineMap_exists_dotProduct_sub h
  have hcont : Continuous (fun y : Fin n → ℝ => h y) := by
    simp only [hb]
    exact (continuous_id.dotProduct continuous_const).sub continuous_const
  exact (IsClosed.closure_subset_iff (isClosed_Iic.preimage hcont)).2
    ((coe_le_extendedIndicator_iff (C := C) (g := fun y => h y)).1 hh)

/-- Outside the closure of a convex set in a real normed space, the extended indicator
admits a real affine minorant whose value at the given point exceeds any prescribed height. -/
theorem Convex.exists_affine_le_extendedIndicator_gt {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {C : Set E} (hC : Convex ℝ C)
    {x : E} (hx : x ∉ closure C) (μ : ℝ) :
    ∃ h : AffineMap ℝ E ℝ,
      (∀ y, (h y : EReal) ≤ extendedIndicator C y) ∧ (μ : EReal) < (h x : EReal) := by
  obtain ⟨l, b, hl, hbx⟩ := geometric_hahn_banach_closed_point hC.closure isClosed_closure hx
  let t : ℝ := (|μ| + 1) / (l x - b)
  have ht : 0 < t := div_pos (by linarith [abs_nonneg μ]) (sub_pos.mpr hbx)
  let h : AffineMap ℝ E ℝ :=
    { toFun := fun y => t * (l y - b)
      linear := t • (l : Module.Dual ℝ E)
      map_vadd' := by
        intro p v
        change t * (l (v + p) - b) = t * l v + t * (l p - b)
        rw [map_add]
        ring }
  refine ⟨h, (coe_le_extendedIndicator_iff (C := C) (g := h)).2 ?_, ?_⟩
  · intro y hy
    exact mul_nonpos_of_nonneg_of_nonpos ht.le (sub_nonpos.mpr (hl y (subset_closure hy)).le)
  · apply EReal.coe_lt_coe_iff.mpr
    change μ < t * (l x - b)
    rw [show t * (l x - b) = |μ| + 1 from div_mul_cancel₀ _ (sub_ne_zero.mpr hbx.ne')]
    linarith [le_abs_self μ]

/-- A function taking only the values `0` and `⊤` is the extended indicator of its
zero sublevel set. -/
theorem eq_extendedIndicator_zeroSublevel_of_only_zero_top {α : Type*}
    (g : α → EReal) (hzeroTop : ∀ x, g x = 0 ∨ g x = ⊤) :
    g = extendedIndicator {x | g x ≤ 0} := by
  funext x
  rcases hzeroTop x with hx | hx
  · rw [extendedIndicator_of_mem (show x ∈ {y | g y ≤ 0} from hx.le), hx]
  · rw [extendedIndicator_of_not_mem (show x ∉ {y | g y ≤ 0} by simp [hx]), hx]
/-- Re-center the extended indicator of an affine subspace at a base point: translating by `a ∈ M` turns
`δ(· | M)` into the extended indicator of the direction submodule `M.direction`. -/
lemma extendedIndicator_affineSubspace_eq_direction_sub {n : Nat}
    (M : AffineSubspace ℝ (Fin n → Real)) {a : Fin n → Real} (ha : a ∈ M) :
    ∀ x : Fin n → Real,
      extendedIndicator (M : Set (Fin n → Real)) x =
        extendedIndicator (M.direction : Set (Fin n → Real)) (x - a) := by
  intro x
  have hmem : x - a ∈ M.direction ↔ x ∈ M := by
    simpa only [vsub_eq_sub] using AffineSubspace.vsub_right_mem_direction_iff_mem ha x
  by_cases hx : x ∈ M
  · rw [extendedIndicator_of_mem hx, extendedIndicator_of_mem (hmem.mpr hx)]
  · rw [extendedIndicator_of_not_mem hx, extendedIndicator_of_not_mem (mt hmem.mp hx)]

/-- The extended indicator of a submodule pulled back along a linear equivalence equals the
original extended indicator evaluated at the image point. -/
lemma extendedIndicator_submodule_comap_linearEquiv {n : Nat} (L : Submodule ℝ (Fin n → Real))
    (A : (Fin n → Real) ≃ₗ[ℝ] (Fin n → Real)) :
    ∀ v : Fin n → Real,
      extendedIndicator ((L.comap A.toLinearMap : Submodule ℝ (Fin n → Real)) : Set (Fin n → Real))
          v =
        extendedIndicator (L : Set (Fin n → Real)) (A v) := by
  intro v
  change extendedIndicator (A ⁻¹' (L : Set (Fin n → Real))) v = extendedIndicator _ _
  by_cases hv : A v ∈ (L : Set (Fin n → Real))
  · rw [extendedIndicator_of_mem (show v ∈ A ⁻¹' (L : Set (Fin n → Real)) from hv),
      extendedIndicator_of_mem hv]
  · rw [extendedIndicator_of_not_mem (show v ∉ A ⁻¹' (L : Set (Fin n → Real)) from hv),
      extendedIndicator_of_not_mem hv]

/-- The restriction of a bottom-free extended-real function to a set, with value
`⊤` off the set, equals its sum with the extended indicator. -/
theorem ite_mem_eq_add_extendedIndicator {E : Type*} (C : Set E)
    (f : E → EReal) (hbot : ∀ x, f x ≠ ⊥) :
    (fun x => @ite EReal (x ∈ C) (Classical.propDecidable _) (f x) ⊤) =
      f + extendedIndicator C := by
  classical
  funext x
  by_cases hx : x ∈ C
  · rw [ite_eq_left hx, add_extendedIndicator_apply_of_mem f C hx]
  · rw [ite_eq_right hx, add_extendedIndicator_apply_of_not_mem f C hbot hx]
