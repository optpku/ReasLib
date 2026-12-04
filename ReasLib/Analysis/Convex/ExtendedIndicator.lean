/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Xuran Sun, Zaiwen Wen, Zhiyan Wang, Siyuan Shao, Yunxi Duan
-/

module

public import Mathlib.Topology.Instances.EReal.Lemmas
public import ReasLib.Analysis.Convex.EffectiveDomain
public import ReasLib.Analysis.Convex.Set
public import ReasLib.Data.Real.Positive
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.GroupWithZero.Action.Pointwise.Set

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
