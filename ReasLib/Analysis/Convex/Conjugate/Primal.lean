/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Conjugate
public import ReasLib.Analysis.Convex.EffectiveDomain
public import ReasLib.Analysis.Convex.Function
public import ReasLib.Analysis.Convex.WithTopFunction
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Fenchel dual and bidual on real inner-product spaces

The inner product identifies the slope in Fenchel conjugation with a vector
in the primal space. For functions with values in `ℝ ∪ {+∞}`, the module
expresses the dual and bidual as suprema over their relevant finite domains.
A maximizing primal point gives the dual value, and boundedness of the
affine objective characterizes finite dual values when the primal domain
is nonempty. The primal conjugate is lower semicontinuous and convex.

## References

* Yurii Nesterov, *Introductory Lectures on Convex Optimization* (2004), Chapters 3 and 5.
-/

@[expose] public section

universe u

open InnerProductSpace (toDualMap)

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The Fenchel dual of an `ℝ ∪ {+∞}`-valued function on a real inner-product space
embeds its values into `EReal` and evaluates the algebraic conjugate along the
inner-product map to the dual. -/
public noncomputable abbrev fenchelDual (f : E → WithTop ℝ) : E → EReal :=
  conjugate_function_primal (withTopToEReal ∘ f)

/- The postfix `f⋆` denotes the Fenchel dual of `f`. -/
scoped[ConvexAnalysis] postfix:max "⋆" => fenchelDual

/-- At `s`, the Fenchel dual is the supremum over all `x` of the inner product of
`s` and `x` minus the embedded value `f x`, computed in `EReal`. -/
public theorem fenchelDual_apply (f : E → WithTop ℝ) (s : E) :
    fenchelDual f s = ⨆ x : E, (inner ℝ s x : EReal) - withTopToEReal (f x) := by
  rw [fenchelDual, conjugate_function_primal_apply, conjugate_function_apply, sSup_range] <;>
    simp [InnerProductSpace.toDualMap_apply_apply]

open scoped ConvexAnalysis WithTopConvexAnalysis

/-- Points outside the effective domain contribute `⊥` to the Fenchel-dual maximand. -/
private lemma fenchelDual_maximand_eq_bot_of_not_mem_dom
    (φ : E → WithTop ℝ) (s : E)
    {x : E} (hx : x ∉ dom φ) :
    ((inner ℝ s x : EReal) - withTopToEReal (φ x)) = ⊥ := by
  -- Outside `dom φ`, the function value is `⊤`, so the affine term becomes `x - ⊤ = ⊥`.
  have hx_top : φ x = ⊤ := by
    rw [mem_withTopEffectiveDomain_iff, not_lt_top_iff] at hx
    exact hx
  rw [hx_top]
  exact EReal.sub_top _

/-- The supremum of the Fenchel-dual maximand over the whole space equals its supremum
over the effective domain. -/
private lemma iSup_fenchelDual_maximand_eq_iSup_dom (φ : E → WithTop ℝ) (s : E) :
    (⨆ x : E, ((inner ℝ s x : EReal) - withTopToEReal (φ x))) =
      ⨆ x : dom φ, ((inner ℝ s x.1 : EReal) - withTopToEReal (φ x.1)) := by
  refine le_antisymm ?_ ?_
  · -- Every unrestricted term is either indexed by a domain point, or is `⊥` outside the domain.
    refine iSup_le ?_
    intro x
    by_cases hx : x ∈ dom φ
    · exact le_iSup
        (fun y : dom φ ↦ ((inner ℝ s y.1 : EReal) - withTopToEReal (φ y.1)))
        ⟨x, hx⟩
    · rw [fenchelDual_maximand_eq_bot_of_not_mem_dom φ s hx]
      exact bot_le
  · -- Any domain point is also an index for the unrestricted supremum.
    refine iSup_le ?_
    intro x
    exact le_iSup (fun y : E ↦ ((inner ℝ s y : EReal) - withTopToEReal (φ y))) x.1

/-- The Fenchel dual at `s` is the supremum in `EReal` of the inner product with `s`
minus the embedded function value over the effective domain `{x | φ x < ⊤}`. -/
public theorem fenchelDual_apply_eq_sSup_image_dom (φ : E → WithTop ℝ) (s : E) :
    (φ⋆) s =
      sSup ((fun x : E ↦ (inner ℝ s x : EReal) - withTopToEReal (φ x)) '' dom φ) := by
  -- Outside the effective domain the maximand is bottom, so those points do not affect the supremum.
  rw [fenchelDual_apply, iSup_fenchelDual_maximand_eq_iSup_dom, sSup_image']

/-- The primal conjugate is the pointwise supremum of its affine defects. -/
public theorem primalConjugate_eq_iSup (f : E → EReal) :
    conjugate_function_primal f = fun y ↦ ⨆ x : E, ((((toDualMap ℝ E x) y : ℝ) : EReal) - f x) := by
  funext y
  rw [conjugate_function_primal_apply, conjugate_function_apply, sSup_range]
  simp [InnerProductSpace.toDualMap_apply_apply, real_inner_comm]

/-- The Fenchel bidual of an `ℝ ∪ {+∞}`-valued function on a real inner-product space
is the primal conjugate of its Fenchel dual. -/
public noncomputable abbrev fenchelBidual (f : E → WithTop ℝ) : E → EReal :=
  conjugate_function_primal (fenchelDual f)

/- The postfix `f⋆⋆` denotes the Fenchel bidual of `f`. -/
scoped[ConvexAnalysis] postfix:max "⋆⋆" => fenchelBidual

/-- At `x`, the Fenchel bidual is the supremum over all `s` of the inner product of
`s` and `x` minus the Fenchel dual at `s`, computed in `EReal`. -/
public theorem fenchelBidual_apply (f : E → WithTop ℝ) (x : E) :
    (f⋆⋆) x = ⨆ s : E, (inner ℝ s x : EReal) - (f⋆) s := by
  rw [fenchelBidual, primalConjugate_eq_iSup]
  simp only [InnerProductSpace.toDualMap_apply_apply]

section

variable {f : E → WithTop ℝ}

/-- Testing the Fenchel-dual supremum at a finite primal point gives
the canonical affine lower bound. -/
public theorem fenchelDual_lower_bound_of_mem_dom {s y : E} (hy : y ∈ dom f) :
    (inner ℝ s y : EReal) - withTopToEReal (f y) ≤ (f⋆) s := by
  -- The point `y` is one admissible index in the domain-restricted supremum formula for `f⋆`.
  rw [fenchelDual_apply_eq_sSup_image_dom]
  exact le_sSup ⟨y, hy, rfl⟩

/-- A maximizer of the real support functional on the primal effective domain
realizes the Fenchel dual value as that support value embedded in `EReal`. -/
lemma fenchelDual_eq_support_value_of_isMaxOn
    {s x : E}
    (hx : x ∈ dom f)
    (hmax : IsMaxOn (fun y : E ↦ inner ℝ s y - withTopRealPart f y) (dom f) x) :
    (f⋆) s = ((inner ℝ s x - withTopRealPart f x : ℝ) : EReal) := by
  -- Rewrite the dual value as the supremum over `dom f` and compare every support term with the
  -- maximizing value at `x`.
  rw [fenchelDual_apply_eq_sSup_image_dom]
  apply le_antisymm
  · refine sSup_le ?_
    intro z hz
    rcases hz with ⟨y, hy, rfl⟩
    have hsupport : inner ℝ s y - withTopRealPart f y ≤ inner ℝ s x - withTopRealPart f x :=
      hmax hy
    change (inner ℝ s y : EReal) - withTopToEReal (f y) ≤ _
    rw [withTopToEReal_eq_coe_withTopRealPart_of_mem_dom hy, ← EReal.coe_sub]
    exact EReal.coe_le_coe_iff.mpr hsupport
  · rw [← fenchelDual_apply_eq_sSup_image_dom]
    simpa only [withTopToEReal_eq_coe_withTopRealPart_of_mem_dom hx, ← EReal.coe_sub] using
      (fenchelDual_lower_bound_of_mem_dom (s := s) hx)

/-- Attainment of the Fenchel support value at a point in the primal effective
domain makes the dual value finite. -/
lemma mem_finite_domain_fenchelDual_of_isMaxOn
    {s x : E}
    (hx : x ∈ dom f)
    (hmax : IsMaxOn (fun y : E ↦ inner ℝ s y - withTopRealPart f y) (dom f) x) :
    s ∈ finite_domain (f⋆) := by
  rw [mem_finite_domain_iff, fenchelDual_eq_support_value_of_isMaxOn hx hmax]
  exact ⟨EReal.coe_ne_top _, EReal.coe_ne_bot _⟩

/-- At a primal effective-domain maximizer, the real part of the Fenchel dual
is the corresponding real support value. -/
lemma extendedRealRealPart_fenchelDual_eq_support_value_of_isMaxOn
    {s x : E}
    (hx : x ∈ dom f)
    (hmax : IsMaxOn (fun y : E ↦ inner ℝ s y - withTopRealPart f y) (dom f) x) :
    extendedRealRealPart (f⋆) s = inner ℝ s x - withTopRealPart f x := by
  rw [extendedRealRealPart_eq_toReal, fenchelDual_eq_support_value_of_isMaxOn hx hmax,
    EReal.toReal_coe]

/-- A finite primal point prevents the Fenchel dual from taking the
value `⊥`. -/
public theorem fenchelDual_ne_bot_of_mem_dom {s y : E} (hy : y ∈ dom f) :
    (f⋆) s ≠ ⊥ := by
  -- Compare `f⋆ s` with the finite affine term contributed by `y`.
  have hlower := fenchelDual_lower_bound_of_mem_dom (f := f) (s := s) hy
  have hfinite : (⊥ : EReal) < (inner ℝ s y : EReal) - withTopToEReal (f y) := by
    rw [withTopToEReal_eq_coe_withTopRealPart_of_mem_dom (f := f) hy, ← EReal.coe_sub]
    exact EReal.bot_lt_coe _
  intro hbot
  rw [hbot] at hlower
  exact (not_lt_of_ge hlower) hfinite

/-- If the primal effective domain is nonempty, the Fenchel dual is finite at `s`
exactly when the real support values `⟪s, x⟫ - withTopRealPart f x` are bounded above
on that domain. The dual value is their supremum in `EReal`. -/
public theorem mem_finite_domain_fenchelDual_iff_bddAbove
    (hdom : (dom f).Nonempty) {s : E} :
    s ∈ finite_domain (f⋆) ↔
      BddAbove ((fun x : E ↦ inner ℝ s x - withTopRealPart f x) '' dom f) := by
  constructor
  · intro hs
    rcases mem_finite_domain_iff.mp hs with ⟨hs_ne_top, _⟩
    refine ⟨((f⋆) s).toReal, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    -- Each support value is one term in the defining supremum.
    have hle := fenchelDual_lower_bound_of_mem_dom (f := f) (s := s) hx
    rw [withTopToEReal_eq_coe_withTopRealPart_of_mem_dom (f := f) hx,
      ← EReal.coe_sub] at hle
    simpa only [EReal.toReal_coe] using
      EReal.toReal_le_toReal hle (EReal.coe_ne_bot _) hs_ne_top
  · rintro ⟨b, hb⟩
    rcases hdom with ⟨x, hx⟩
    have hs_ne_bot := fenchelDual_ne_bot_of_mem_dom (f := f) (s := s) hx
    have hs_le : (f⋆) s ≤ (b : EReal) := by
      -- A real upper bound on the support image bounds the supremum term by term.
      rw [fenchelDual_apply_eq_sSup_image_dom]
      refine sSup_le ?_
      rintro _ ⟨y, hy, rfl⟩
      change (inner ℝ s y : EReal) - withTopToEReal (f y) ≤ (b : EReal)
      rw [withTopToEReal_eq_coe_withTopRealPart_of_mem_dom (f := f) hy,
        ← EReal.coe_sub]
      exact EReal.coe_le_coe_iff.mpr (hb ⟨y, hy, rfl⟩)
    exact mem_finite_domain_iff.mpr ⟨ne_of_lt (hs_le.trans_lt (EReal.coe_lt_top b)), hs_ne_bot⟩

/-- Negating the real support values gives the affine-gap image, so an upper bound `b`
on the support image corresponds to a lower bound `-b` on the affine-gap image. -/
private lemma bddAbove_support_image_iff_bddBelow_affine_gap_image {s : E} :
    BddAbove ((fun x : E ↦ inner ℝ s x - withTopRealPart f x) '' dom f) ↔
      BddBelow ((fun x : E ↦ withTopRealPart f x - inner ℝ s x) '' dom f) := by
  constructor
  · rintro ⟨b, hb⟩
    refine ⟨-b, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    have hx_bound : inner ℝ s x - withTopRealPart f x ≤ b := hb ⟨x, hx, rfl⟩
    change -b ≤ withTopRealPart f x - inner ℝ s x
    simpa only [neg_sub] using neg_le_neg hx_bound
  · rintro ⟨b, hb⟩
    refine ⟨-b, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    have hx_bound : b ≤ withTopRealPart f x - inner ℝ s x := hb ⟨x, hx, rfl⟩
    change inner ℝ s x - withTopRealPart f x ≤ -b
    simpa only [neg_sub] using neg_le_neg hx_bound

/-- On a real inner-product space, if the primal effective domain is nonempty,
membership in the finite dual domain is equivalent to boundedness below of the real
affine gap `x ↦ withTopRealPart f x - ⟪s, x⟫` on the primal domain. Nonemptiness
excludes the case where the dual is `⊥` and the affine-gap image is empty. -/
public theorem mem_finite_domain_fenchelDual_iff_bddBelow
    (hdom : (dom f).Nonempty) {s : E} :
    s ∈ finite_domain (f⋆) ↔
      BddBelow ((fun x : E ↦ withTopRealPart f x - inner ℝ s x) '' dom f) :=
  (mem_finite_domain_fenchelDual_iff_bddAbove hdom).trans
    bddAbove_support_image_iff_bddBelow_affine_gap_image

/-- When the primal domain is nonempty, points outside the finite dual domain contribute
`⊥` to the bidual maximand. -/
private lemma fenchelBidual_maximand_eq_bot_of_not_mem_dom
    (hdom : (dom f).Nonempty) {s x : E} (hs : s ∉ finite_domain (f⋆)) :
    ((inner ℝ s x : EReal) - (f⋆) s) = ⊥ := by
  -- A finite primal witness rules out a bottom dual value. Outside the finite dual domain,
  -- the dual value must then be top.
  rcases hdom with ⟨y, hy⟩
  have hdual_ne_bot : (f⋆) s ≠ ⊥ := fenchelDual_ne_bot_of_mem_dom (f := f) (s := s) hy
  have hs_top : (f⋆) s = ⊤ := by
    by_contra hs_ne_top
    exact hs ((mem_finite_domain_iff).2 ⟨hs_ne_top, hdual_ne_bot⟩)
  rw [hs_top, EReal.sub_top]

/-- When the primal domain is nonempty, restricting the bidual supremum to the finite
dual domain leaves its value unchanged. -/
private lemma iSup_fenchelBidual_maximand_eq_iSup_dom
    (hdom : (dom f).Nonempty) (x : E) :
    (⨆ s : E, (inner ℝ s x : EReal) - (f⋆) s) =
      ⨆ s : finite_domain (f⋆), (inner ℝ s.1 x : EReal) - (f⋆) s.1 := by
  refine le_antisymm ?_ ?_
  · -- Every term outside the finite dual domain is bottom.
    refine iSup_le ?_
    intro s
    by_cases hs : s ∈ finite_domain (f⋆)
    · exact le_iSup (fun t : finite_domain (f⋆) ↦ (inner ℝ t.1 x : EReal) - (f⋆) t.1) ⟨s, hs⟩
    · rw [fenchelBidual_maximand_eq_bot_of_not_mem_dom (f := f) hdom hs]
      exact bot_le
  · -- Any point of `finite_domain (f⋆)` is also an index in the unrestricted supremum.
    refine iSup_le ?_
    intro s
    exact le_iSup (fun t : E ↦ (inner ℝ t x : EReal) - (f⋆) t) s.1

/-- If `f` has a finite value somewhere, the bidual supremum can be restricted to points
where the Fenchel dual has a finite value. -/
public theorem fenchelBidual_apply_eq_sSup_image_finite_domain_of_dom_nonempty
    (hdom : (dom f).Nonempty) (x : E) :
    (f⋆⋆) x =
      sSup ((fun s : E ↦ (inner ℝ s x : EReal) - (f⋆) s) '' finite_domain (f⋆)) := by
  -- A finite primal witness forces all terms outside the finite dual domain to be bottom.
  rw [fenchelBidual_apply, iSup_fenchelBidual_maximand_eq_iSup_dom hdom, sSup_image']

variable {x : E}

/-- At any point in the effective domain of `f`, the Fenchel bidual is bounded above by
the embedded value of `f`. -/
public theorem fenchelBidual_le_of_mem_dom
    (hx : x ∈ dom f) :
    (f⋆⋆) x ≤ withTopToEReal (f x) := by
  -- Rewrite the bidual as the supremum of the dual support terms over `finite_domain (f⋆)`.
  rw [fenchelBidual_apply_eq_sSup_image_finite_domain_of_dom_nonempty (f := f) ⟨x, hx⟩ x]
  refine sSup_le ?_
  rintro z ⟨s, _, rfl⟩
  have hsum : (inner ℝ s x : EReal) ≤ (f⋆) s + withTopToEReal (f x) := by
    -- Test the defining supremum of `f⋆ s` at the concrete primal point `x`.
    have hlower := fenchelDual_lower_bound_of_mem_dom (f := f) (s := s) hx
    exact (EReal.sub_le_iff_le_add (.inl (withTopToEReal_ne_bot_of_mem_dom (f := f) hx))
      (.inl (withTopToEReal_ne_top_of_mem_dom (f := f) hx))).1 hlower
  -- Rearranging that bound yields the desired estimate for this support term.
  exact EReal.sub_le_of_le_add' hsum

end

private lemma isConvexFunction_erealConst (c : EReal) :
    is_convex_function (fun _ : E ↦ c) := by
  by_cases hbot : c = ⊥
  · rw [hbot, is_convex_function_iff_convex_real_epigraph]
    have hepigraph : {p : E × ℝ | (⊥ : EReal) ≤ (p.2 : EReal)} = Set.univ := by
      ext p
      simp
    rw [hepigraph]
    exact (convex_univ : Convex ℝ (Set.univ : Set (E × ℝ)))
  by_cases htop : c = ⊤
  · rw [htop, is_convex_function_iff_convex_real_epigraph]
    have hepigraph : {p : E × ℝ | (⊤ : EReal) ≤ (p.2 : EReal)} = (∅ : Set (E × ℝ)) := by
      ext p
      simp
    rw [hepigraph]
    exact (convex_empty : Convex ℝ (∅ : Set (E × ℝ)))
  have hfinite : c = (((c.toReal : ℝ)) : EReal) := by
    symm
    exact EReal.coe_toReal htop hbot
  rw [hfinite, is_convex_function_iff_convex_real_epigraph]
  have hepigraph :
      {p : E × ℝ | (((c.toReal : ℝ) : EReal)) ≤ (p.2 : EReal)} =
        Set.univ ×ˢ Set.Ici c.toReal := by
    ext p
    simp
  rw [hepigraph]
  exact convex_univ.prod (convex_Ici _)

private lemma affinePairingSubReal_closed_and_convex (x : E) (c : ℝ) :
    LowerSemicontinuous
        (fun y : E ↦ ((((toDualMap ℝ E x) y : ℝ) : EReal) - (c : EReal))) ∧
      is_convex_function
        (fun y : E ↦ ((((toDualMap ℝ E x) y : ℝ) : EReal) - (c : EReal))) := by
  constructor
  · have hcont :
        Continuous (fun y : E ↦ (((((toDualMap ℝ E x) y) - c : ℝ) : EReal))) := by
      exact (continuous_coe_real_ereal.comp (((toDualMap ℝ E x).continuous).sub continuous_const))
    have hslice :
        LowerSemicontinuous (fun y : E ↦ (((((toDualMap ℝ E x) y) - c : ℝ) : EReal))) := by
      exact hcont.lowerSemicontinuous
    simpa [EReal.coe_sub] using hslice
  · have hconst :
        is_convex_function (fun _ : E ↦ (((-c : ℝ) : EReal))) :=
      isConvexFunction_erealConst (((-c : ℝ) : EReal))
    have hsum :
        is_convex_function
          ((fun y : E ↦ ((((toDualMap ℝ E x) y : ℝ) : EReal))) +
            fun _ : E ↦ (((-c : ℝ) : EReal))) := by
      exact
        is_convex_function_pointwise_add
          (Function.toEReal_isConvexFunction
            (LinearMap.convexOn (toDualMap ℝ E x).toLinearMap convex_univ))
          hconst
          (fun y ↦ by simp)
          (fun y ↦ by simp)
    simpa [Pi.add_apply, sub_eq_add_neg] using hsum

private lemma affinePairingMinusValue_closed_and_convex (f : E → EReal) (x : E) :
    LowerSemicontinuous (fun y : E ↦ ((((toDualMap ℝ E x) y : ℝ) : EReal) - f x)) ∧
      is_convex_function (fun y : E ↦ ((((toDualMap ℝ E x) y : ℝ) : EReal) - f x)) := by
  by_cases hbot : f x = ⊥
  · simpa [hbot] using
      (show LowerSemicontinuous (fun _ : E ↦ (⊤ : EReal)) ∧
          is_convex_function (fun _ : E ↦ (⊤ : EReal)) from
        ⟨lowerSemicontinuous_const, isConvexFunction_erealConst ⊤⟩)
  by_cases htop : f x = ⊤
  · simpa [htop] using
      (show LowerSemicontinuous (fun _ : E ↦ (⊥ : EReal)) ∧
          is_convex_function (fun _ : E ↦ (⊥ : EReal)) from
        ⟨lowerSemicontinuous_const, isConvexFunction_erealConst ⊥⟩)
  have hfinite : f x = ((((f x).toReal : ℝ)) : EReal) := by
    symm
    exact EReal.coe_toReal htop hbot
  rw [hfinite]
  exact affinePairingSubReal_closed_and_convex x (f x).toReal

/-- The primal Fenchel conjugate of an extended-real-valued function on a real inner-product space is lower semicontinuous and convex. -/
public theorem conjugate_function_closed_and_convex (f : E → EReal) :
    LowerSemicontinuous (conjugate_function_primal f) ∧
      is_convex_function (conjugate_function_primal f) := by
  rw [primalConjugate_eq_iSup]
  constructor
  · exact lowerSemicontinuous_iSup fun x ↦ (affinePairingMinusValue_closed_and_convex f x).1
  · exact is_convex_function_iSup fun x ↦ (affinePairingMinusValue_closed_and_convex f x).2

/-- The primal Fenchel conjugate is lower semicontinuous. -/
public theorem conjugate_function_lowerSemicontinuous (f : E → EReal) :
    LowerSemicontinuous (conjugate_function_primal f) :=
  (conjugate_function_closed_and_convex f).1

/-- The primal Fenchel conjugate is convex in the extended-real epigraph sense. -/
public theorem conjugate_function_convex (f : E → EReal) :
    is_convex_function (conjugate_function_primal f) :=
  (conjugate_function_closed_and_convex f).2

end
