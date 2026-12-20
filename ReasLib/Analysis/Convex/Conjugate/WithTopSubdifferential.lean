/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Conjugate.Primal
public import ReasLib.Analysis.Convex.Subdifferential.WithTop
import Mathlib.Tactic.Linarith

/-!
# Fenchel duality at subgradients

For a function with values in `WithTop ℝ`, a subgradient at a point belongs
to the finite domain of the Fenchel dual and gives equality in the
Fenchel–Young inequality. The primal point then gives an affine lower
support for the dual on its finite domain. In particular, a nonempty
subdifferential guarantees that the dual has a nonempty finite domain and
that the bidual agrees with the primal at that point.

## References

* Yurii Nesterov, *Introductory Lectures on Convex Optimization: A Basic Course*
  (2004), Chapters 3 and 6.
-/

public section

open scoped ConvexAnalysis WithTopConvexAnalysis

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {f : E → WithTop ℝ} {x : E}

/-- At a subgradient, the Fenchel dual is bounded above by the support value
`⟪g, x⟫ - f x`. -/
private lemma fenchelDual_le_subgradient_support_value {x g : E}
    (hg : g ∈ ∂ f(x)) :
    (f⋆) g ≤ (inner ℝ g x : EReal) - withTopToEReal (f x) := by
  have hsub : IsSubgradientAt f x g := mem_subdifferential_iff.mp hg
  have hx : x ∈ dom f := hsub.mem_dom
  rw [fenchelDual_apply_eq_sSup_image_dom]
  refine sSup_le ?_
  rintro z ⟨y, hy, rfl⟩
  have hineq : f y ≥ f x + (inner ℝ g (y - x) : WithTop ℝ) := hsub.2 hy
  have hineq_real : withTopRealPart f y ≥ withTopRealPart f x + inner ℝ g (y - x) := by
    -- On `dom f`, the `WithTop` inequality is an ordinary real inequality.
    have hineq' :
        (((withTopRealPart f y : ℝ) : WithTop ℝ) ≥
          ((withTopRealPart f x + inner ℝ g (y - x) : ℝ) : WithTop ℝ)) := by
      rw [WithTop.coe_add, coe_withTopRealPart hy, coe_withTopRealPart hx]
      simpa [ge_iff_le] using hineq
    exact_mod_cast hineq'
  have hinner : inner ℝ g y = inner ℝ g x + inner ℝ g (y - x) := by
    -- Expand `⟪g, y⟫` along the decomposition `y = x + (y - x)`.
    calc
      inner ℝ g y = inner ℝ g (x + (y - x)) := by simp
      _ = inner ℝ g x + inner ℝ g (y - x) := by rw [inner_add_right]
  have hreal : inner ℝ g y - withTopRealPart f y ≤ inner ℝ g x - withTopRealPart f x := by
    -- After moving to real coordinates, the subgradient inequality is exactly the desired bound.
    linarith only [hinner, hineq_real]
  -- Re-express both finite function values as real coefficients in `EReal`.
  change (inner ℝ g y : EReal) - withTopToEReal (f y) ≤
    (inner ℝ g x : EReal) - withTopToEReal (f x)
  rw [withTopToEReal_eq_coe_withTopRealPart_of_mem_dom hx,
    withTopToEReal_eq_coe_withTopRealPart_of_mem_dom hy]
  simpa only [EReal.coe_sub] using EReal.coe_le_coe hreal

-- Proof sketch: for any `g ∈ ∂ f(x)`, the subgradient inequality bounds every term
-- `⟪g, y⟫ - f y` by `⟪g, x⟫ - f x`, so the supremum defining `(f⋆) g` is finite and therefore
-- `g ∈ finite_domain (f⋆)`.
/-- Every subgradient at `x` lies in the finite domain of the Fenchel dual. -/
public theorem subdifferential_subset_finite_domain_fenchelDual :
    ∂ f(x) ⊆ finite_domain (f⋆) := by
  intro g hg
  have hsub : IsSubgradientAt f x g := mem_subdifferential_iff.mp hg
  have hx : x ∈ dom f := hsub.mem_dom
  have hdual_ne_bot : (f⋆) g ≠ ⊥ := fenchelDual_ne_bot_of_mem_dom (f := f) (s := g) hx
  have hdual_le := fenchelDual_le_subgradient_support_value (f := f) (x := x) hg
  have hsupport_ne_top : ((inner ℝ g x : EReal) - withTopToEReal (f x)) ≠ ⊤ := by
    -- The support value is finite because `x ∈ dom f`.
    rw [withTopToEReal_eq_coe_withTopRealPart_of_mem_dom (f := f) hx, ← EReal.coe_sub]
    exact EReal.coe_ne_top _
  have hdual_ne_top : (f⋆) g ≠ ⊤ := by
    -- A value bounded above by a finite support term cannot be `⊤`.
    exact ne_of_lt (lt_of_le_of_lt hdual_le (lt_top_iff_ne_top.mpr hsupport_ne_top))
  exact (mem_finite_domain_iff).2 ⟨hdual_ne_top, hdual_ne_bot⟩

/-- If the subdifferential of `f` at `x` is nonempty, then the finite domain of its
Fenchel dual is nonempty. -/
public theorem finite_domain_fenchelDual_nonempty
    (hsub : (∂ f(x)).Nonempty) :
    (finite_domain (f⋆)).Nonempty := by
  rcases hsub with ⟨g, hg⟩
  -- A subgradient is automatically a finite point of the Fenchel dual.
  exact ⟨g, subdifferential_subset_finite_domain_fenchelDual hg⟩

/-- If `g ∈ ∂ f(x)`, the primal value `f x` is finite and its embedding in `EReal` satisfies
the Fenchel–Young equality with the dual value at `g`. -/
public theorem add_fenchelDual_eq_inner_of_mem_subdifferential {g : E}
    (hg : g ∈ ∂ f(x)) :
    withTopToEReal (f x) + (f⋆) g = (inner ℝ g x : EReal) := by
  have hx : x ∈ dom f := (mem_subdifferential_iff.mp hg).mem_dom
  have hne_bot := withTopToEReal_ne_bot_of_mem_dom (f := f) hx
  have hne_top := withTopToEReal_ne_top_of_mem_dom (f := f) hx
  -- The primal subgradient bounds the supremum above, and testing at `x` bounds it below.
  rw [add_comm]
  exact le_antisymm
    ((EReal.le_sub_iff_add_le (.inl hne_bot) (.inl hne_top)).mp
      (fenchelDual_le_subgradient_support_value hg))
    ((EReal.sub_le_iff_le_add (.inl hne_bot) (.inl hne_top)).mp
      (fenchelDual_lower_bound_of_mem_dom hx))

/-- If `g ∈ ∂ f(x)`, then `g` belongs to the finite domain of the Fenchel dual, and `x`
gives an affine lower support at `g` on that domain. -/
public theorem fenchelDual_lower_support_of_mem_subdifferential {g : E}
    (hg : g ∈ ∂ f(x)) :
    g ∈ finite_domain (f⋆) ∧
      ∀ ⦃h : E⦄, h ∈ finite_domain (f⋆) →
        (f⋆) h ≥ (f⋆) g + (inner ℝ x (h - g) : EReal) := by
  refine ⟨subdifferential_subset_finite_domain_fenchelDual hg, ?_⟩
  intro h _
  have hx : x ∈ dom f := (mem_subdifferential_iff.mp hg).mem_dom
  have hne_bot := withTopToEReal_ne_bot_of_mem_dom (f := f) hx
  have hne_top := withTopToEReal_ne_top_of_mem_dom (f := f) hx
  have hinner : inner ℝ g x + inner ℝ x (h - g) = inner ℝ h x := by
    rw [inner_sub_right, real_inner_comm x g, real_inner_comm x h]
    linarith only
  have hsupport : (f⋆) g + (inner ℝ x (h - g) : EReal) ≤
      (inner ℝ h x : EReal) - withTopToEReal (f x) := by
    apply (EReal.le_sub_iff_add_le (.inl hne_bot) (.inl hne_top)).mpr
    calc
      (f⋆) g + (inner ℝ x (h - g) : EReal) + withTopToEReal (f x)
          = withTopToEReal (f x) + (f⋆) g + (inner ℝ x (h - g) : EReal) := by ac_rfl
      _ = (inner ℝ g x : EReal) + (inner ℝ x (h - g) : EReal) := by
        rw [add_fenchelDual_eq_inner_of_mem_subdifferential hg]
      _ ≤ (inner ℝ h x : EReal) := by rw [← EReal.coe_add, hinner]
  -- Testing the dual supremum at `x` gives the bound at `h`.
  exact hsupport.trans (fenchelDual_lower_bound_of_mem_dom hx)

/-- At a subgradient, the bidual support term bounds the embedded primal value from above. -/
private lemma subgradient_support_term_ge_value {x g : E}
    (hg : g ∈ ∂ f(x)) :
    withTopToEReal (f x) ≤ (inner ℝ g x : EReal) - (f⋆) g := by
  have hsub : IsSubgradientAt f x g := mem_subdifferential_iff.mp hg
  have hx : x ∈ dom f := hsub.mem_dom
  have hg_dom : g ∈ finite_domain (f⋆) := subdifferential_subset_finite_domain_fenchelDual hg
  have hg_mem := mem_finite_domain_iff.mp hg_dom
  have hsupport := fenchelDual_le_subgradient_support_value (f := f) (x := x) hg
  -- Convert the upper bound on `f⋆ g` into the corresponding lower bound on the support term.
  rw [EReal.le_sub_iff_add_le (.inl hg_mem.2) (.inl hg_mem.1)]
  rw [EReal.le_sub_iff_add_le (.inl (withTopToEReal_ne_bot_of_mem_dom (f := f) hx))
    (.inl (withTopToEReal_ne_top_of_mem_dom (f := f) hx))] at hsupport
  simpa [add_comm] using hsupport

/-- If the subdifferential at `x` is nonempty, then the Fenchel bidual
agrees with the original value at `x`. -/
public theorem fenchelBidual_eq_of_subdifferential_nonempty
    (hsub : (∂ f(x)).Nonempty) :
    (f⋆⋆) x = withTopToEReal (f x) := by
  rcases hsub with ⟨g, hg⟩
  have hx : x ∈ dom f := (mem_subdifferential_iff.mp hg).mem_dom
  have hupper : (f⋆⋆) x ≤ withTopToEReal (f x) := fenchelBidual_le_of_mem_dom (f := f) hx
  have hg_dom : g ∈ finite_domain (f⋆) := subdifferential_subset_finite_domain_fenchelDual hg
  have hsupport : withTopToEReal (f x) ≤ (inner ℝ g x : EReal) - (f⋆) g :=
    subgradient_support_term_ge_value (f := f) (x := x) hg
  -- The support term gives the reverse bound to the bidual upper bound.
  have hterm : (inner ℝ g x : EReal) - (f⋆) g ≤ (f⋆⋆) x := by
    -- The subgradient witness contributes one admissible term to the bidual supremum.
    rw [fenchelBidual_apply_eq_sSup_image_finite_domain_of_dom_nonempty (f := f) ⟨x, hx⟩ x]
    exact le_sSup ⟨g, hg_dom, rfl⟩
  exact le_antisymm hupper (hsupport.trans hterm)

end
