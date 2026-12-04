/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.Analysis.Convex.WithTopFunction
public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.Order.Filter.Extr
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Vector subdifferentials for functions with values in ℝ ∪ {+∞}

`IsSubgradientAt` expresses affine lower support on the effective domain using an
inner-product pairing. The whole-space subdifferential collects these supporting
vectors. The constrained subdifferential requires the base point to lie in the
constraint set and tests the support inequality only on that set. Subgradients
also give supporting half-spaces for sublevel sets.

The common regular subdifferential is the intersection of the pointwise
subdifferentials on a set. A common subgradient gives an exact affine increment
between any two points of the set, so a real-valued function with a common
subgradient on a convex set is affine on each segment in the set.

## References

* Yurii Nesterov, *Introductory Lectures on Convex Optimization: A Basic Course*
  (2004), Chapters 3 and 7.
-/

@[expose] public section

open scoped WithTopConvexAnalysis

universe u

variable {V : Type u} [SeminormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- A vector `g` is a subgradient of an `ℝ ∪ {+∞}`-valued function `f` at `x0` if
`x0` lies in the effective domain of `f` and the affine function
`y ↦ f x0 + ⟪g, y - x0⟫` supports `f` from below on that domain. -/
def IsSubgradientAt (f : V → WithTop ℝ) (x0 g : V) : Prop :=
  x0 ∈ dom f ∧
    ∀ ⦃y : V⦄, y ∈ dom f →
      f y ≥ f x0 + (inner ℝ g (y - x0) : WithTop ℝ)

/-- A subgradient can only be taken at a point of `dom f`. -/
-- Proof sketch: project the first conjunct from the definition of `IsSubgradientAt`.
theorem IsSubgradientAt.mem_dom
    {f : V → WithTop ℝ} {x0 g : V} (hg : IsSubgradientAt f x0 g) :
    x0 ∈ dom f :=
  hg.1

/-- If `g` is a subgradient of `f` at `x0` and `f x ≤ f x0`, then `g` has nonnegative
inner product with the displacement `x0 - x`. -/
theorem IsSubgradientAt.nonneg_inner_sub_of_le
    {f : V → WithTop ℝ} {x0 g : V} (hg : IsSubgradientAt f x0 g)
    {x : V} (hx : f x ≤ f x0) :
    0 ≤ inner ℝ g (x0 - x) := by
  have hx0_dom : x0 ∈ dom f := hg.mem_dom
  have hx_dom : x ∈ dom f := lt_of_le_of_lt hx hx0_dom
  have hsupport : f x0 + (inner ℝ g (x - x0) : WithTop ℝ) ≤ f x0 :=
    le_trans (hg.2 hx_dom) hx
  rw [← coe_withTopRealPart hx0_dom] at hsupport
  have hreal : withTopRealPart f x0 + inner ℝ g (x - x0) ≤ withTopRealPart f x0 := by
    exact_mod_cast hsupport
  have hnonpos : inner ℝ g (x - x0) ≤ 0 :=
    le_of_add_le_add_left (by simpa only [add_zero] using hreal)
  simpa only [inner_sub_right, sub_nonpos, sub_nonneg] using hnonpos

/-- The subdifferential of `f` at `x0` is the set of all subgradients of `f` at `x0`. -/
def WithTopConvexAnalysis.subdifferential (f : V → WithTop ℝ) (x0 : V) : Set V :=
  {g | IsSubgradientAt f x0 g}

/-- Scoped notation for the vector subdifferential of a `WithTop ℝ`-valued function. -/
scoped[WithTopConvexAnalysis] notation:100 "∂" f "(" x ")" =>
  WithTopConvexAnalysis.subdifferential f x

/-- An `ℝ ∪ {+∞}`-valued function `f` is subdifferentiable on `Q` if its ambient
subdifferential is nonempty at each point of `Q`. -/
def WithTopConvexAnalysis.SubdifferentiableOn (f : V → WithTop ℝ) (Q : Set V) : Prop :=
  ∀ ⦃x : V⦄, x ∈ Q → (∂ f(x)).Nonempty

/-- If `f` is subdifferentiable on `Q`, then every point of `Q` admits a subgradient of `f`. -/
theorem WithTopConvexAnalysis.SubdifferentiableOn.subdifferential_nonempty
    {f : V → WithTop ℝ} {Q : Set V}
    (h : WithTopConvexAnalysis.SubdifferentiableOn f Q) {x : V} (hx : x ∈ Q) :
    (∂ f(x)).Nonempty :=
  h hx

/-- Membership in the subdifferential is exactly the defining subgradient inequality on the
effective domain. -/
-- Proof sketch: unfold `subdifferential`; membership in the defining set is exactly
-- `IsSubgradientAt f x0 g`.
@[simp]
theorem mem_subdifferential_iff
    {f : V → WithTop ℝ} {x0 g : V} :
    g ∈ WithTopConvexAnalysis.subdifferential f x0 ↔ IsSubgradientAt f x0 g :=
  Iff.rfl

/-- Every `g ∈ ∂ f(x0)` supports the lower level set of `f` at `x0`: if
`f x ≤ f x0`, then `0 ≤ inner ℝ g (x0 - x)`. -/
theorem subgradient_nonneg_on_sublevelSet_of_mem_subdifferential
    {f : V → WithTop ℝ} {x0 g : V}
    (hg : g ∈ ∂ f(x0)) {x : V} (hx : f x ≤ f x0) :
    0 ≤ inner ℝ g (x0 - x) :=
  (mem_subdifferential_iff.mp hg).nonneg_inner_sub_of_le hx

/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

/-- Every subgradient `g ∈ ∂ f(x0)` of a `WithTop ℝ`-valued function is a supporting vector
to the sublevel set `{x | f x ≤ f x0}` at `x0`: its inner product with `x - x0` is
nonpositive for every `x` in that set. -/
theorem WithTopConvexAnalysis.inner_sub_nonpos_of_mem_subdifferential
    {f : V → WithTop ℝ} {x0 g : V}
    (hg : g ∈ ∂ f(x0)) {x : V} (hx : f x ≤ f x0) :
    inner ℝ g (x - x0) ≤ 0 := by
  simpa only [inner_sub_right, sub_nonneg, sub_nonpos] using
    subgradient_nonneg_on_sublevelSet_of_mem_subdifferential hg hx

/-- If `x0 ∈ Q`, `xStar` minimizes the `WithTop ℝ`-valued function `f` on `Q`, and
`g` is a subgradient of `f` at `x0`, then `g` has nonnegative inner product with
`x0 - xStar`. Minimization gives `f xStar ≤ f x0`, so the sublevel-set inequality
applies at `xStar`. -/
theorem subgradient_inner_sub_nonneg_of_isMinOn
    {Q : Set V} {f : V → WithTop ℝ} {x0 xStar g : V}
    (hx0 : x0 ∈ Q) (hxStar : IsMinOn f Q xStar) (hg : g ∈ ∂ f(x0)) :
    0 ≤ inner ℝ g (x0 - xStar) := by
  exact
    subgradient_nonneg_on_sublevelSet_of_mem_subdifferential hg
      ((isMinOn_iff.mp hxStar) x0 hx0)

namespace IsSubgradientAt

/-- For a real-valued function, the subgradient condition after pointwise coercion to `WithTop ℝ`
is equivalent to the usual real-valued affine lower-support inequality. -/
theorem coe_real_iff
    {f : V → ℝ} {x0 g : V} :
    IsSubgradientAt (fun y ↦ (f y : WithTop ℝ)) x0 g ↔
      ∀ y : V, f y ≥ f x0 + inner ℝ g (y - x0) := by
  constructor
  · intro hg y
    have hy : y ∈ dom (fun z ↦ (f z : WithTop ℝ)) := by
      simp [withTopEffectiveDomain]
    have hineq :
        (((f x0 + inner ℝ g (y - x0) : ℝ) : WithTop ℝ) ≤ (f y : WithTop ℝ)) := by
      simpa using hg.2 hy
    exact_mod_cast hineq
  · intro h
    refine ⟨by simp [withTopEffectiveDomain], ?_⟩
    intro y hy
    have hineq :
        (((f x0 + inner ℝ g (y - x0) : ℝ) : WithTop ℝ) ≤ (f y : WithTop ℝ)) := by
      exact_mod_cast h y
    simpa using hineq

end IsSubgradientAt

/-- Membership in the lifted subdifferential of a real-valued function is exactly the usual
real-valued affine lower-support inequality. -/
@[simp]
theorem mem_subdifferential_coe_real_iff
    {f : V → ℝ} {x0 g : V} :
    g ∈ WithTopConvexAnalysis.subdifferential (fun y ↦ (f y : WithTop ℝ)) x0 ↔
      ∀ y : V, f y ≥ f x0 + inner ℝ g (y - x0) := by
  rw [mem_subdifferential_iff, IsSubgradientAt.coe_real_iff]

/-- The constrained subdifferential of `f` at `x0` relative to `Q` is the set of vectors whose
affine minorant inequality holds for every `y ∈ Q`, with `x0` itself constrained to lie in `Q`
and in the effective domain of `f`. -/
def constrainedSubdifferential
    (Q : Set V) (f : V → WithTop ℝ) (x0 : V) :
    Set V :=
  {g | x0 ∈ Q ∧
      x0 ∈ dom f ∧
      ∀ ⦃y : V⦄, y ∈ Q →
        f y ≥ f x0 + (inner ℝ g (y - x0) : WithTop ℝ)}

/-- Scoped notation for the vector subdifferential relative to a feasible set. -/
scoped[WithTopConvexAnalysis] notation:100 "∂[" Q "] " f:arg "(" x:arg ")" =>
  constrainedSubdifferential Q f x

/-- Membership in the constrained subdifferential is exactly its defining affine lower-support
condition on `Q`. -/
@[simp]
theorem mem_constrainedSubdifferential_iff
    {Q : Set V} {f : V → WithTop ℝ} {x0 g : V} :
    g ∈ constrainedSubdifferential Q f x0 ↔
      x0 ∈ Q ∧
        x0 ∈ dom f ∧
        ∀ ⦃y : V⦄, y ∈ Q →
          f y ≥ f x0 + (inner ℝ g (y - x0) : WithTop ℝ) :=
  Iff.rfl

/-- The subdifferential of a real-valued function `f` at `x` relative to `Q` is the constrained
subdifferential of its pointwise lift to `WithTop ℝ`. -/
abbrev subdifferentialWithin (Q : Set V) (f : V → ℝ) (x : V) : Set V :=
  constrainedSubdifferential Q (fun y ↦ (f y : WithTop ℝ)) x

/-- A vector `g` is a subgradient of a real-valued function `f` at `x` relative to `Q` exactly
when `x ∈ Q` and the affine function `y ↦ f x + ⟪g, y - x⟫` supports `f` from below on `Q`. -/
@[simp]
theorem mem_subdifferentialWithin_iff
    {Q : Set V} {f : V → ℝ} {x g : V} :
    g ∈ subdifferentialWithin Q f x ↔
      x ∈ Q ∧ ∀ ⦃y : V⦄, y ∈ Q → f y ≥ f x + inner ℝ g (y - x) := by
  change g ∈ constrainedSubdifferential Q (fun y ↦ (f y : WithTop ℝ)) x ↔ _
  rw [mem_constrainedSubdifferential_iff]
  constructor
  · rintro ⟨hxQ, -, hminorant⟩
    refine ⟨hxQ, ?_⟩
    intro y hy
    exact_mod_cast hminorant hy
  · rintro ⟨hxQ, hminorant⟩
    refine ⟨hxQ, by simp [withTopEffectiveDomain], ?_⟩
    intro y hy
    exact_mod_cast hminorant hy

/-- A vector `g` belongs to the whole-space subdifferential of a real-valued function `f` at
`x` exactly when `y ↦ f x + ⟪g, y - x⟫` supports `f` from below at every point. -/
theorem mem_subdifferentialWithin_univ_iff
    {f : V → ℝ} {x g : V} :
    g ∈ subdifferentialWithin Set.univ f x ↔
      ∀ y : V, f y ≥ f x + inner ℝ g (y - x) := by
  constructor
  · intro hg y
    exact (mem_subdifferentialWithin_iff.mp hg).2 (Set.mem_univ y)
  · intro h
    refine mem_subdifferentialWithin_iff.mpr ⟨Set.mem_univ x, ?_⟩
    intro y _
    exact h y

/-- For any constraint set `Q` and base point `x`, the constrained subdifferential of an
extended-real-valued function `f : V → WithTop ℝ` is convex in the subgradient variable. -/
theorem WithTopConvexAnalysis.convex_constrainedSubdifferential
    {Q : Set V} {f : V → WithTop ℝ} {x : V} :
    Convex ℝ (∂[Q] f(x)) := by
  rw [convex_iff_add_mem]
  intro g₁ hg₁ g₂ hg₂ a b ha hb hab
  rcases (mem_constrainedSubdifferential_iff.mp hg₁) with ⟨hxQ, hxdom, hg₁'⟩
  rcases (mem_constrainedSubdifferential_iff.mp hg₂) with ⟨_, _, hg₂'⟩
  refine mem_constrainedSubdifferential_iff.mpr ⟨hxQ, hxdom, ?_⟩
  intro y hyQ
  by_cases hyf : y ∈ dom f
  · -- At finite values the support inequalities give real upper bounds on the slopes.
    have hg₁_real : withTopRealPart f x + inner ℝ g₁ (y - x) ≤ withTopRealPart f y := by
      apply (le_withTopRealPart_iff hyf).mpr
      rw [WithTop.coe_add, coe_withTopRealPart hxdom]
      exact hg₁' hyQ
    have hg₂_real : withTopRealPart f x + inner ℝ g₂ (y - x) ≤ withTopRealPart f y := by
      apply (le_withTopRealPart_iff hyf).mpr
      rw [WithTop.coe_add, coe_withTopRealPart hxdom]
      exact hg₂' hyQ
    let d : ℝ := withTopRealPart f y - withTopRealPart f x
    have hslope₁ : inner ℝ g₁ (y - x) ≤ d := le_sub_left_of_add_le hg₁_real
    have hslope₂ : inner ℝ g₂ (y - x) ≤ d := le_sub_left_of_add_le hg₂_real
    have hslope_combo : inner ℝ (a • g₁ + b • g₂) (y - x) ≤ d := by
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
      calc
        a * inner ℝ g₁ (y - x) + b * inner ℝ g₂ (y - x) ≤ a * d + b * d :=
          add_le_add (mul_le_mul_of_nonneg_left hslope₁ ha) (mul_le_mul_of_nonneg_left hslope₂ hb)
        _ = d := by rw [← add_mul, hab, one_mul]
    have hcombo_real :
        withTopRealPart f x + inner ℝ (a • g₁ + b • g₂) (y - x) ≤ withTopRealPart f y :=
      add_le_of_le_sub_left hslope_combo
    have hcombo_withTop := (le_withTopRealPart_iff hyf).mp hcombo_real
    rwa [WithTop.coe_add, coe_withTopRealPart hxdom] at hcombo_withTop
  · -- Outside the effective domain the support inequality holds because `f y = ⊤`.
    rw [mem_withTopEffectiveDomain_iff, not_lt_top_iff] at hyf
    rw [hyf]
    exact le_top

/-- If the constrained subdifferential of `f` is nonempty at every point of `Q`, then
`Q` lies in the effective domain of `f`. Each constrained subgradient certifies finiteness
at its base point. -/
theorem subset_dom_of_constrainedSubdifferential_nonempty
    {Q : Set V} {f : V → WithTop ℝ}
    (hsubgrad : ∀ x ∈ Q, (∂[Q] f(x)).Nonempty) : Q ⊆ dom f := by
  intro x hx
  rcases hsubgrad x hx with ⟨g, hg⟩
  exact (mem_constrainedSubdifferential_iff.mp hg).2.1

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- If `v ∈ Q` and `Ψ v` is finite, then the affine optimality inequality
`Ψ v ≤ ⟪s, x - v⟫ + Ψ x` for every `x ∈ Q` makes `-s` a constrained subgradient of `Ψ`
at `v` relative to `Q`. -/
theorem neg_mem_constrainedSubdifferential_of_affine_optimality
    {Q : Set E} {Ψ : E → WithTop ℝ} {s v : E}
    (hvQ : v ∈ Q)
    (hv_finite : Ψ v < ⊤)
    (hoptimal :
      ∀ ⦃x : E⦄, x ∈ Q →
        (((inner ℝ s (x - v) : ℝ) : WithTop ℝ) + Ψ x) ≥ Ψ v) :
    -s ∈ ∂[Q] Ψ(v) := by
  have hvDom : v ∈ dom Ψ := mem_withTopEffectiveDomain_iff.mpr hv_finite
  refine mem_constrainedSubdifferential_iff.mpr ⟨hvQ, hvDom, ?_⟩
  intro x hx
  rw [inner_neg_left]
  by_cases hx_finite : Ψ x < ⊤
  · have hxDom : x ∈ dom Ψ := mem_withTopEffectiveDomain_iff.mpr hx_finite
    have hopt := hoptimal hx
    rw [← coe_withTopRealPart hvDom, ← coe_withTopRealPart hxDom] at hopt ⊢
    have hreal : withTopRealPart Ψ v ≤ inner ℝ s (x - v) + withTopRealPart Ψ x := by
      exact_mod_cast hopt
    have hsupport : withTopRealPart Ψ v + -inner ℝ s (x - v) ≤ withTopRealPart Ψ x := by
      rw [← sub_eq_add_neg, sub_le_iff_le_add]
      simpa only [add_comm] using hreal
    exact_mod_cast hsupport
  · rw [not_lt_top_iff.mp hx_finite]
    exact le_top

variable (Q : Set E) (f : E → WithTop ℝ)

/-- If the constrained subdifferential is nonempty everywhere on `Q`, then every point of
`Q` belongs to the effective domain of `f`. Each subgradient certifies finiteness at its base
point. -/
lemma mem_dom_of_constrainedSubdifferential_nonempty
    (hsub : ∀ x ∈ Q, (∂[Q] f(x)).Nonempty) {x : E} (hx : x ∈ Q) :
    x ∈ dom f := by
  rcases hsub x hx with ⟨g, hg⟩
  exact (mem_constrainedSubdifferential_iff.mp hg).2.1

/-- A constrained subgradient at `x` gives an affine lower bound for the real representative of
`f` at every finite point `y` of `Q`. The bound follows by taking the real values at the two
finite endpoints of the extended-valued support inequality. -/
lemma withTopRealPart_le_of_mem_constrainedSubdifferential
    {x y g : E} (hg : g ∈ ∂[Q] f(x)) (hyQ : y ∈ Q) (hyDom : y ∈ dom f) :
    withTopRealPart f x + inner ℝ g (y - x) ≤ withTopRealPart f y := by
  have hxDom : x ∈ dom f := (mem_constrainedSubdifferential_iff.mp hg).2.1
  have hsupport : f y ≥ f x + (inner ℝ g (y - x) : WithTop ℝ) :=
    (mem_constrainedSubdifferential_iff.mp hg).2.2 hyQ
  rw [← coe_withTopRealPart hyDom, ← coe_withTopRealPart hxDom] at hsupport
  exact_mod_cast hsupport

end

/-- The common regular subdifferential of `f` on `X` is the intersection of the pointwise
subdifferentials of `f` at all `x ∈ X`. -/
def commonRegularSubdifferential (f : V → WithTop ℝ) (X : Set V) : Set V :=
  ⋂ x ∈ X, WithTopConvexAnalysis.subdifferential f x

/-- Scoped notation for the common regular subdifferential of a `WithTop ℝ`-valued function. -/
scoped[WithTopConvexAnalysis] notation:max "∂̂ " f:arg "(" X:arg ")" =>
  commonRegularSubdifferential f X

/-- Membership in the common regular subdifferential means belonging to every pointwise
subdifferential at `x ∈ X`. -/
@[simp]
theorem mem_commonRegularSubdifferential_iff
    {f : V → WithTop ℝ} {X : Set V} {g : V} :
    g ∈ commonRegularSubdifferential f X ↔
      ∀ x ∈ X, g ∈ WithTopConvexAnalysis.subdifferential f x := by
  simp only [commonRegularSubdifferential, Set.mem_iInter₂]

/-- Every common regular subgradient on `X` is a pointwise subgradient at each `x ∈ X`. -/
theorem commonRegularSubdifferential_subset_subdifferential
    {f : V → WithTop ℝ} {X : Set V} {x : V} (hx : x ∈ X) :
    commonRegularSubdifferential f X ⊆ WithTopConvexAnalysis.subdifferential f x := by
  intro g hg
  exact (mem_commonRegularSubdifferential_iff.mp hg) x hx

/-- The common regular subdifferential of a real-valued function on `X` is the common regular
subdifferential of its pointwise lift to `WithTop ℝ`. -/
abbrev commonRegularSubdifferentialOn (X : Set V) (f : V → ℝ) : Set V :=
  commonRegularSubdifferential (fun x ↦ (f x : WithTop ℝ)) X

/-- Scoped notation for the common regular subdifferential of a real-valued function. -/
scoped[WithTopConvexAnalysis] notation:max "∂̂ " f:arg "(" X:arg ")" =>
  commonRegularSubdifferentialOn X f

/-- A vector belongs to the common regular subdifferential of a real-valued function on `X` if
and only if its affine lower-support inequality holds at each `x ∈ X` for every `y : V`. -/
theorem mem_commonRegularSubdifferentialOn_iff
    {X : Set V} {f : V → ℝ} {g : V} :
    g ∈ commonRegularSubdifferentialOn X f ↔
      ∀ x ∈ X, ∀ y : V, f y ≥ f x + inner ℝ g (y - x) := by
  constructor
  · intro hg x hx
    exact mem_subdifferential_coe_real_iff.mp <|
      (mem_commonRegularSubdifferential_iff.mp hg) x hx
  · intro hg
    rw [mem_commonRegularSubdifferential_iff]
    intro x hx
    exact mem_subdifferential_coe_real_iff.mpr <| hg x hx

/-- A common regular subgradient `g` of a real-valued function `f` on `X` gives the affine
increment `f x₁ = f x₀ + ⟪g, x₁ - x₀⟫` for every pair `x₀, x₁ ∈ X`. -/
-- Apply the support inequality at each endpoint with the other endpoint as the evaluation
-- point. The resulting lower and upper bounds give equality.
theorem eq_add_inner_of_mem_commonRegularSubdifferential
    {X : Set V} {f : V → ℝ}
    {g x0 x1 : V} (hg : g ∈ ∂̂ f(X))
    (hx0 : x0 ∈ X) (hx1 : x1 ∈ X) :
    f x1 = f x0 + inner ℝ g (x1 - x0) := by
  have hgX := mem_commonRegularSubdifferentialOn_iff.mp hg
  have hg0 : ∀ y : V, f y ≥ f x0 + inner ℝ g (y - x0) := hgX x0 hx0
  have hg1 : ∀ y : V, f y ≥ f x1 + inner ℝ g (y - x1) := hgX x1 hx1
  have h01 : f x0 + inner ℝ g (x1 - x0) ≤ f x1 := by
    simpa [ge_iff_le] using hg0 x1
  have hinv : inner ℝ g (x0 - x1) = -inner ℝ g (x1 - x0) := by
    rw [show x0 - x1 = -(x1 - x0) by abel, inner_neg_right]
  have h10 : f x1 ≤ f x0 + inner ℝ g (x1 - x0) := by
    have h : f x1 + inner ℝ g (x0 - x1) ≤ f x0 := by
      simpa [ge_iff_le] using hg1 x0
    have h' : f x1 + (-inner ℝ g (x1 - x0)) ≤ f x0 := by
      simpa [hinv] using h
    linarith
  linarith

/-- If a real-valued function `f` has a common regular subgradient on a convex set `X`, then
`f` is affine on every segment with endpoints in `X`. -/
-- Choose a common regular subgradient and use convexity to put the interpolated point in
-- `X`. The increments from the first endpoint to the interpolated point and to the second
-- endpoint are related by linearity in the displacement.
theorem map_segment_eq_of_commonRegularSubdifferential_nonempty
    {X : Set V} {f : V → ℝ}
    (hX_convex : Convex ℝ X)
    (hfacet_nonempty : (∂̂ f(X)).Nonempty)
    {x0 x1 : V} (hx0 : x0 ∈ X) (hx1 : x1 ∈ X) {α : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    f ((1 - α) • x0 + α • x1) = (1 - α) * f x0 + α * f x1 := by
  rcases hfacet_nonempty with ⟨g, hg⟩
  let z : V := (1 - α) • x0 + α • x1
  have hα0 : 0 ≤ 1 - α := by
    linarith [hα.2]
  have hsum : (1 - α) + α = 1 := by
    ring
  have hz : z ∈ X := by
    dsimp [z]
    exact hX_convex hx0 hx1 hα0 hα.1 hsum
  have hz0 : f z = f x0 + inner ℝ g (z - x0) :=
    eq_add_inner_of_mem_commonRegularSubdifferential hg hx0 hz
  have h10 : f x1 = f x0 + inner ℝ g (x1 - x0) :=
    eq_add_inner_of_mem_commonRegularSubdifferential hg hx0 hx1
  have hzsub : z - x0 = α • (x1 - x0) := by
    dsimp [z]
    calc
      ((1 - α) • x0 + α • x1) - x0 = α • x1 + (-x0 + (1 - α) • x0) := by
        abel
      _ = α • x1 + (((-1 : ℝ) + (1 - α)) • x0) := by
        congr 1
        rw [show -x0 = (-1 : ℝ) • x0 by simp, ← add_smul]
      _ = α • x1 + (-(α • x0)) := by
        congr 1
        ring_nf
        simp
      _ = α • (x1 - x0) := by
        rw [sub_eq_add_neg, smul_add, smul_neg]
  rw [hz0, h10, hzsub, inner_smul_right]
  ring
