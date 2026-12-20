/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Data.EReal.Basic
public import Mathlib.Algebra.Order.WithTop.Untop0
public import Mathlib.Data.Set.Prod
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Constructions.SumProd
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.Semicontinuity.Defs
public import ReasLib.Analysis.Convex.Homogeneity
import ReasLib.Analysis.Convex.Function

/-!
# Convex functions with values in `WithTop ℝ`

This module develops effective domains, real representatives at finite
points, and the embedding into the extended reals. Extending a real objective
by `+∞` outside its feasible set makes that set the effective domain. Positive
homogeneity preserves the effective domain under nonnegative scaling.

Convexity of the real-height epigraph is equivalent to convexity of the real
representative on the effective domain. The module also gives an affine-ray
criterion, describes constrained epigraphs and real sublevels, and expresses
the epigraph of a pointwise maximum as the intersection of epigraphs.

## References

* Yurii Nesterov, *Introductory Lectures on Convex Optimization: A Basic Course*,
  Chapters 3, 5, and 6.
* R. Tyrrell Rockafellar, *Convex Analysis*, Section 39.
-/

@[expose] public section

universe u v

/-- The effective domain of an `ℝ ∪ {+∞}`-valued function, i.e. the points where the value is
finite. -/
abbrev withTopEffectiveDomain {X : Type u} (f : X → WithTop ℝ) : Set X :=
  {x | f x < ⊤}

/-- Textbook notation for the effective domain of an `ℝ ∪ {+∞}`-valued function. -/
scoped[WithTopConvexAnalysis] notation "dom " f:arg => withTopEffectiveDomain f

/-- The topological closure of the effective domain of an `ℝ ∪ {+∞}`-valued function. -/
scoped[WithTopConvexAnalysis] notation "Dom " f:arg => closure (withTopEffectiveDomain f)

open scoped WithTopConvexAnalysis

/-- The canonical embedding of `ℝ ∪ {+∞}` into `[-∞, +∞]`. -/
abbrev withTopToEReal : WithTop ℝ → EReal := ((↑) : WithTop ℝ → WithBot (WithTop ℝ))

/-- The real-valued representative of an `ℝ ∪ {+∞}`-valued function, obtained by reading off its
finite value on the effective domain and extending by `0` outside that domain. -/
abbrev withTopRealPart {X : Type u} (f : X → WithTop ℝ) : X → ℝ :=
  WithTop.untop₀ ∘ f

/-- A point lies in the effective domain exactly when the function value is finite there. -/
@[simp] theorem mem_withTopEffectiveDomain_iff {X : Type u} {f : X → WithTop ℝ} {x : X} :
    x ∈ dom f ↔ f x < ⊤ :=
  Iff.rfl

/-- Precomposition pulls the effective domain back along the precomposing function. -/
theorem withTopEffectiveDomain_comp {X : Type u} {Y : Type v}
    (σ : Y → WithTop ℝ) (g : X → Y) :
    withTopEffectiveDomain (σ ∘ g) = g ⁻¹' withTopEffectiveDomain σ := by
  rfl

/-- The effective domain of a proper lower semicontinuous `WithTop ℝ`-valued function `σ`
on finite-dimensional Euclidean space is the set of points where `σ` is finite. -/
theorem withTopEffectiveDomain_eq {d : ℕ} (σ : EuclideanSpace ℝ (Fin d) → WithTop ℝ)
    (hProper : ∃ x, σ x < ⊤) (hLsc : LowerSemicontinuous σ) :
    withTopEffectiveDomain σ = {x | σ x < ⊤} := by
  rfl

namespace WithTopConvexAnalysis

variable {E : Type u} [SMul NNReal E]

/-- A function `f : E → WithTop ℝ` is positively homogeneous of real degree `p` when its
effective domain is closed under scaling by `τ : NNReal` and its finite real part scales there
by `Real.rpow (τ : ℝ) p`. -/
abbrev IsPositivelyHomogeneous (p : ℝ) (f : E → WithTop ℝ) : Prop :=
  IsPositivelyHomogeneousOn p (dom f) (withTopRealPart f)

namespace IsPositivelyHomogeneous

/-- Positive homogeneity of a `WithTop ℝ`-valued function is equivalent to positive homogeneity
of its finite real part on its effective domain, with the same real degree. -/
theorem iff_on {p : ℝ} {f : E → WithTop ℝ} :
    IsPositivelyHomogeneous p f ↔ IsPositivelyHomogeneousOn p (dom f) (withTopRealPart f) :=
  Iff.rfl

/-- The effective domain of a positively homogeneous function is closed under nonnegative
scalar multiplication. -/
theorem smul_mem {p : ℝ} {f : E → WithTop ℝ}
    (hhom : IsPositivelyHomogeneous p f) {x : E} (hx : x ∈ dom f) (τ : NNReal) :
    τ • x ∈ dom f :=
  IsPositivelyHomogeneousOn.smul_mem hhom hx τ

/-- At a point of the effective domain of a positively homogeneous function of degree `p`,
scaling the input by `τ : NNReal` scales the finite real part by `Real.rpow (τ : ℝ) p`. -/
theorem map_smul {p : ℝ} {f : E → WithTop ℝ}
    (hhom : IsPositivelyHomogeneous p f) {x : E} (hx : x ∈ dom f) (τ : NNReal) :
    withTopRealPart f (τ • x) = Real.rpow (τ : ℝ) p • withTopRealPart f x :=
  IsPositivelyHomogeneousOn.map_smul hhom hx τ

end IsPositivelyHomogeneous

end WithTopConvexAnalysis

section

variable {E : Type u}

/-- The `WithTop ℝ`-valued extension of a real-valued function `f` by `+∞` outside the feasible
set `Q`. -/
noncomputable def fenchelPrimalExtension (Q : Set E) (f : E → ℝ) : E → WithTop ℝ :=
  fun x ↦
    let dec := Classical.propDecidable (x ∈ Q)
    @ite (WithTop ℝ) (x ∈ Q) dec (f x : WithTop ℝ) ⊤

/-- On `Q`, `fenchelPrimalExtension Q f` agrees with the original real-valued function `f`. -/
@[simp] theorem fenchelPrimalExtension_apply_of_mem {Q : Set E} {f : E → ℝ} {x : E}
    (hx : x ∈ Q) :
    fenchelPrimalExtension Q f x = (f x : WithTop ℝ) := by
  simp [fenchelPrimalExtension, hx]

/-- Outside `Q`, `fenchelPrimalExtension Q f` takes the value `+∞`. -/
@[simp] theorem fenchelPrimalExtension_apply_of_not_mem {Q : Set E} {f : E → ℝ} {x : E}
    (hx : x ∉ Q) :
    fenchelPrimalExtension Q f x = ⊤ := by
  simp [fenchelPrimalExtension, hx]

open Classical in
/-- Extending the real zero function by positive infinity outside an arbitrary set `Q` gives
the `WithTop ℝ`-valued indicator, which is zero on `Q` and positive infinity off `Q`. -/
theorem fenchelPrimalExtension_zero_apply (Q : Set E) (x : E) :
    fenchelPrimalExtension Q (fun _ : E ↦ (0 : ℝ)) x =
      if x ∈ Q then (0 : WithTop ℝ) else ⊤ := by
  by_cases hx : x ∈ Q
  · simpa only [ite_eq_left hx, WithTop.coe_zero] using
      (fenchelPrimalExtension_apply_of_mem (f := fun _ : E ↦ (0 : ℝ)) hx)
  · rw [ite_eq_right hx]
    exact fenchelPrimalExtension_apply_of_not_mem hx

/-- A point belongs to the effective domain of `fenchelPrimalExtension Q f` exactly when it
belongs to the feasible set `Q`. -/
@[simp] theorem mem_dom_fenchelPrimalExtension_iff {Q : Set E} {f : E → ℝ} {x : E} :
    x ∈ dom (fenchelPrimalExtension Q f) ↔ x ∈ Q := by
  rw [mem_withTopEffectiveDomain_iff]
  constructor
  · intro hx
    by_contra hQ
    simp [fenchelPrimalExtension_apply_of_not_mem hQ] at hx
  · intro hx
    simp [fenchelPrimalExtension_apply_of_mem hx]

/-- The effective domain of the `+∞`-extension is the original feasible set. -/
@[simp] theorem dom_fenchelPrimalExtension {Q : Set E} {f : E → ℝ} :
    dom (fenchelPrimalExtension Q f) = Q := by
  ext x
  exact mem_dom_fenchelPrimalExtension_iff

/-- On the feasible set `Q`, the finite real part of `fenchelPrimalExtension Q f` equals `f`. -/
@[simp] theorem withTopRealPart_fenchelPrimalExtension_apply_of_mem
    {Q : Set E} {f : E → ℝ} {x : E} (hx : x ∈ Q) :
    withTopRealPart (fenchelPrimalExtension Q f) x = f x := by
  simp [withTopRealPart, fenchelPrimalExtension_apply_of_mem hx]

end

/-- On the effective domain, the real-valued representative agrees with the underlying finite
real value of the function. -/
theorem withTopRealPart_eq_untop {X : Type u} {f : X → WithTop ℝ} {x : X}
    (hx : x ∈ dom f) :
    withTopRealPart f x = (f x).untop (ne_of_lt hx) := by
  have hne : f x ≠ ⊤ := ne_of_lt hx
  apply WithTop.coe_injective
  simpa [withTopRealPart] using WithTop.coe_untop₀_of_ne_top hne

/-- On the effective domain, coercing the finite real part back to `WithTop ℝ` recovers the
original function value. -/
@[simp] theorem coe_withTopRealPart {X : Type u} {f : X → WithTop ℝ} {x : X}
    (hx : x ∈ dom f) :
    ((withTopRealPart f x : ℝ) : WithTop ℝ) = f x := by
  simpa [withTopRealPart] using WithTop.coe_untop₀_of_ne_top (ne_of_lt hx)

/-- On the effective domain of `f`, the `EReal` image of `f` is the
corresponding finite real value. -/
theorem withTopToEReal_eq_coe_withTopRealPart_of_mem_dom {X : Type u} {f : X → WithTop ℝ} {y : X}
    (hy : y ∈ dom f) :
    withTopToEReal (f y) = (withTopRealPart f y : EReal) := by
  change withTopToEReal (f y) = withTopToEReal (withTopRealPart f y : WithTop ℝ)
  exact (congrArg withTopToEReal (coe_withTopRealPart hy)).symm

/-- At a finite primal point, the `EReal` image of `f` is distinct from `⊤`. -/
theorem withTopToEReal_ne_top_of_mem_dom {X : Type u} {f : X → WithTop ℝ} {y : X}
    (hy : y ∈ dom f) :
    withTopToEReal (f y) ≠ ⊤ := by
  rw [withTopToEReal_eq_coe_withTopRealPart_of_mem_dom (f := f) hy]
  exact EReal.coe_ne_top _

/-- At a finite primal point, the `EReal` image of `f` is distinct from `⊥`. -/
theorem withTopToEReal_ne_bot_of_mem_dom {X : Type u} {f : X → WithTop ℝ} {y : X}
    (hy : y ∈ dom f) :
    withTopToEReal (f y) ≠ ⊥ := by
  rw [withTopToEReal_eq_coe_withTopRealPart_of_mem_dom (f := f) hy]
  exact EReal.coe_ne_bot _

/-- On the effective domain, a real upper bound on `withTopRealPart f x` is exactly an upper
bound on `f x` by the corresponding real point of `WithTop ℝ`. -/
theorem withTopRealPart_le_iff {X : Type u} {f : X → WithTop ℝ} {x : X}
    (hx : x ∈ dom f) {r : ℝ} :
    withTopRealPart f x ≤ r ↔ f x ≤ (r : WithTop ℝ) := by
  rw [← coe_withTopRealPart hx]
  constructor
  · intro h
    exact_mod_cast h
  · intro h
    exact_mod_cast h

/-- On the effective domain, a real lower bound by `withTopRealPart f x` is exactly a lower bound
by the corresponding real point of `WithTop ℝ`. -/
theorem le_withTopRealPart_iff {X : Type u} {f : X → WithTop ℝ} {x : X}
    (hx : x ∈ dom f) {r : ℝ} :
    r ≤ withTopRealPart f x ↔ (r : WithTop ℝ) ≤ f x := by
  rw [← coe_withTopRealPart hx]
  constructor
  · intro h
    exact_mod_cast h
  · intro h
    exact_mod_cast h

/-- The epigraph of an `ℝ ∪ {+∞}`-valued function constrained to a feasible set `Q`. -/
abbrev constrainedEpigraph {X : Type u} (Q : Set X) (f : X → WithTop ℝ) : Set (X × ℝ) :=
  {p | p.1 ∈ Q ∧ f p.1 ≤ p.2}

/-- The constrained real sublevel set of an `ℝ ∪ {+∞}`-valued function over a feasible set `Q`.
-/
abbrev constrainedSublevelSet {X : Type u}
    (Q : Set X) (f : X → WithTop ℝ) (β : ℝ) : Set X :=
  {x | x ∈ Q ∧ f x ≤ β}

/-- Membership in `constrainedSublevelSet Q f β` means belonging to `Q` and satisfying the
sublevel inequality `f x ≤ β`. -/
@[simp] theorem mem_constrainedSublevelSet_iff
    {X : Type u} {Q : Set X} {f : X → WithTop ℝ} {β : ℝ} {x : X} :
    x ∈ constrainedSublevelSet Q f β ↔ x ∈ Q ∧ f x ≤ β :=
  Iff.rfl

/-- At a real level `β`, the constrained sublevel set of `f` over its effective domain
equals the weak sublevel set at `β` of its finite real representative over the same domain. -/
theorem constrainedSublevelSet_dom_eq {X : Type u} (f : X → WithTop ℝ) (β : ℝ) :
    constrainedSublevelSet (dom f) f β = {x ∈ dom f | withTopRealPart f x ≤ β} := by
  ext x
  constructor
  · rintro ⟨hx, hxβ⟩
    exact ⟨hx, (withTopRealPart_le_iff hx).2 hxβ⟩
  · rintro ⟨hx, hxβ⟩
    exact ⟨hx, (withTopRealPart_le_iff hx).1 hxβ⟩

/-- If the finite real representative of `f` is convex on its effective domain, then the
constrained sublevel set of `f` over that domain is convex at every real level `β`. -/
theorem ConvexOn.convex_constrainedSublevelSet
    {X : Type u} [AddCommMonoid X] [Module ℝ X] {f : X → WithTop ℝ}
    (hf : ConvexOn ℝ (dom f) (withTopRealPart f)) (β : ℝ) :
    Convex ℝ (constrainedSublevelSet (dom f) f β) := by
  simpa [constrainedSublevelSet_dom_eq f β] using hf.convex_le β

/-- For a convex `ℝ ∪ {+∞}`-valued function, the finite real representative satisfies Jensen's
inequality between any two points in the effective domain, with weights `1 - t` and `t` for
`t ∈ [0, 1]`. -/
theorem ConvexOn.withTopRealPart_combo_le
    {X : Type u} [AddCommMonoid X] [Module ℝ X]
    {f : X → WithTop ℝ} (hf : ConvexOn ℝ (dom f) (withTopRealPart f))
    {x y : X} (hx : x ∈ dom f) (hy : y ∈ dom f)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    withTopRealPart f ((1 - t) • x + t • y) ≤
      (1 - t) * withTopRealPart f x + t * withTopRealPart f y :=
  hf.2 hx hy (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)

/-- Membership in the constrained epigraph means lying in `Q` and being above the function
value. -/
@[simp] theorem mem_constrainedEpigraph_iff
    {X : Type u} {Q : Set X} {f : X → WithTop ℝ} {p : X × ℝ} :
    p ∈ constrainedEpigraph Q f ↔ p.1 ∈ Q ∧ f p.1 ≤ p.2 :=
  Iff.rfl

/-- On a set where `f` is finite, the constrained epigraph of `f` is exactly the ordinary
epigraph of the finite real part `withTopRealPart f`. -/
theorem constrainedEpigraph_eq_epigraph_withTopRealPart
    {X : Type u} {Q : Set X} {f : X → WithTop ℝ}
    (hQ_dom : Q ⊆ dom f) :
    constrainedEpigraph Q f = {p : X × ℝ | p.1 ∈ Q ∧ withTopRealPart f p.1 ≤ p.2} := by
  ext p
  constructor
  · rintro ⟨hpQ, hp⟩
    exact ⟨hpQ, (withTopRealPart_le_iff (hQ_dom hpQ)).2 hp⟩
  · rintro ⟨hpQ, hp⟩
    exact ⟨hpQ, (withTopRealPart_le_iff (hQ_dom hpQ)).1 hp⟩

namespace WithTopConvexAnalysis

/-- The finite real part of a `WithTop ℝ`-valued function on a real module is convex on its
effective domain if and only if the domain is convex and the secant line through any two
points `x, y` of the domain bounds the finite real value from below at every forward affine
extrapolation point `y + β • (y - x)` with `0 ≤ β` that remains in the domain. -/
theorem convexOn_iff_affine_ray_inequality
    {X : Type u} [AddCommGroup X] [Module ℝ X]
    (f : X → WithTop ℝ) :
    ConvexOn ℝ (dom f) (withTopRealPart f) ↔
      Convex ℝ (dom f) ∧
      ∀ ⦃x y : X⦄, x ∈ dom f → y ∈ dom f →
        ∀ ⦃β : ℝ⦄, 0 ≤ β →
          y + β • (y - x) ∈ dom f →
            withTopRealPart f (y + β • (y - x)) ≥
              withTopRealPart f y + β * (withTopRealPart f y - withTopRealPart f x) := by
  constructor
  · intro hf
    refine ⟨hf.1, ?_⟩
    exact (_root_.convexOn_iff_affine_ray_inequality (dom f) (withTopRealPart f) hf.1).mp hf
  · rintro ⟨hdom, hray⟩
    exact (_root_.convexOn_iff_affine_ray_inequality (dom f) (withTopRealPart f) hdom).mpr hray

/-- The effective epigraph of an `ℝ ∪ {+∞}`-valued function. -/
abbrev effectiveEpigraph {X : Type u} (f : X → WithTop ℝ) : Set (X × ℝ) :=
  constrainedEpigraph (dom f) f

/-- Membership in `effectiveEpigraph f` means belonging to the effective domain and lying above
the original `WithTop ℝ`-valued function. -/
@[simp] theorem mem_effectiveEpigraph_iff
    {X : Type u} {f : X → WithTop ℝ} {p : X × ℝ} :
    p ∈ effectiveEpigraph f ↔ p.1 ∈ dom f ∧ f p.1 ≤ p.2 :=
  Iff.rfl

/-- The effective epigraph of `f` is exactly the ordinary epigraph of its finite real part over
`dom f`. -/
theorem effectiveEpigraph_eq_epigraph_withTopRealPart
    {X : Type u} (f : X → WithTop ℝ) :
    effectiveEpigraph f = {p : X × ℝ | p.1 ∈ dom f ∧ withTopRealPart f p.1 ≤ p.2} := by
  ext p
  constructor
  · rintro ⟨hp, hp₂⟩
    exact ⟨hp, (withTopRealPart_le_iff hp).2 hp₂⟩
  · rintro ⟨hp, hp₂⟩
    exact ⟨hp, (withTopRealPart_le_iff hp).1 hp₂⟩

/-- The finite real part of an `ℝ ∪ {+∞}`-valued function on a real module is convex on
its effective domain if and only if its effective epigraph is convex in `X × ℝ`. -/
theorem convexOn_iff_convex_effective_epigraph
    {X : Type u} [AddCommMonoid X] [Module ℝ X] (f : X → WithTop ℝ) :
    ConvexOn ℝ (dom f) (withTopRealPart f) ↔ Convex ℝ (effectiveEpigraph f) := by
  simpa [effectiveEpigraph_eq_epigraph_withTopRealPart] using
    (_root_.convexOn_iff_convex_epigraph :
      ConvexOn ℝ (dom f) (withTopRealPart f) ↔
        Convex ℝ {p : X × ℝ | p.1 ∈ dom f ∧ withTopRealPart f p.1 ≤ p.2})


/-- The epigraph of an extended-real-valued function `f : X → WithTop ℝ`, viewed as a subset of
`X × ℝ`. -/
def epigraph {X : Type*} (f : X → WithTop ℝ) : Set (X × ℝ) :=
  { p | f p.1 ≤ (p.2 : WithTop ℝ) }

/-- Convexity of an extended-real-valued function `f : X → WithTop ℝ`, defined as convexity of its
epigraph in `X × ℝ`. -/
def IsConvex {X : Type*} [AddCommGroup X] [Module ℝ X] (f : X → WithTop ℝ) : Prop :=
  Convex ℝ (WithTopConvexAnalysis.epigraph f)

/-- The real-height epigraph is the constrained epigraph over the entire space. -/
theorem epigraph_eq_constrainedEpigraph_univ {X : Type*} (f : X → WithTop ℝ) :
    epigraph f = constrainedEpigraph Set.univ f := by
  ext p
  simp [epigraph]

/-- The real-height epigraph is unchanged by restricting the inputs to the effective domain. -/
theorem epigraph_eq_effectiveEpigraph {X : Type*} (f : X → WithTop ℝ) :
    epigraph f = effectiveEpigraph f := by
  ext p
  change f p.1 ≤ (p.2 : WithTop ℝ) ↔ p.1 ∈ withTopEffectiveDomain f ∧ f p.1 ≤ (p.2 : WithTop ℝ)
  exact ⟨fun h => ⟨lt_of_le_of_lt h (WithTop.coe_lt_top p.2), h⟩, And.right⟩

/-- A function has a convex real-height epigraph exactly when its real part is convex on its
effective domain. -/
theorem isConvex_iff_convexOn {X : Type*} [AddCommGroup X] [Module ℝ X]
    (f : X → WithTop ℝ) :
    IsConvex f ↔ ConvexOn ℝ (withTopEffectiveDomain f) (withTopRealPart f) := by
  rw [IsConvex, epigraph_eq_effectiveEpigraph]
  exact (convexOn_iff_convex_effective_epigraph f).symm

end WithTopConvexAnalysis

/-- Restricting the feasible set from `Q` to a subset `Q₁` cuts the constrained epigraph by the
corresponding base cylinder. -/
theorem constrainedEpigraph_eq_prod_univ_inter_of_subset
    {X : Type u} {Q Q₁ : Set X} {f : X → WithTop ℝ} (hQ₁Q : Q₁ ⊆ Q) :
    constrainedEpigraph Q₁ f = (Q₁ ×ˢ (Set.univ : Set ℝ)) ∩ constrainedEpigraph Q f := by
  ext p
  constructor
  · rintro ⟨hpQ₁, hfp⟩
    refine ⟨?_, ?_⟩
    · simpa [Set.mem_prod] using And.intro hpQ₁ (Set.mem_univ p.2)
    · exact mem_constrainedEpigraph_iff.2 ⟨hQ₁Q hpQ₁, hfp⟩
  · rintro ⟨hpQ₁, hp⟩
    rw [Set.mem_prod] at hpQ₁
    exact mem_constrainedEpigraph_iff.2 ⟨hpQ₁.1, (mem_constrainedEpigraph_iff.1 hp).2⟩

/-- If the constrained epigraph of `f` over `Q` is closed and convex in `X × ℝ`, then its
restriction to a closed convex subset `Q₁ ⊆ Q` also has a closed convex epigraph. -/
theorem isClosed_convex_constrainedEpigraph_restrict
    {X : Type u} [TopologicalSpace X] [AddCommMonoid X] [Module ℝ X]
    {Q Q₁ : Set X} {f : X → WithTop ℝ}
    (hf_closed : IsClosed (constrainedEpigraph Q f))
    (hf_convex : Convex ℝ (constrainedEpigraph Q f))
    (hQ₁_subset : Q₁ ⊆ Q)
    (hQ₁_closed : IsClosed Q₁)
    (hQ₁_convex : Convex ℝ Q₁) :
    IsClosed (constrainedEpigraph Q₁ f) ∧ Convex ℝ (constrainedEpigraph Q₁ f) := by
  -- Rewrite the restricted epigraph as the original epigraph intersected with the base cylinder.
  have hEpigraph :
      constrainedEpigraph Q₁ f = (Q₁ ×ˢ (Set.univ : Set ℝ)) ∩ constrainedEpigraph Q f :=
    constrainedEpigraph_eq_prod_univ_inter_of_subset hQ₁_subset
  constructor
  · rw [hEpigraph]
    -- Closedness is inherited from the closed cylinder `Q₁ × ℝ` and the closed original epigraph.
    exact (hQ₁_closed.prod isClosed_univ).inter hf_closed
  · rw [hEpigraph]
    -- Convexity is inherited from the convex cylinder `Q₁ × ℝ` and the convex original epigraph.
    exact (hQ₁_convex.prod convex_univ).inter hf_convex

/-- Taking the real part of a function scaled by a finite scalar agrees pointwise with
scaling its real part. -/
theorem ClosedConvexOn.withTopRealPart_smul_of_mem_feasible
    {X : Type u} {f : X → WithTop ℝ} {β : ℝ} {x : X} :
    withTopRealPart (((β : WithTop ℝ) • f)) x = β * withTopRealPart f x := by
  -- `withTopRealPart` is defined via `untop₀`, and `untop₀_mul` records the exact interaction
  -- with multiplication by a finite scalar.
  rw [withTopRealPart]
  simp [Function.comp, Pi.smul_apply, smul_eq_mul, WithTop.untop₀_mul]

/-- The constrained epigraph of the pointwise supremum over the common feasible set is
the intersection of the two constrained epigraphs. -/
theorem constrainedEpigraph_sup_eq_inter
    {X : Type u} {Q₁ Q₂ : Set X} {f₁ f₂ : X → WithTop ℝ} :
    constrainedEpigraph (Q₁ ∩ Q₂) (f₁ ⊔ f₂) =
      constrainedEpigraph Q₁ f₁ ∩ constrainedEpigraph Q₂ f₂ := by
  ext p
  constructor
  · rintro ⟨hpQ, hpSup⟩
    refine ⟨?_, ?_⟩
    · exact ⟨hpQ.1, le_trans le_sup_left hpSup⟩
    · exact ⟨hpQ.2, le_trans le_sup_right hpSup⟩
  · rintro ⟨hp₁, hp₂⟩
    exact ⟨⟨hp₁.1, hp₂.1⟩, sup_le_iff.2 ⟨hp₁.2, hp₂.2⟩⟩

/-- Extend a function to `EReal` by embedding its values on `Q` and assigning `⊤` outside `Q`. -/
noncomputable abbrev constrainedERealExtension {X : Type u}
    (Q : Set X) (f : X → WithTop ℝ) : X → EReal :=
  fun x ↦ @ite EReal (x ∈ Q) (Classical.propDecidable (x ∈ Q)) (withTopToEReal (f x)) ⊤

/-- On the effective domain, the `EReal` image of the function value is the coercion of its
finite real part. -/
theorem coe_withTopRealPart_toEReal
    {X : Type u} {f : X → WithTop ℝ} {x : X} (hx : x ∈ dom f) :
    ((withTopRealPart f x : ℝ) : EReal) = withTopToEReal (f x) := by
  -- Read the finite `WithTop ℝ` value through `coe_withTopRealPart` and then coerce to `EReal`.
  exact congrArg withTopToEReal (coe_withTopRealPart hx)

/-- The global `EReal` extension never takes the value `⊥`. -/
theorem constrainedERealExtension_ne_bot
    {X : Type u} {Q : Set X} {f : X → WithTop ℝ} {x : X} :
    constrainedERealExtension Q f x ≠ ⊥ := by
  -- Both branches avoid `⊥`: the in-domain branch is an image of `WithTop ℝ`, and the
  -- off-domain branch is explicitly `⊤`.
  by_cases hx : x ∈ Q
  · rw [constrainedERealExtension, ite_eq_left hx]
    exact WithBot.coe_ne_bot
  · rw [constrainedERealExtension, ite_eq_right hx]
    simp

/-- The sublevel set of the global `EReal` extension at a real height is the corresponding
horizontal slice of the constrained epigraph. -/
theorem constrainedERealExtension_preimage_Iic_real
    {X : Type u} {Q : Set X} {f : X → WithTop ℝ} {r : ℝ} :
    {x | constrainedERealExtension Q f x ≤ (r : EReal)} =
      (fun x ↦ (x, r)) ⁻¹' constrainedEpigraph Q f := by
  -- Split on membership in `Q`; outside `Q` the extension is `⊤`, while on `Q` the comparison is
  -- exactly the original epigraph inequality at height `r`.
  ext x
  change constrainedERealExtension Q f x ≤ (r : EReal) ↔ x ∈ Q ∧ f x ≤ (r : WithTop ℝ)
  by_cases hx : x ∈ Q
  · rw [constrainedERealExtension, ite_eq_left hx]
    exact ⟨fun h ↦ ⟨hx, WithBot.coe_le_coe.mp h⟩, fun h ↦ WithBot.coe_le_coe.mpr h.2⟩
  · simp [constrainedERealExtension, hx]
