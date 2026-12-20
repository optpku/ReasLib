/-
Copyright (c) 2026 Wanli Ma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wanli Ma
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Data.EReal.Inv
public import Mathlib.Topology.Order.Real
public import Mathlib.Topology.Order.DenselyOrdered
public import Mathlib.Topology.Separation.Hausdorff
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
public import Mathlib.Algebra.Module.Defs
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap

public import ReasLib.Analysis.Convex.EffectiveDomain
public import ReasLib.Analysis.Convex.ProperFunction
public import Mathlib.Topology.Order.Lattice
public import Mathlib.Order.Filter.Finite
public import Mathlib.Order.ConditionallyCompleteLattice.Finset
public import Mathlib.Data.Fintype.Order
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import ReasLib.Analysis.Calculus.ERealDifferentiability
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic
public import Mathlib.Topology.Instances.EReal.Lemmas

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.Algebra.Monoid
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

/-!
# Directional derivatives of extended-real functions

Directional derivatives are right limits of difference quotients along a
ray. A finite derivative predicate also requires finite values at the base
point and on sufficiently short positive steps, and uses the right
derivative of the real representative. The module relates ray derivatives
to line and Fréchet derivatives at interior finite-domain points and gives
rules for affine precomposition and nonnegative scaling of directions.

For a finite nonempty family with finite directional derivatives at a
common interior finite-domain point, the derivative of the pointwise
maximum is the maximum of the derivatives of the functions that attain
it at the base point. In finite-dimensional real inner product spaces,
differentiable branches give a formula using their gradient pairings.
-/

@[expose] public section

universe u v

open scoped Topology RealInnerProductSpace Gradient
open InnerProductSpace (toDual)
open Filter

section

variable {E : Type u} [AddCommMonoid E] [Module ℝ E]

/-- A directional derivative of `f` at `x` in the direction `d` exists with value `ℓ` when the
directional difference quotients converge to `ℓ` as `α → 0⁺`. -/
def has_directional_derivative_at (f : E → EReal) (x d : E) (ℓ : EReal) : Prop :=
  Tendsto (fun α : ℝ ↦ (f (x + α • d) - f x) / (α : EReal)) (𝓝[>] (0 : ℝ)) (𝓝 ℓ)

/-- The directional derivative of an extended-real-valued function at `x` in the direction `d`
is the right-hand limit of the difference quotient `α ↦ (f (x + α • d) - f x) / α`. -/
noncomputable def directional_derivative (f : E → EReal) (x d : E) : EReal :=
  limUnder (𝓝[>] (0 : ℝ)) (fun α : ℝ ↦ (f (x + α • d) - f x) / (α : EReal))

/-- If the directional difference quotients converge to `ℓ` as `α → 0⁺`, then the directional
derivative is equal to `ℓ`. -/
theorem directional_derivative_eq_of_has_directional_derivative_at
    {f : E → EReal} {x d : E} {ℓ : EReal}
    (h : has_directional_derivative_at f x d ℓ) :
    directional_derivative f x d = ℓ := by
  simpa [directional_derivative] using h.limUnder_eq

/-- An extended-real-valued function has finite directional derivative `d` at `x` in
direction `p` when its value at `x` is finite, its values along the ray `x + α • p`
are finite for sufficiently small positive `α`, and the real part of the ray restriction
has derivative `d` at `0` within `Set.Ici 0`. This includes the constant ray in direction
`0`, whose derivative is `0`. -/
def HasDirectionalDerivAt (f : E → EReal) (x p : E) (d : ℝ) : Prop :=
  (f x ≠ ⊤ ∧ f x ≠ ⊥) ∧
    (∀ᶠ α : ℝ in 𝓝[>] (0 : ℝ), f (x + α • p) ≠ ⊤ ∧ f (x + α • p) ≠ ⊥) ∧
    HasDerivWithinAt (fun α ↦ extendedRealRealPart f (x + α • p)) d (Set.Ici (0 : ℝ)) 0

variable {f : E → EReal} {x p : E} {d : ℝ}

/-- A finite directional derivative requires that the function value at the base point
be neither `⊤` nor `⊥`. -/
theorem HasDirectionalDerivAt.mem_dom
    (h : HasDirectionalDerivAt f x p d) : f x ≠ ⊤ ∧ f x ≠ ⊥ := by
  exact h.1

/-- A finite directional derivative forces the ray to stay in the finite-value domain for
sufficiently small positive steps. -/
theorem HasDirectionalDerivAt.eventually_mem_dom
    (h : HasDirectionalDerivAt f x p d) :
    ∀ᶠ α : ℝ in 𝓝[>] (0 : ℝ), f (x + α • p) ≠ ⊤ ∧ f (x + α • p) ≠ ⊥ := by
  exact h.2.1

/-- The real part of the ray restriction has the given right derivative at zero. -/
theorem HasDirectionalDerivAt.hasDerivWithinAt
    (h : HasDirectionalDerivAt f x p d) :
    HasDerivWithinAt (fun α ↦ extendedRealRealPart f (x + α • p)) d (Set.Ici (0 : ℝ)) 0 := by
  exact h.2.2

/-- An extended-real-valued function is directionally differentiable at `x` along `p` if
it has some finite one-sided directional derivative there. -/
def DirectionallyDifferentiableAt (f : E → EReal) (x p : E) : Prop :=
  ∃ d : ℝ, HasDirectionalDerivAt f x p d

/-- Directional differentiability is equivalent to existence of a finite directional
derivative at the same point and direction. -/
theorem directionallyDifferentiableAt_iff_exists_hasDirectionalDerivAt
    {f : E → EReal} {x p : E} :
    DirectionallyDifferentiableAt f x p ↔ ∃ d : ℝ, HasDirectionalDerivAt f x p d :=
  Iff.rfl

/-- The finite directional derivative at a fixed point and direction is unique when it exists. -/
theorem HasDirectionalDerivAt.unique
    {d₁ d₂ : ℝ}
    (h₁ : HasDirectionalDerivAt f x p d₁) (h₂ : HasDirectionalDerivAt f x p d₂) :
    d₁ = d₂ := by
  exact UniqueDiffWithinAt.eq_deriv (Set.Ici (0 : ℝ)) (uniqueDiffWithinAt_Ici 0)
    h₁.hasDerivWithinAt h₂.hasDerivWithinAt

/-- The zero direction is the constant ray, so every finite base point has directional derivative
`0` along `0`. -/
theorem HasDirectionalDerivAt.zero
    {x : E} (hx : f x ≠ ⊤ ∧ f x ≠ ⊥) :
    HasDirectionalDerivAt f x 0 0 := by
  refine ⟨hx, ?_, ?_⟩
  · exact .of_forall fun α ↦ by simpa only [smul_zero, add_zero] using hx
  · simpa only [smul_zero, add_zero] using
      (hasDerivWithinAt_const (c := extendedRealRealPart f x) (s := Set.Ici (0 : ℝ))
        (x := (0 : ℝ)))

end

namespace ERealFunction

variable {H : Type u} [AddCommGroup H] [Module ℝ H]

/-- A `]-∞,+∞]`-valued function `f` has directional derivative `ξ` at `x` in the direction `y`
when `f x` is finite and the difference quotient `(f (x + α • y) - f x) / α` tends to `ξ`
as `α ↓ 0`. -/
def HasDirectionalDerivativeAt
    (f : H → Set.Ioi (⊥ : EReal)) (x y : H) (ξ : EReal) : Prop :=
  x ∈ effectiveDomain f ∧ _root_.has_directional_derivative_at f.asEReal x y ξ

/-- The right derivative of an `]-∞,+∞]`-valued function on `ℝ` is the directional derivative in
the direction `1`. -/
abbrev HasRightDerivativeAt
    (f : ℝ → Set.Ioi (⊥ : EReal)) (x : ℝ) (ξ : EReal) : Prop :=
  HasDirectionalDerivativeAt f x 1 ξ

/-- The left derivative of an `]-∞,+∞]`-valued function on `ℝ` is the negative of the directional
derivative in the direction `-1`. At a finite base point it is the left-hand limit of the usual
difference quotient. -/
abbrev HasLeftDerivativeAt
    (f : ℝ → Set.Ioi (⊥ : EReal)) (x : ℝ) (ξ : EReal) : Prop :=
  HasDirectionalDerivativeAt f x (-1) (-ξ)

end ERealFunction

section

variable {V : Type u} {E : Type v}
variable [NormedAddCommGroup V] [NormedSpace ℝ V]
variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Affine precomposition transports a directional derivative through the linear part of the
map. -/
lemma directional_derivative_precompose_affineMap
    (f : E → EReal) (φ : V →ᵃ[ℝ] E) (x d : V) :
    directional_derivative (fun y ↦ f (φ y)) x d =
      directional_derivative f (φ x) (φ.linear d) := by
  -- Normalize the difference quotient pointwise before taking the common right limit.
  unfold directional_derivative
  congr with α
  have hmap : φ (x + α • d) = φ x + α • φ.linear d := by
    rw [show x + α • d = (α • d) +ᵥ x by simp [vadd_eq_add, add_comm]]
    simpa [vadd_eq_add, add_comm] using φ.map_vadd x (α • d)
  simp [hmap]

end

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- At an interior point of the finite domain, a real right derivative of the line restriction
gives the extended-real directional derivative in the same direction. -/
lemma hasDirectionalDerivativeAtOfHasDerivWithinAtIoi
    (f : E → EReal) (x d : E) (hx : x ∈ interior (finite_domain f))
    {ℓ : ℝ}
    (hd : HasDerivWithinAt (fun t : ℝ ↦ (f (x + t • d)).toReal) ℓ (Set.Ioi 0) 0) :
    has_directional_derivative_at f x d (ℓ : EReal) := by
  rw [has_directional_derivative_at]
  have hxfd : x ∈ finite_domain f := interior_subset hx
  have hdom : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), x + t • d ∈ finite_domain f := by
    -- Stay inside the finite domain along short positive steps from `x`.
    have hcont : Tendsto (fun t : ℝ ↦ x + t • d) (𝓝 (0 : ℝ)) (𝓝 x) := by
      simpa using
        tendsto_const_nhds.add
          (((tendsto_id : Tendsto (fun t : ℝ ↦ t) (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ))).smul_const d))
    have hinterior :
        ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), x + t • d ∈ interior (finite_domain f) := by
      exact (hcont.eventually <| isOpen_interior.mem_nhds hx).filter_mono nhdsWithin_le_nhds
    exact hinterior.mono fun t ht ↦ interior_subset ht
  have hslope :
      Tendsto
        (fun t : ℝ ↦ ((((f (x + t • d)).toReal - (f x).toReal) / t : ℝ) : EReal))
        (𝓝[>] (0 : ℝ))
        (𝓝 ((ℓ : ℝ) : EReal)) :=
    EReal.tendsto_coe.2 <| by
      have hslopeReal :
          Tendsto (slope (fun t : ℝ ↦ (f (x + t • d)).toReal) 0) (𝓝[>] (0 : ℝ)) (𝓝 ℓ) :=
        (hasDerivWithinAt_iff_tendsto_slope' (x := (0 : ℝ)) (s := Set.Ioi 0) (by simp)).1 hd
      refine hslopeReal.congr' ?_
      have hnonzero : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), t ≠ 0 := by
        refine (eventually_mem_nhdsWithin : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), t ∈ Set.Ioi (0 : ℝ)).mono ?_
        intro t ht
        exact ne_of_gt ht
      filter_upwards
        [hnonzero] with t ht
      simp [slope_def_field]
  refine hslope.congr' ?_
  filter_upwards [hdom] with t ht
  have hxt : ((f (x + t • d)).toReal : EReal) = f (x + t • d) := by
    exact EReal.coe_toReal (mem_effective_domain.mp ht.1).ne ht.2
  have hx0 : ((f x).toReal : EReal) = f x := by
    exact EReal.coe_toReal (mem_effective_domain.mp hxfd.1).ne hxfd.2
  simp [hxt, hx0, EReal.coe_sub, EReal.coe_div]


variable {f : E → EReal} {x : E}

/-- At an interior point of the finite domain, a line derivative of the real-valued restriction
is an extended-real directional derivative with the same value. -/
theorem has_directional_derivative_at_of_mem_interior_of_hasLineDerivAt
    (hx : x ∈ interior (finite_domain f))
    {d : E} {ℓ : ℝ}
    (hd : HasLineDerivAt ℝ (fun y ↦ (f y).toReal) ℓ x d) :
    has_directional_derivative_at f x d (ℓ : EReal) := by
  rw [has_directional_derivative_at]
  have hxfd : x ∈ finite_domain f := interior_subset hx
  have hdom : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), x + t • d ∈ finite_domain f := by
    have hcont : Tendsto (fun t : ℝ ↦ x + t • d) (𝓝 (0 : ℝ)) (𝓝 x) := by
      simpa using
        tendsto_const_nhds.add
          (((tendsto_id : Tendsto (fun t : ℝ ↦ t) (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ))).smul_const d))
    have hinterior :
        ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), x + t • d ∈ interior (finite_domain f) := by
      exact (hcont.eventually <| isOpen_interior.mem_nhds hx).filter_mono nhdsWithin_le_nhds
    exact hinterior.mono fun t ht ↦ interior_subset ht
  let fReal : E → ℝ := fun y ↦ (f y).toReal
  have hslope :
      Tendsto
        (fun t : ℝ ↦ (((fReal (x + t • d) - fReal x) / t : ℝ) : EReal))
        (𝓝[>] (0 : ℝ))
        (𝓝 ((ℓ : ℝ) : EReal)) :=
    EReal.tendsto_coe.2 <| by
      simpa [fReal, div_eq_mul_inv, smul_eq_mul, mul_comm, mul_left_comm, mul_assoc] using
        hd.tendsto_slope_zero_right
  refine hslope.congr' ?_
  filter_upwards [hdom] with t ht
  have hxt : ((f (x + t • d)).toReal : EReal) = f (x + t • d) := by
    exact EReal.coe_toReal (mem_effective_domain.mp ht.1).ne ht.2
  have hx0 : ((f x).toReal : EReal) = f x := by
    exact EReal.coe_toReal (mem_effective_domain.mp hxfd.1).ne hxfd.2
  simp [fReal, hxt, hx0, EReal.coe_sub, EReal.coe_div]

/-- At an interior point of the finite domain, the extended-real directional derivative equals
the evaluation of the Fréchet derivative of the real-valued restriction in that direction. -/
theorem directional_derivative_eq_of_mem_interior_of_hasFDerivAt
    {g : StrongDual ℝ E}
    (hx : x ∈ interior (finite_domain f))
    (hg : HasFDerivAt (fun y ↦ (f y).toReal) g x) (d : E) :
    directional_derivative f x d = (g d : EReal) := by
  have hline : HasLineDerivAt ℝ (fun y ↦ (f y).toReal) (g d) x d := by
    simpa using hg.hasLineDerivAt d
  exact directional_derivative_eq_of_has_directional_derivative_at
    (has_directional_derivative_at_of_mem_interior_of_hasLineDerivAt hx hline)


variable (f : E → EReal) (x : E)

/-- At an interior point of the finite domain, sufficiently short positive steps in any direction
remain in the finite domain. -/
lemma eventuallyMemFiniteDomainAlong
    (hx : x ∈ interior (finite_domain f)) (d : E) :
    ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), x + t • d ∈ finite_domain f := by
  have hcont : Tendsto (fun t : ℝ ↦ x + t • d) (𝓝 (0 : ℝ)) (𝓝 x) := by
    simpa using
      tendsto_const_nhds.add
        (((tendsto_id : Tendsto (fun t : ℝ ↦ t) (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ))).smul_const d))
  have hinterior :
      ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), x + t • d ∈ interior (finite_domain f) := by
    exact (hcont.eventually <| isOpen_interior.mem_nhds hx).filter_mono nhdsWithin_le_nhds
  -- Shrink the eventual statement from the interior to the finite domain itself.
  exact hinterior.mono fun t ht ↦ interior_subset ht

/-- At an interior point of the finite domain, a finite directional derivative is also the
right-hand limit of the real-valued difference quotients. -/
lemma tendstoRealDirectionalQuotientOfHasDirectionalDerivativeAt
    (hx : x ∈ interior (finite_domain f)) {d : E} {ℓ : ℝ}
    (h : has_directional_derivative_at f x d (ℓ : EReal)) :
    Tendsto (fun α : ℝ ↦ ((f (x + α • d)).toReal - (f x).toReal) / α)
      (𝓝[>] (0 : ℝ)) (𝓝 ℓ) := by
  have hxfd : x ∈ finite_domain f := interior_subset hx
  have hcoerced :
      Tendsto
        (fun α : ℝ ↦ ((((f (x + α • d)).toReal - (f x).toReal) / α : ℝ) : EReal))
        (𝓝[>] (0 : ℝ))
        (𝓝 (ℓ : EReal)) := by
    -- Near `0`, both endpoint values are finite, so the `EReal` quotient is the coerced real one.
    refine h.congr' ?_
    filter_upwards [eventuallyMemFiniteDomainAlong (f := f) (x := x) hx d] with α hα
    have hxt : ((f (x + α • d)).toReal : EReal) = f (x + α • d) := by
      exact EReal.coe_toReal (mem_effective_domain.mp hα.1).ne hα.2
    have hx0 : ((f x).toReal : EReal) = f x := by
      exact EReal.coe_toReal (mem_effective_domain.mp hxfd.1).ne hxfd.2
    simp [hxt, hx0, EReal.coe_sub, EReal.coe_div]
  exact (EReal.tendsto_coe.1 hcoerced)

/-- At an interior point of the finite domain, nonnegative scalar multiplication of a direction
scales a finite directional derivative by the same scalar. -/
lemma hasDirectionalDerivativeAtNonnegSmul
    (hx : x ∈ interior (finite_domain f)) {d : E} {a ℓ : ℝ}
    (ha : 0 ≤ a) (h : has_directional_derivative_at f x d (ℓ : EReal)) :
    has_directional_derivative_at f x (a • d) ((a * ℓ : ℝ) : EReal) := by
  rw [has_directional_derivative_at]
  by_cases hzero : a = 0
  · -- Route correction: the zero-scalar branch is handled directly from the constant quotient.
    rw [hzero, zero_smul, zero_mul]
    have hxfd : x ∈ finite_domain f := interior_subset hx
    have hx0 : f x = ((f x).toReal : EReal) := by
      symm
      exact EReal.coe_toReal (mem_effective_domain.mp hxfd.1).ne hxfd.2
    have hsub : f x - f x = (0 : EReal) := by
      rw [hx0]
      simp
    have hconst :
        (fun α : ℝ ↦ (f (x + α • (0 : E)) - f x) / (α : EReal)) = fun _ ↦ (0 : EReal) := by
      funext α
      simp [hsub]
    rw [hconst]
    exact tendsto_const_nhds
  · have ha_ne : 0 ≠ a := by simpa [eq_comm] using hzero
    have ha_pos : 0 < a := lt_of_le_of_ne ha ha_ne
    let q : ℝ → ℝ := fun β ↦ ((f (x + β • d)).toReal - (f x).toReal) / β
    have hq : Tendsto q (𝓝[>] (0 : ℝ)) (𝓝 ℓ) :=
      tendstoRealDirectionalQuotientOfHasDirectionalDerivativeAt (f := f) (x := x) hx h
    have hmap :
        Tendsto (fun α : ℝ ↦ α * a) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
      simpa using Filter.TendstoNhdsWithinIoi.mul_const (b := a) (c := (0 : ℝ))
        (f := fun α : ℝ ↦ α) (l := 𝓝[>] (0 : ℝ)) ha_pos tendsto_id
    have hpos : ∀ᶠ α : ℝ in 𝓝[>] (0 : ℝ), 0 < α := by
      simpa [Set.mem_Ioi] using
        (eventually_mem_nhdsWithin : ∀ᶠ α : ℝ in 𝓝[>] (0 : ℝ), α ∈ Set.Ioi (0 : ℝ))
    have hrewriteReal :
        ∀ᶠ α : ℝ in 𝓝[>] (0 : ℝ),
          ((f (x + α • (a • d))).toReal - (f x).toReal) / α = a * q (α * a) := by
      filter_upwards [hpos] with α hα
      have hαne : α ≠ 0 := ne_of_gt hα
      have ha_ne : a ≠ 0 := ne_of_gt ha_pos
      dsimp [q]
      rw [smul_smul, mul_comm]
      field_simp [hαne, ha_ne]
    have hreal :
        Tendsto (fun α : ℝ ↦ ((f (x + α • (a • d))).toReal - (f x).toReal) / α)
          (𝓝[>] (0 : ℝ))
          (𝓝 (a * ℓ)) := by
      -- Reparameterize the original real quotient by `α ↦ α * a`.
      exact ((tendsto_const_nhds.mul (hq.comp hmap))).congr' <|
        hrewriteReal.mono fun α hα ↦ hα.symm
    have hxfd : x ∈ finite_domain f := interior_subset hx
    have hcoerced :
        Tendsto
          (fun α : ℝ ↦
            ((((f (x + α • (a • d))).toReal - (f x).toReal) / α : ℝ) : EReal))
          (𝓝[>] (0 : ℝ))
          (𝓝 ((a * ℓ : ℝ) : EReal)) :=
      EReal.tendsto_coe.2 hreal
    have hdom :
        ∀ᶠ α : ℝ in 𝓝[>] (0 : ℝ), x + α • (a • d) ∈ finite_domain f :=
      eventuallyMemFiniteDomainAlong (f := f) (x := x) hx (a • d)
    -- Near `0`, the `EReal` quotient in direction `a • d` is the coerced real quotient above.
    exact hcoerced.congr' <| by
      filter_upwards [hdom] with α hα
      have hxt : ((f (x + α • (a • d))).toReal : EReal) = f (x + α • (a • d)) := by
        exact EReal.coe_toReal (mem_effective_domain.mp hα.1).ne hα.2
      have hx0 : ((f x).toReal : EReal) = f x := by
        exact EReal.coe_toReal (mem_effective_domain.mp hxfd.1).ne hxfd.2
      simp [hxt, hx0, EReal.coe_sub, EReal.coe_div]

end

section

variable {E : Type u} {ι : Type v}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [Finite ι] [Nonempty ι]

/-- A function with a finite directional derivative at an interior finite-domain point is
right-continuous along the corresponding ray. -/
lemma branch_tendsto_right_of_has_directional_derivative_at
    {g : E → EReal} {x d : E}
    (hx : x ∈ interior (finite_domain g))
    (hdir : ∃ ℓ : ℝ, has_directional_derivative_at g x d (ℓ : EReal)) :
    Tendsto (fun t : ℝ ↦ g (x + t • d)) (𝓝[>] (0 : ℝ)) (𝓝 (g x)) := by
  rcases hdir with ⟨ℓ, hℓ⟩
  have hxfd : x ∈ finite_domain g := interior_subset hx
  have hdom : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), x + t • d ∈ finite_domain g := by
    -- Small positive steps stay inside the finite domain because `x` is an interior point.
    have hcont : Tendsto (fun t : ℝ ↦ x + t • d) (𝓝 (0 : ℝ)) (𝓝 x) := by
      simpa using
        tendsto_const_nhds.add
          (((tendsto_id : Tendsto (fun t : ℝ ↦ t) (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ))).smul_const d))
    have hinterior :
        ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), x + t • d ∈ interior (finite_domain g) := by
      exact (hcont.eventually <| isOpen_interior.mem_nhds hx).filter_mono nhdsWithin_le_nhds
    exact hinterior.mono fun t ht ↦ interior_subset ht
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 < t := by
    simpa using! (self_mem_nhdsWithin : Set.Ioi (0 : ℝ) ∈ 𝓝[>] (0 : ℝ))
  have hcoe :
      Tendsto (fun t : ℝ ↦ (t : EReal)) (𝓝[>] (0 : ℝ)) (𝓝 (0 : EReal)) := by
    exact (continuous_coe_real_ereal.continuousAt.tendsto).mono_left nhdsWithin_le_nhds
  have hmul :
      Tendsto
        (fun t : ℝ ↦ (t : EReal) * ((g (x + t • d) - g x) / (t : EReal)))
        (𝓝[>] (0 : ℝ))
        (𝓝 ((0 : EReal) * (ℓ : EReal))) := by
    -- Multiplying the quotient by `t` recovers the numerator in the limit.
    have hpair :
        Tendsto
          (fun t : ℝ ↦ ((t : EReal), (g (x + t • d) - g x) / (t : EReal)))
          (𝓝[>] (0 : ℝ))
          (𝓝 ((0 : EReal), (ℓ : EReal))) :=
      Filter.Tendsto.prodMk_nhds hcoe hℓ
    exact
      (EReal.continuousAt_mul (by simp) (by simp) (by simp) (by simp)).tendsto.comp hpair
  have hsum :
      Tendsto
        (fun t : ℝ ↦ (t : EReal) * ((g (x + t • d) - g x) / (t : EReal)) + g x)
        (𝓝[>] (0 : ℝ))
        (𝓝 (((0 : EReal) * (ℓ : EReal)) + g x)) := by
    -- Adding back the base-point value gives the branch value itself.
    have hpair :
        Tendsto
          (fun t : ℝ ↦
            ((t : EReal) * ((g (x + t • d) - g x) / (t : EReal)), g x))
          (𝓝[>] (0 : ℝ))
          (𝓝 (((0 : EReal) * (ℓ : EReal)), g x)) :=
      Filter.Tendsto.prodMk_nhds hmul tendsto_const_nhds
    exact (EReal.continuousAt_add (by simp) (by simp)).tendsto.comp hpair
  have hsum' :
      Tendsto
        (fun t : ℝ ↦ (t : EReal) * ((g (x + t • d) - g x) / (t : EReal)) + g x)
        (𝓝[>] (0 : ℝ))
        (𝓝 (g x)) := by
    simpa using hsum
  refine hsum'.congr' ?_
  filter_upwards [hdom, hpos] with t ht htp
  have hx0 : ((g x).toReal : EReal) = g x := by
    exact EReal.coe_toReal (mem_effective_domain.mp hxfd.1).ne hxfd.2
  have hxt : ((g (x + t • d)).toReal : EReal) = g (x + t • d) := by
    exact EReal.coe_toReal (mem_effective_domain.mp ht.1).ne ht.2
  have ht0 : (t : EReal) ≠ 0 := by
    exact_mod_cast ne_of_gt htp
  calc
    (t : EReal) * ((g (x + t • d) - g x) / (t : EReal)) + g x
        = (g (x + t • d) - g x) + g x := by
            rw [EReal.mul_div_cancel (by simp) (by simp) ht0]
    _ = (((g (x + t • d)).toReal : EReal) - ((g x).toReal : EReal)) + ((g x).toReal : EReal) := by
          simp [hxt, hx0]
    _ = ((g (x + t • d)).toReal : EReal) := by
          simpa using
            (EReal.sub_add_cancel :
              ((g (x + t • d)).toReal : EReal) - (g x).toReal + (g x).toReal =
                ((g (x + t • d)).toReal : EReal))
    _ = g (x + t • d) := hxt

omit [Nonempty ι] in
/-- An inactive branch stays strictly below a chosen active branch for sufficiently small
positive steps. -/
private lemma eventually_inactive_lt_active_branch
    (f : ι → E → EReal) (x d : E)
    (hx : x ∈ ⋂ i : ι, interior (finite_domain (f i)))
    (hdir : ∀ i : ι, ∃ ℓ : ℝ, has_directional_derivative_at (f i) x d (ℓ : EReal))
    (i j : ι) (hi : f i x = ⨆ k : ι, f k x) (hj : f j x ≠ ⨆ k : ι, f k x) :
    ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), f j (x + t • d) < f i (x + t • d) := by
  have hle : f j x ≤ f i x := by
    rw [hi]
    exact Finite.le_ciSup_of_le j le_rfl
  have hne : f j x ≠ f i x := by
    simpa [hi] using hj
  have hjlt : f j x < f i x := lt_of_le_of_ne hle hne
  obtain ⟨c, hcj, hci⟩ := EReal.exists_between_coe_real hjlt
  have hleft :
      ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), f j (x + t • d) < (c : EReal) := by
    -- The inactive branch stays below an intermediate real level near `x`.
    exact
      (branch_tendsto_right_of_has_directional_derivative_at
        ((Set.mem_iInter.mp hx) j) (hdir j)).eventually (Iio_mem_nhds hcj)
  have hright :
      ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), (c : EReal) < f i (x + t • d) := by
    -- The active branch stays above the same intermediate level near `x`.
    exact
      (branch_tendsto_right_of_has_directional_derivative_at
        ((Set.mem_iInter.mp hx) i) (hdir i)).eventually (Ioi_mem_nhds hci)
  filter_upwards [hleft, hright] with t ht_left ht_right
  exact lt_trans ht_left ht_right

/-- For a positive step, the quotient of the active-branch supremum is the supremum of the
active branch quotients. -/
private lemma active_iSup_quotient_eq_iSup_quotients
    (f : ι → E → EReal) (x d : E) {t : ℝ} (ht : 0 < t) :
    (((iSup fun i : {i : ι // f i x = ⨆ j : ι, f j x} ↦ f i.1 (x + t • d)) -
          (⨆ j : ι, f j x)) / (t : EReal))
      =
      iSup
        (fun i : {i : ι // f i x = ⨆ j : ι, f j x} ↦
          (f i.1 (x + t • d) - f i.1 x) / (t : EReal)) := by
  classical
  let A : Type v := {i : ι // f i x = ⨆ j : ι, f j x}
  obtain ⟨i0, hi0⟩ : ∃ i : ι, f i x = ⨆ j : ι, f j x := exists_eq_ciSup_of_finite
  have ht_nonneg : (0 : EReal) ≤ (t : EReal) := le_of_lt <| by exact_mod_cast ht
  refine le_antisymm ?_ ?_
  · -- An active branch attains the active supremum because the active index set is finite.
    obtain ⟨k, hk⟩ :
        ∃ k : A, f k.1 (x + t • d) = iSup fun j : A ↦ f j.1 (x + t • d) :=
      @exists_eq_ciSup_of_finite A EReal _ ⟨⟨i0, hi0⟩⟩ _ _
    calc
      (((iSup fun j : A ↦ f j.1 (x + t • d)) - (⨆ j : ι, f j x)) / (t : EReal))
          = (f k.1 (x + t • d) - f k.1 x) / (t : EReal) := by
              rw [← hk, k.property]
      _ ≤ iSup
            (fun i : A ↦ (f i.1 (x + t • d) - f i.1 x) / (t : EReal)) :=
        Finite.le_ciSup_of_le k le_rfl
  · -- Each active quotient is bounded by the quotient of the active supremum.
    refine iSup_le fun i : A ↦ ?_
    have hle :
        f i.1 (x + t • d) ≤ iSup (fun j : A ↦ f j.1 (x + t • d)) :=
      Finite.le_ciSup_of_le i le_rfl
    have hsub :
        f i.1 (x + t • d) - f i.1 x ≤
          iSup (fun j : A ↦ f j.1 (x + t • d)) - (⨆ j : ι, f j x) := by
      simpa [A, i.property] using (EReal.sub_le_sub hle le_rfl)
    exact EReal.div_le_div_right_of_nonneg ht_nonneg hsub

/-- Near a common interior finite-domain point with finite directional derivatives, the
pointwise supremum agrees along the ray with the supremum over the active branches. -/
lemma eventually_iSup_eq_iSup_active_branches
    (f : ι → E → EReal) (x d : E)
    (hx : x ∈ ⋂ i : ι, interior (finite_domain (f i)))
    (hdir : ∀ i : ι, ∃ ℓ : ℝ, has_directional_derivative_at (f i) x d (ℓ : EReal)) :
    ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      (⨆ i : ι, f i (x + t • d)) =
        iSup (fun i : {i : ι // f i x = ⨆ j : ι, f j x} ↦ f i.1 (x + t • d)) := by
  classical
  let supx : EReal := ⨆ j : ι, f j x
  let A : Type v := {i : ι // f i x = supx}
  let activeSup : ℝ → EReal := fun t ↦ iSup fun i : A ↦ f i.1 (x + t • d)
  obtain ⟨i0, hi0⟩ : ∃ i : ι, f i x = supx := by
    simpa [supx] using (exists_eq_ciSup_of_finite : ∃ i : ι, f i x = ⨆ j : ι, f j x)
  have hbranch :
      ∀ j : ι, ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), f j (x + t • d) ≤ activeSup t := by
    intro j
    by_cases hj : f j x = supx
    · -- Active branches are always bounded by the active supremum.
      exact Filter.Eventually.of_forall fun t ↦
        Finite.le_ciSup_of_le (⟨j, hj⟩ : A) le_rfl
    · -- Inactive branches fall below the fixed active branch `i0` near `x`.
      exact
        (eventually_inactive_lt_active_branch f x d hx hdir i0 j hi0
          (by simpa [supx] using hj)).mono
          fun t ht ↦
            le_trans (le_of_lt ht) (Finite.le_ciSup_of_le (⟨i0, hi0⟩ : A) le_rfl)
  have hall :
      ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), ∀ j : ι, f j (x + t • d) ≤ activeSup t :=
    Filter.eventually_all.mpr hbranch
  refine hall.mono ?_
  intro t ht
  refine le_antisymm ?_ ?_
  · -- Every branch lies below the active supremum, so the full finite supremum does as well.
    exact iSup_le ht
  · -- Each active branch is one of the full family branches.
    simpa [activeSup, A] using
      (iSup_le fun i : A ↦ (Finite.le_ciSup_of_le i.1 le_rfl :
        f i.1 (x + t • d) ≤ ⨆ j : ι, f j (x + t • d)))

/-- For a finite nonempty family with finite directional derivatives at a common interior
finite-domain point, the directional derivative of the pointwise supremum is the supremum
of the directional derivatives over the active indices. -/
theorem directional_derivative_iSup_eq_iSup_active_indices
    (f : ι → E → EReal) (x d : E)
    (hx : x ∈ ⋂ i : ι, interior (finite_domain (f i)))
    (hdir : ∀ i : ι, ∃ ℓ : ℝ, has_directional_derivative_at (f i) x d (ℓ : EReal)) :
    directional_derivative (fun y ↦ ⨆ i : ι, f i y) x d =
      iSup
        (fun i : {i : ι // f i x = ⨆ j : ι, f j x} ↦
          directional_derivative (f i) x d) := by
  classical
  let supx : EReal := ⨆ j : ι, f j x
  let A : Type v := {i : ι // f i x = supx}
  let s : Finset A := (Set.toFinite (Set.univ : Set A)).toFinset
  have hactiveTendsto :
      Tendsto
        (fun t : ℝ ↦
          s.sup
            (fun i : A ↦ (f i.1 (x + t • d) - f i.1 x) / (t : EReal)))
        (𝓝[>] (0 : ℝ))
        (𝓝 (s.sup fun i : A ↦ directional_derivative (f i.1) x d)) := by
    -- The active branch quotients converge branchwise to their directional derivatives.
    refine Tendsto.finset_sup_nhds_apply ?_
    intro i hi
    rcases hdir i.1 with ⟨ℓ, hℓ⟩
    simpa [directional_derivative_eq_of_has_directional_derivative_at hℓ] using! hℓ
  have hactiveTendsto' :
      Tendsto
        (fun t : ℝ ↦
          iSup
            (fun i : A ↦
              (f i.1 (x + t • d) - f i.1 x) / (t : EReal)))
        (𝓝[>] (0 : ℝ))
        (𝓝 (iSup fun i : A ↦ directional_derivative (f i.1) x d)) := by
    simpa [s, Finset.sup_eq_iSup] using hactiveTendsto
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 < t := by
    simpa using! (self_mem_nhdsWithin : Set.Ioi (0 : ℝ) ∈ 𝓝[>] (0 : ℝ))
  have hiSupEq :
      ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
        (⨆ i : ι, f i (x + t • d)) = iSup (fun i : A ↦ f i.1 (x + t • d)) := by
    simpa [A, supx] using eventually_iSup_eq_iSup_active_branches f x d hx hdir
  have hquotEq :
      ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
        (((⨆ i : ι, f i (x + t • d)) - (⨆ j : ι, f j x)) / (t : EReal))
          =
        iSup
          (fun i : A ↦
            (f i.1 (x + t • d) - f i.1 x) / (t : EReal)) := by
    -- Rewrite the full quotient to the active quotient on a small right-neighborhood.
    filter_upwards [hiSupEq, hpos] with t ht_sup ht_pos
    rw [ht_sup]
    simpa [A, supx] using active_iSup_quotient_eq_iSup_quotients f x d ht_pos
  have hhas :
      has_directional_derivative_at (fun y ↦ ⨆ i : ι, f i y) x d
        (iSup fun i : A ↦ directional_derivative (f i.1) x d) := by
    -- The previous eventual equality transfers the active finite-sup limit to the full quotient.
    rw [has_directional_derivative_at]
    have hquotEq' :
        (fun t : ℝ ↦
          iSup
            (fun i : A ↦
              (f i.1 (x + t • d) - f i.1 x) / (t : EReal))) =ᶠ[𝓝[>] (0 : ℝ)]
          (fun t : ℝ ↦ (((⨆ i : ι, f i (x + t • d)) - (⨆ j : ι, f j x)) / (t : EReal))) := by
      exact hquotEq.mono fun t ht ↦ ht.symm
    simpa [supx] using Tendsto.congr' hquotEq' hactiveTendsto'
  -- The directional derivative is the limit identified by the active family.
  simpa [A, supx] using directional_derivative_eq_of_has_directional_derivative_at hhas

end

section

variable {E : Type u} {ι : Type v}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable [Finite ι] [Nonempty ι]

/-- If each member of a finite family of extended-real-valued functions is differentiable at a
point, the directional derivative of their pointwise supremum is the supremum of the active
members' gradient pairings with the direction. -/
theorem directional_derivative_pointwise_max_eq_sup'_active_gradient_pairings
    (f : ι → E → EReal) (x d : E) (hdiff : ∀ i : ι, is_differentiable_at (f i) x) :
    directional_derivative (fun y ↦ ⨆ i : ι, f i y) x d =
      iSup fun i : {i : ι // f i x = iSup fun j : ι ↦ f j x} ↦
        ((⟪∇ (fun y ↦ (f i y).toReal) x, d⟫ : ℝ) : EReal) := by
  have hxfinite : ∀ i : ι, x ∈ interior (finite_domain (f i)) := fun i ↦ (hdiff i).1
  have hderiv :
      ∀ i : ι,
        HasFDerivAt (fun y ↦ (f i y).toReal)
          (toDual ℝ E (∇ (fun y ↦ (f i y).toReal) x)) x := by
    intro i
    exact (hdiff i).2.hasGradientAt.hasFDerivAt
  have hdir : ∀ i : ι, ∃ ℓ : ℝ, has_directional_derivative_at (f i) x d (ℓ : EReal) := by
    intro i
    have hline :
        HasLineDerivAt ℝ (fun y ↦ (f i y).toReal)
          (⟪∇ (fun y ↦ (f i y).toReal) x, d⟫) x d := by
      simpa using (hderiv i).hasLineDerivAt d
    exact
      ⟨(⟪∇ (fun y ↦ (f i y).toReal) x, d⟫ : ℝ),
        has_directional_derivative_at_of_mem_interior_of_hasLineDerivAt (hxfinite i) hline⟩
  have hx : x ∈ ⋂ i : ι, interior (finite_domain (f i)) := by
    simpa [Set.mem_iInter] using hxfinite
  calc
    directional_derivative (fun y ↦ ⨆ i : ι, f i y) x d
        = iSup fun i : {i : ι // f i x = iSup fun j : ι ↦ f j x} ↦
            directional_derivative (f i) x d :=
      directional_derivative_iSup_eq_iSup_active_indices f x d hx hdir
    _ = iSup fun i : {i : ι // f i x = iSup fun j : ι ↦ f j x} ↦
          ((⟪∇ (fun y ↦ (f i y).toReal) x, d⟫ : ℝ) : EReal) := by
      congr with i
      simpa using
        directional_derivative_eq_of_mem_interior_of_hasFDerivAt
          (hxfinite i) (hderiv i) d

end

section

variable {E : Type u} {ι : Type v}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [Finite ι] [Nonempty ι]

/-- For a finite nonempty family of proper extended-real-valued functions, finite directional
derivatives at a common interior effective-domain point give the active-index supremum rule. -/
theorem directional_derivative_iSup_eq_iSup_active_indices_of_proper
    (f : ι → E → EReal) (x d : E)
    (hproper : ∀ i : ι, IsProperExtendedRealFunction (f i))
    (hx : x ∈ ⋂ i : ι, interior (effective_domain (f i)))
    (hdir : ∀ i : ι, ∃ ℓ : ℝ, has_directional_derivative_at (f i) x d (ℓ : EReal)) :
    directional_derivative (fun y ↦ ⨆ i : ι, f i y) x d =
      iSup
        (fun i : {i : ι // f i x = ⨆ j : ι, f j x} ↦
          directional_derivative (f i) x d) := by
  -- Replace `effective_domain` by `finite_domain` using properness, then apply the finite-domain rule.
  have hxFinite : x ∈ ⋂ i : ι, interior (finite_domain (f i)) := by
    rw [Set.mem_iInter]
    intro i
    have hx_i : x ∈ interior (effective_domain (f i)) := (Set.mem_iInter.mp hx) i
    simpa [finite_domain_eq_effective_domain (hproper i).ne_bot] using hx_i
  exact directional_derivative_iSup_eq_iSup_active_indices f x d hxFinite hdir

end

end
