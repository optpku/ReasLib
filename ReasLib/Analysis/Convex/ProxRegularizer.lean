/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Order.Filter.Extr
public import Mathlib.Topology.Defs.Filter
public import ReasLib.Analysis.Convex.StrongConvex.Seminorm
public import ReasLib.Analysis.Seminorm.Separated
import Mathlib.Tactic.Linarith
import ReasLib.Topology.Order.Interval

/-!
# Prox-functions and prox-centers

A prox-function is continuous and strongly convex on its feasible set.
Its prox-center is a feasible minimizer, normalized to have value zero
in the unit-modulus formulation with a chosen norm. The module also
defines an upper bound on the values of a prox-function on the feasible
set.

Strong convexity gives a lower bound at every feasible point equal to
half the strong convexity modulus times the squared distance to the
normalized center.

## References

* Yurii Nesterov, *Introductory Lectures on Convex Optimization: A Basic Course*
  (2004), Chapter 6.
-/

@[expose] public section

universe u

section ProxFunction

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {p : Seminorm ℝ E} [Seminorm.IsNorm p]
variable {Q : Set E} {d : E → ℝ}

/-- A prox-function on `Q` with respect to the chosen norm `p` is continuous on `Q` and
`1`-strongly convex on `Q` with respect to `p`. -/
class NesterovIsProxFunction
    (p : Seminorm ℝ E) [Seminorm.IsNorm p] (Q : Set E) (d : E → ℝ) : Prop where
  /-- A prox-function is continuous on the feasible set. -/
  continuousOn : ContinuousOn d Q
  /-- A prox-function is `1`-strongly convex on the feasible set with respect to the chosen norm. -/
  strongConvexOnWith : StrongConvexOnWith p 1 Q d

/-- A prox-function hypothesis canonically supplies unit strong convexity on the feasible set
with respect to the chosen norm. -/
instance NesterovIsProxFunction.factStrongConvexOnWith [hd : NesterovIsProxFunction p Q d] :
    Fact (StrongConvexOnWith p 1 Q d) where
  out := hd.strongConvexOnWith

end ProxFunction

variable {E : Type u}

/-- A prox-center of `d` on `Q` is a feasible minimizer `x₀` with the standard normalization
`d x₀ = 0`. -/
structure NesterovIsProxCenter (Q : Set E) (d : E → ℝ) (x₀ : E) : Prop where
  /-- A prox-center belongs to the feasible set. -/
  mem : x₀ ∈ Q
  /-- A prox-center minimizes `d` on the feasible set. -/
  isMinOn : IsMinOn d Q x₀
  /-- The prox-function is normalized to vanish at the prox-center. -/
  value_eq_zero : d x₀ = 0

-- Keep this constructor transparent so its `out` field unfolds to the supplied projection.
set_option linter.defProp false in
/-- Package the minimizing property of a prox-center on the feasible set as a `Fact`. -/
@[reducible]
def NesterovIsProxCenter.isMinOnFact
    {Q : Set E} {d : E → ℝ} {x₀ : E} (hx₀ : NesterovIsProxCenter Q d x₀) :
    Fact (IsMinOn d Q x₀) where
  out := hx₀.isMinOn

section QuadraticLowerBound

variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {p : Seminorm ℝ E} [Seminorm.IsNorm p]
variable {Q₂ : Set E} {d₂ : E → ℝ} {u₀ u : E}

/-- If `d₂` is a prox-function on `Q₂` for the chosen norm `p` and `u₀` is a normalized
prox-center, then `d₂ u` is at least half the squared `p`-distance from `u` to `u₀`
at every feasible point `u ∈ Q₂`. -/
theorem prox_center_quadratic_lower_bound
    (hd₂ : NesterovIsProxFunction p Q₂ d₂)
    (hu₀ : NesterovIsProxCenter Q₂ d₂ u₀)
    (hu : u ∈ Q₂) :
    d₂ u ≥ (1 / 2 : ℝ) * (p (u - u₀)) ^ (2 : ℕ) := by
  have hquad :
      d₂ u ≥ d₂ u₀ + (1 / 2 : ℝ) * (p (u - u₀)) ^ (2 : ℕ) :=
    hd₂.strongConvexOnWith.quadratic_growth_of_isMinOn_of_mem hu₀.mem hu₀.isMinOn u hu
  simpa [hu₀.value_eq_zero] using hquad

end QuadraticLowerBound

/-- The real number `D1` is an upper bound on the values of the prox-function `d1` on `Q1`. -/
def IsProxDiameterBound {E1 : Type*} [NormedAddCommGroup E1] [NormedSpace ℝ E1]
    (Q1 : Set E1) (d1 : E1 → ℝ) (D1 : ℝ) : Prop :=
  ∀ x ∈ Q1, d1 x ≤ D1

/-- A prox-function on `Q2` is continuous there and strongly convex for some positive
modulus with respect to the ambient norm. -/
def IsProxFunction {E2 : Type*} [NormedAddCommGroup E2] [NormedSpace ℝ E2]
    (Q2 : Set E2) (d2 : E2 → ℝ) : Prop :=
  ∃ σ2 > 0, ContinuousOn d2 Q2 ∧ StrongConvexOn Q2 σ2 d2

/-- A prox-center `u0` belongs to `Q2` and minimizes `d2` on `Q2`. -/
def IsProxCenter {E2 : Type*} [NormedAddCommGroup E2] [NormedSpace ℝ E2]
    (Q2 : Set E2) (d2 : E2 → ℝ) (u0 : E2) : Prop :=
  u0 ∈ Q2 ∧ IsMinOn d2 Q2 u0

/-- At a minimizer of a strongly convex function, comparison along the segment to `u`
yields a quadratic lower bound with coefficient scaled by `1 - t` for `t ∈ (0,1)`. -/
private lemma prox_center_lower_bound_aux_t {E2 : Type*} [NormedAddCommGroup E2] [NormedSpace ℝ E2]
    (Q2 : Set E2) (d2 : E2 → ℝ) (σ2 : ℝ) (u0 : E2)
    (hconv : StrongConvexOn Q2 σ2 d2) (hu0 : IsProxCenter Q2 d2 u0)
    {u : E2} (hu : u ∈ Q2) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    d2 u0 + (1 - t) * ((σ2 / 2) * ‖u0 - u‖ ^ (2 : ℕ)) ≤ d2 u := by
  rcases hconv with ⟨hQ2conv, hconvI⟩
  have ht0 : 0 < t := ht.1
  have hnonneg_t : 0 ≤ t := le_of_lt ht0
  have hnonneg_one_sub : 0 ≤ 1 - t := by linarith [ht.2]
  have hsum : (1 - t) + t = 1 := by linarith
  have hut : (1 - t) • u0 + t • u ∈ Q2 := by
    refine hQ2conv hu0.1 hu hnonneg_one_sub hnonneg_t ?_
    linarith
  have hmin : d2 u0 ≤ d2 ((1 - t) • u0 + t • u) := by
    have hmin' : ∀ x ∈ Q2, d2 u0 ≤ d2 x := (isMinOn_iff).1 hu0.2
    exact hmin' _ hut
  have hsc0 := hconvI (x:=u0) hu0.1 (y:=u) hu
  have hsc1 := hsc0 (a:=1 - t) (b:=t) hnonneg_one_sub hnonneg_t hsum
  have hsc :
      d2 ((1 - t) • u0 + t • u) ≤ (1 - t) * d2 u0 + t * d2 u -
        (1 - t) * t * (σ2 / 2 * ‖u0 - u‖ ^ (2 : ℕ)) := by
    simpa [smul_eq_mul, mul_comm, mul_left_comm, mul_assoc] using hsc1
  have hle :
      d2 u0 ≤ (1 - t) * d2 u0 + t * d2 u -
        (1 - t) * t * (σ2 / 2 * ‖u0 - u‖ ^ (2 : ℕ)) := le_trans hmin hsc
  have hle' :
      t * (d2 u0 + (1 - t) * (σ2 / 2 * ‖u0 - u‖ ^ (2 : ℕ))) ≤ t * d2 u := by
    linarith
  have hle'' :
      d2 u0 + (1 - t) * (σ2 / 2 * ‖u0 - u‖ ^ (2 : ℕ)) ≤ d2 u := by
    exact le_of_mul_le_mul_left hle' ht0
  exact hle''

/-- If `d2` is `σ2`-strongly convex on `Q2` and vanishes at a prox-center `u0`,
then `d2 u ≥ (1/2) * σ2 * ‖u - u0‖^2` for every `u ∈ Q2`. -/
theorem prox_center_lower_bound {E2 : Type*} [NormedAddCommGroup E2] [NormedSpace ℝ E2]
    (Q2 : Set E2) (d2 : E2 → ℝ) (σ2 : ℝ) (u0 : E2)
    (hconv : StrongConvexOn Q2 σ2 d2) (hu0 : IsProxCenter Q2 d2 u0)
    (h0 : d2 u0 = 0) :
    ∀ u ∈ Q2, d2 u ≥ (1 / 2 : ℝ) * σ2 * ‖u - u0‖ ^ (2 : ℕ) := by
  intro u hu
  have haux : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      d2 u0 + (1 - t) * ((σ2 / 2) * ‖u0 - u‖ ^ (2 : ℕ)) ≤ d2 u := by
    intro t ht
    exact prox_center_lower_bound_aux_t Q2 d2 σ2 u0 hconv hu0 hu ht
  have hle : d2 u0 + (σ2 / 2) * ‖u0 - u‖ ^ (2 : ℕ) ≤ d2 u :=
    le_of_forall_one_sub_mul_le haux
  have hle' : (σ2 / 2) * ‖u0 - u‖ ^ (2 : ℕ) ≤ d2 u := by
    simpa [h0] using hle
  have hle'' : (1 / 2 : ℝ) * σ2 * ‖u - u0‖ ^ (2 : ℕ) ≤ d2 u := by
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc, norm_sub_rev] using hle'
  exact hle''

/-- A normalized prox-center is a feasible minimizer at which the regularizer equals zero. -/
theorem NesterovIsProxCenter.iff_isProxCenter_and_eq_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Q : Set E} {d : E → ℝ} {x₀ : E} :
    NesterovIsProxCenter Q d x₀ ↔ IsProxCenter Q d x₀ ∧ d x₀ = 0 := by
  constructor
  · intro h
    exact ⟨⟨h.mem, h.isMinOn⟩, h.value_eq_zero⟩
  · rintro ⟨⟨hx₀, hmin⟩, hzero⟩
    exact ⟨hx₀, hmin, hzero⟩

/-- Strong convexity with modulus `σ` gives the lower bound
`(1 / 2) * σ * ‖x - x₀‖ ^ 2` at each feasible point when `x₀` is a normalized prox-center. -/
theorem NesterovIsProxCenter.lower_bound
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Q : Set E} {d : E → ℝ} {σ : ℝ} {x₀ : E}
    (hx₀ : NesterovIsProxCenter Q d x₀) (hconv : StrongConvexOn Q σ d) :
    ∀ x ∈ Q, d x ≥ (1 / 2 : ℝ) * σ * ‖x - x₀‖ ^ (2 : ℕ) :=
  prox_center_lower_bound Q d σ x₀ hconv ⟨hx₀.mem, hx₀.isMinOn⟩ hx₀.value_eq_zero
