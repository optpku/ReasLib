/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
-/

module

public import ReasLib.Analysis.Convex.IntrinsicInterior.Euclidean
public import ReasLib.Analysis.Convex.ProperFunctionOn
public import ReasLib.Analysis.MetricSpace.Lipschitz
public import ReasLib.Analysis.Convex.Function
public import ReasLib.Analysis.Convex.Jensen
public import ReasLib.Analysis.Convex.RelativeInterior.Comparison
public import Mathlib.Analysis.Convex.Continuous
public import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
public import Mathlib.Data.List.TFAE
import Mathlib.Tactic.TFAE

/-!
# Lipschitz regularity of convex functions

Finite-dimensional convex functions are locally Lipschitz on the relative interior
of their domain, with a uniform Lipschitz bound on compact subsets there. Estimates
on balls bound the Lipschitz constant on a smaller ball by the oscillation on the
larger one. For extended-real convex functions, the local criteria relate a finite
supremum on a ball, boundedness of the real restriction there, continuity, and local
Lipschitz continuity. The class `ConvexLipschitzOn` records convexity together with a
specified Lipschitz constant on a set.

## References

* Heinz H. Bauschke and Patrick L. Combettes, *Convex Analysis and Monotone Operator Theory
  in Hilbert Spaces*, Chapter 8.
* Yurii Nesterov, *Introductory Lectures on Convex Optimization: A Basic Course*, Chapter 3.
* R. Tyrrell Rockafellar, *Convex Analysis*, Section 10.
-/

@[expose] public section

universe u

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A real-valued convex function on a finite-dimensional real normed space is locally
Lipschitz at every point. -/
theorem convexOn_univ_locallyLipschitzAt
    (h : E → ℝ) (y : E) (h_convex : ConvexOn ℝ Set.univ h) :
    LocallyLipschitzAt h y :=
  locallyLipschitzAt_iff_exists_lipschitzOnWith_nhds.mpr (h_convex.locallyLipschitz y)

/-- If a real-valued function is convex on `C` in a finite-dimensional real normed space, each
interior point of `C` admits a positive-radius open ball contained in `C` on which the function
is Lipschitz. -/
theorem ConvexOn.exists_lipschitzOnWith_ball
    {C : Set E} {g : E → ℝ} (hf : ConvexOn ℝ C g) {x0 : E} (hx0 : x0 ∈ interior C) :
    ∃ r > 0, Metric.ball x0 r ⊆ C ∧
      ∃ K : NNReal, LipschitzOnWith K g (Metric.ball x0 r) := by
  obtain ⟨K, t, ht, hK⟩ := hf.locallyLipschitzOn_interior hx0
  obtain ⟨r₁, hr₁, hr₁sub⟩ := Metric.mem_nhdsWithin_iff.mp ht
  obtain ⟨r₂, hr₂, hr₂sub⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hx0)
  have hball : Metric.ball x0 (min r₁ r₂) ⊆ interior C :=
    (Metric.ball_subset_ball (min_le_right r₁ r₂)).trans hr₂sub
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, hball.trans interior_subset, K, hK.mono ?_⟩
  intro y hy
  exact hr₁sub ⟨Metric.ball_subset_ball (min_le_left r₁ r₂) hy, hball hy⟩

/-- A real-valued convex function on `C` in a finite-dimensional real normed space is locally
Lipschitz on the interior of `C` relative to its affine span. -/
theorem ConvexOn.locallyLipschitzOn_intrinsicInterior
    {C : Set E} {g : E → ℝ} (hg : ConvexOn ℝ C g) :
    LocallyLipschitzOn (intrinsicInterior ℝ C) g := by
  intro x hx
  obtain ⟨hxA, ε, hε, hεC⟩ :=
    mem_intrinsicInterior_iff_closedBall_inter_affineSpan_subset.mp hx
  let V : Submodule ℝ E := (affineSpan ℝ C).direction
  let chart : V →ᵃ[ℝ] E :=
    { toFun := fun v ↦ (v : E) + x
      linear := V.subtype
      map_vadd' := by
        intro p v
        change (((v + p : V) : E) + x) = (v : E) + (((p : V) : E) + x)
        simp [add_assoc] }
  -- A relative closed ball about the base point gives a neighborhood in the chart.
  have hzero : (0 : V) ∈ interior (chart ⁻¹' C) := by
    apply mem_interior_iff_mem_nhds.mpr
    refine Filter.mem_of_superset (Metric.closedBall_mem_nhds (0 : V) hε) ?_
    intro v hv
    apply hεC
    refine ⟨?_, AffineSubspace.vadd_mem_of_mem_direction v.property hxA⟩
    change dist ((v : E) + x) x ≤ ε
    rw [dist_eq_norm, add_sub_cancel_right]
    change dist (v : E) 0 ≤ ε at hv
    simpa only [dist_eq_norm, sub_zero] using hv
  obtain ⟨r, hr, _, K, hK⟩ := (hg.comp_affineMap chart).exists_lipschitzOnWith_ball hzero
  refine ⟨K, Metric.ball x r ∩ intrinsicInterior ℝ C,
    Metric.mem_nhdsWithin_iff.mpr ⟨r, hr, Set.Subset.rfl⟩, ?_⟩
  -- Lift the endpoints by subtracting the base point. This preserves pairwise distances.
  let lift (y : E) (hy : y ∈ intrinsicInterior ℝ C) : V :=
    ⟨y - x, AffineSubspace.vsub_mem_direction
      (subset_affineSpan ℝ C (intrinsicInterior_subset hy)) hxA⟩
  have hlift (y : E) (hy : y ∈ Metric.ball x r ∩ intrinsicInterior ℝ C) :
      lift y hy.2 ∈ Metric.ball (0 : V) r := by
    change dist (y - x) 0 < r
    simpa [dist_eq_norm] using (Metric.mem_ball.mp hy.1)
  have hchart (y : E) (hy : y ∈ intrinsicInterior ℝ C) : chart (lift y hy) = y := by
    change y - x + x = y
    exact sub_add_cancel y x
  apply LipschitzOnWith.of_dist_le_mul
  intro y hy z hz
  have hdist : dist (lift y hy.2) (lift z hz.2) = dist y z := by
    change dist (y - x) (z - x) = dist y z
    exact dist_vsub_cancel_right y z x
  simpa only [Function.comp_apply, hchart, hdist] using
    hK.dist_le_mul _ (hlift y hy) _ (hlift z hz)

/-- If a real-valued function is convex on `C` in a finite-dimensional real normed space, each
interior point of `C` admits a positive-radius open ball contained in `C` whose image is
bounded. -/
theorem ConvexOn.exists_isBounded_image_ball
    {C : Set E} {g : E → ℝ} (hf : ConvexOn ℝ C g) {x0 : E} (hx0 : x0 ∈ interior C) :
    ∃ r > 0, Metric.ball x0 r ⊆ C ∧ Bornology.IsBounded (g '' Metric.ball x0 r) := by
  obtain ⟨r, hr, hball, K, hK⟩ := hf.exists_lipschitzOnWith_ball hx0
  have hclosed : Bornology.IsBounded (Metric.closedBall (g x0) (K * r)) :=
    Metric.isBounded_closedBall
  refine ⟨r, hr, hball, hclosed.subset ?_⟩
  rintro z ⟨y, hy, rfl⟩
  rw [Metric.mem_closedBall]
  exact (hK.dist_le_mul y hy x0 (Metric.mem_ball_self hr)).trans <|
    mul_le_mul_of_nonneg_left (Metric.mem_ball.1 hy).le K.coe_nonneg

/-- A convex extended-real-valued function that excludes bottom on its effective domain has
a real-valued restriction that is locally Lipschitz on the interior of that domain. -/
theorem convex_function_toReal_locallyLipschitzOn_interior
    (f : E → EReal) (hf : is_convex_function f)
    (h_ne_bot : ∀ x ∈ effective_domain f, f x ≠ ⊥) :
    LocallyLipschitzOn (interior (effective_domain f)) (fun x ↦ (f x).toReal) :=
  (convexOn_toReal_of_is_convex_function hf h_ne_bot).locallyLipschitzOn_interior

/-- For a convex extended-real-valued function that excludes bottom on its effective domain,
each interior point admits a closed ball contained in the interior on which the real-valued
restriction is Lipschitz. -/
theorem exists_closedBall_lipschitzOnWith_toReal_of_mem_interior
    (f : E → EReal) (x0 : E) (hf : is_convex_function f)
    (h_ne_bot : ∀ x ∈ effective_domain f, f x ≠ ⊥)
    (hx0 : x0 ∈ interior (effective_domain f)) :
    ∃ ε > 0, ∃ L : NNReal,
      Metric.closedBall x0 ε ⊆ interior (effective_domain f) ∧
      LipschitzOnWith L (fun x ↦ (f x).toReal) (Metric.closedBall x0 ε) := by
  have hloc :
      LocallyLipschitzOn (interior (effective_domain f)) (fun x ↦ (f x).toReal) :=
    convex_function_toReal_locallyLipschitzOn_interior f hf h_ne_bot
  rcases Metric.mem_nhds_iff.1 (isOpen_interior.mem_nhds hx0) with ⟨R, hR_pos, hR_subset⟩
  let ε : ℝ := R / 2
  have hε_pos : 0 < ε := by
    dsimp [ε]
    positivity
  have hclosed_subset : Metric.closedBall x0 ε ⊆ interior (effective_domain f) := by
    intro x hx
    exact hR_subset ((Metric.closedBall_subset_ball (half_lt_self hR_pos)) hx)
  have hcompact : IsCompact (Metric.closedBall x0 ε) := isCompact_closedBall x0 ε
  obtain ⟨L, hL⟩ :=
    LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hcompact (hloc.mono hclosed_subset)
  exact ⟨ε, hε_pos, L, hclosed_subset, hL⟩

/-- For a convex extended-real-valued function that excludes bottom on its effective domain,
each interior point admits a positive-radius closed ball in the domain and a positive real
constant bounding the absolute increment of the real-valued restriction by the distance
from the center. -/
theorem convex_function_exists_closedBall_lipschitz_bound_at_interior_point
    (f : E → EReal) (hf : is_convex_function f)
    (h_ne_bot : ∀ x ∈ effective_domain f, f x ≠ ⊥) (x0 : E)
    (hx0 : x0 ∈ interior (effective_domain f)) :
    ∃ ε > 0, ∃ L > 0,
      Metric.closedBall x0 ε ⊆ effective_domain f ∧
        ∀ x ∈ Metric.closedBall x0 ε,
          |(f x).toReal - (f x0).toReal| ≤ L * ‖x - x0‖ := by
  obtain ⟨ε, hε_pos, L, hclosed_subset, hLip⟩ :=
    exists_closedBall_lipschitzOnWith_toReal_of_mem_interior f x0 hf h_ne_bot hx0
  have hx0_closed : x0 ∈ Metric.closedBall x0 ε := by
    simp [Metric.mem_closedBall, hε_pos.le]
  refine ⟨ε, hε_pos, (L : ℝ) + 1, by positivity, ?_⟩
  constructor
  · intro x hx
    exact interior_subset (hclosed_subset hx)
  · intro x hx
    calc
      |(f x).toReal - (f x0).toReal| ≤ (L : ℝ) * ‖x - x0‖ := by
        simpa [Real.dist_eq, dist_eq_norm] using hLip.dist_le_mul x hx x0 hx0_closed
      _ ≤ ((L : ℝ) + 1) * ‖x - x0‖ := by
        nlinarith [norm_nonneg (x - x0)]

namespace ConvexFunction

/-- A convex extended-real-valued function that excludes bottom on its effective domain is Lipschitz on every compact subset of the interior of that domain, with a strictly positive constant. -/
theorem exists_pos_lipschitzOnWith_toReal_of_isCompact_subset_interior
    {f : E → EReal} (h_ne_bot : ∀ x ∈ effective_domain f, f x ≠ ⊥)
    (hconvex : is_convex_function f) {X : Set E}
    (hX_compact : IsCompact X) (hX_subset : X ⊆ interior (effective_domain f)) :
    ∃ L : NNReal, 0 < L ∧ LipschitzOnWith L (fun x ↦ (f x).toReal) X := by
  have hloc :
      LocallyLipschitzOn (interior (effective_domain f)) (fun x ↦ (f x).toReal) :=
    (convexOn_toReal_of_is_convex_function hconvex h_ne_bot).locallyLipschitzOn_interior
  obtain ⟨L, hL⟩ :=
    LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hX_compact (hloc.mono hX_subset)
  have hLpos : (0 : NNReal) < L + 1 :=
    lt_of_lt_of_le zero_lt_one (le_add_of_nonneg_left zero_le)
  refine ⟨L + 1, hLpos, hL.weaken ?_⟩
  · exact le_add_of_nonneg_right zero_le_one

end ConvexFunction

namespace ERealFunction

open Set

/-- If `f : E → ]-∞,+∞]` is Jensen convex on its effective domain in a finite-dimensional
real normed space, then its real-valued representative is Lipschitz with a strictly positive
constant on every closed bounded subset `C` of the relative interior of that domain. -/
theorem exists_pos_lipschitzOnWith_toReal_of_closed_bounded_subset_ri
    (f : E → Set.Ioi (⊥ : EReal)) (hconv : IsConvexOn f (effectiveDomain f))
    {C : Set E} (hC_subset : C ⊆ ri (effectiveDomain f))
    (hC_closed : IsClosed C) (hC_bounded : Bornology.IsBounded C) :
    ∃ β : NNReal, 0 < β ∧ LipschitzOnWith β (fun x ↦ (f x : EReal).toReal) C := by
  rw [hconv.convex_effectiveDomain.relativeInterior_eq_intrinsicInterior] at hC_subset
  have hlocal :=
    hconv.toReal_convexOn_effectiveDomain.locallyLipschitzOn_intrinsicInterior.mono hC_subset
  have hcompact := Metric.isCompact_of_isClosed_isBounded hC_closed hC_bounded
  obtain ⟨K, hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hcompact hlocal
  exact ⟨max K 1, zero_lt_one.trans_le (le_max_right _ _), hK.weaken (le_max_left _ _)⟩

end ERealFunction

notation "convex_function_exists_pos_lipschitzOnWith_toReal_of_isCompact_subset_interior" =>
  ConvexFunction.exists_pos_lipschitzOnWith_toReal_of_isCompact_subset_interior

end

section

variable {E : Type u} [PseudoMetricSpace E] [AddCommMonoid E] [Module ℝ E]
variable {Q : Set E} {M : NNReal} {f : E → ℝ}

/-- A real-valued function is convex and `M`-Lipschitz on `Q` when it satisfies
`ConvexOn ℝ Q f` and `LipschitzOnWith M f Q`. The set of such functions is denoted
`𝓕⁰⁰[M](Q)`. -/
def ConvexLipschitzOn (Q : Set E) (M : NNReal) (f : E → ℝ) : Prop :=
  ConvexOn ℝ Q f ∧ LipschitzOnWith M f Q

scoped[ConvexLipschitz] notation "𝓕⁰⁰[" M "](" Q ")" =>
  setOf (ConvexLipschitzOn Q M)

open scoped ConvexLipschitz

/-- Membership in `𝓕⁰⁰[M](Q)` is equivalent to being convex and `M`-Lipschitz on `Q`. -/
@[simp] theorem mem_F00_iff :
    f ∈ 𝓕⁰⁰[M](Q) ↔ ConvexLipschitzOn Q M f :=
  Iff.rfl

namespace ConvexLipschitzOn

/-- A member of `𝓕⁰⁰[M](Q)` is convex on `Q`. -/
theorem convexOn (hf : f ∈ 𝓕⁰⁰[M](Q)) :
    ConvexOn ℝ Q f :=
  hf.1

/-- A member of `𝓕⁰⁰[M](Q)` is `M`-Lipschitz on `Q`. -/
theorem lipschitzOnWith (hf : f ∈ 𝓕⁰⁰[M](Q)) :
    LipschitzOnWith M f Q :=
  hf.2

/-- Membership in `𝓕⁰⁰[M](Q)` implies that the domain `Q` is convex. -/
theorem convex (hf : f ∈ 𝓕⁰⁰[M](Q)) :
    Convex ℝ Q :=
  (convexOn hf).1

/-- A function that is convex and `M`-Lipschitz on `Q` belongs to `𝓕⁰⁰[M](Q)`. -/
theorem mem_F00 (hconv : ConvexOn ℝ Q f) (hlip : LipschitzOnWith M f Q) :
    f ∈ 𝓕⁰⁰[M](Q) :=
  ⟨hconv, hlip⟩

end ConvexLipschitzOn

end

section

variable {H : Type u} [NormedAddCommGroup H] [NormedSpace ℝ H]

namespace ConvexOn

/-- If a real-valued convex function on the open ball of radius `ρ > 0` about `x₀` is bounded
above there by `M`, then its absolute increment from `x₀` on the ball of radius `α * ρ` is
at most `α * (M - g x₀)` for `0 < α < 1`. -/
theorem abs_sub_le_of_le_on_ball {g : H → ℝ} {x₀ : H} {ρ M : ℝ}
    (hg : ConvexOn ℝ (Metric.ball x₀ ρ) g) (hM : ∀ z ∈ Metric.ball x₀ ρ, g z ≤ M)
    (hρ : 0 < ρ) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {x : H} (hx : x ∈ Metric.ball x₀ (α * ρ)) :
    |g x - g x₀| ≤ α * (M - g x₀) := by
  let u : H := x₀ + α⁻¹ • (x - x₀)
  let v : H := x₀ + α⁻¹ • (x₀ - x)
  let γ : ℝ := 1 / (1 + α)
  have hx₀_ball : x₀ ∈ Metric.ball x₀ ρ := Metric.mem_ball_self hρ
  have hx_norm : ‖x - x₀‖ < α * ρ := by
    simpa [Metric.mem_ball, dist_eq_norm] using hx
  have hu_ball : u ∈ Metric.ball x₀ ρ := by
    -- The rescaled point `u` lies on the ray from `x₀` through `x` at radius `ρ`.
    rw [Metric.mem_ball, dist_eq_norm]
    have hu_sub : u - x₀ = α⁻¹ • (x - x₀) := by
      dsimp [u]
      abel_nf
    rw [hu_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hα0.le)]
    have hscale :
        α⁻¹ * ‖x - x₀‖ < α⁻¹ * (α * ρ) :=
      mul_lt_mul_of_pos_left hx_norm (inv_pos.mpr hα0)
    calc
      α⁻¹ * ‖x - x₀‖ < α⁻¹ * (α * ρ) := hscale
      _ = ρ := by
        field_simp [hα0.ne']
  have hv_ball : v ∈ Metric.ball x₀ ρ := by
    -- The reflected rescaled point `v` lies on the opposite ray at the same radius.
    rw [Metric.mem_ball, dist_eq_norm]
    have hv_sub : v - x₀ = α⁻¹ • (x₀ - x) := by
      dsimp [v]
      abel_nf
    rw [hv_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hα0.le)]
    have hscale :
        α⁻¹ * ‖x₀ - x‖ < α⁻¹ * (α * ρ) := by
      simpa [norm_sub_rev] using mul_lt_mul_of_pos_left hx_norm (inv_pos.mpr hα0)
    calc
      α⁻¹ * ‖x₀ - x‖ < α⁻¹ * (α * ρ) := hscale
      _ = ρ := by
        field_simp [hα0.ne']
  have hu_eq : x = α • u + (1 - α) • x₀ := by
    -- Decompose `x` along the ray from the center through `u`.
    have hu_eq' : α • u + (1 - α) • x₀ = x := by
      dsimp [u]
      rw [smul_add, smul_smul]
      have hαinv : α * α⁻¹ = 1 := by
        field_simp [hα0.ne']
      rw [hαinv, one_smul]
      module
    exact hu_eq'.symm
  have hγ0 : 0 < γ := by
    dsimp [γ]
    positivity
  have hγ1 : γ < 1 := by
    have hγ_mul : γ * (1 + α) = 1 := by
      have h1α_ne : 1 + α ≠ 0 := by linarith
      dsimp [γ]
      field_simp [h1α_ne]
    nlinarith [hγ0, hγ_mul, hα0]
  have h1_sub_γ : 1 - γ = α / (1 + α) := by
    dsimp [γ]
    field_simp [show 1 + α ≠ 0 by linarith]
    all_goals ring
  have hx₀_eq : x₀ = γ • x + (1 - γ) • v := by
    -- This is the reflected decomposition used to bound `f x₀ - f x`.
    have hcoeff : (α / (1 + α)) * α⁻¹ = 1 / (1 + α) := by
      field_simp [hα0.ne', show 1 + α ≠ 0 by linarith]
    have hsum : α / (1 + α) + 1 / (1 + α) = 1 := by
      field_simp [show 1 + α ≠ 0 by linarith]
      all_goals ring
    have hx₀_eq' : γ • x + (1 - γ) • v = x₀ := by
      rw [h1_sub_γ]
      dsimp [γ, v]
      rw [smul_add, smul_smul, hcoeff, smul_sub]
      calc
        (1 / (1 + α)) • x + ((α / (1 + α)) • x₀ + ((1 / (1 + α)) • x₀ - (1 / (1 + α)) • x))
            = ((α / (1 + α) + 1 / (1 + α)) • x₀) +
                ((1 / (1 + α) - 1 / (1 + α)) • x) := by
                  module
        _ = x₀ := by
            rw [hsum]
            simp
    exact hx₀_eq'.symm
  have hforward : g x - g x₀ ≤ α * (M - g x₀) := by
    have hjensen := hg.2 hu_ball hx₀_ball hα0.le (sub_nonneg.mpr hα1.le)
      (show α + (1 - α) = 1 by ring)
    simp only [← hu_eq, smul_eq_mul] at hjensen
    linarith [mul_le_mul_of_nonneg_left (hM u hu_ball) hα0.le]
  have hbackward : g x₀ - g x ≤ α * (M - g x₀) := by
    have hx_ball : x ∈ Metric.ball x₀ ρ :=
      Metric.ball_subset_ball (by nlinarith) hx
    have hjensen := hg.2 hx_ball hv_ball hγ0.le (sub_nonneg.mpr hγ1.le)
      (show γ + (1 - γ) = 1 by ring)
    simp only [← hx₀_eq, smul_eq_mul] at hjensen
    have hupper : g x₀ ≤ γ * g x + (1 - γ) * M :=
      hjensen.trans (add_le_add_right
        (mul_le_mul_of_nonneg_left (hM v hv_ball) (sub_nonneg.mpr hγ1.le)) _)
    have h1α_pos : 0 < 1 + α := by positivity
    have hmul : (1 + α) * g x₀ ≤ g x + α * M := by
      calc
        (1 + α) * g x₀ ≤ (1 + α) * (γ * g x + (1 - γ) * M) :=
          mul_le_mul_of_nonneg_left hupper h1α_pos.le
        _ = g x + α * M := by
          rw [h1_sub_γ]
          dsimp [γ]
          field_simp [h1α_pos.ne']
    linarith
  exact abs_sub_le_iff.mpr ⟨hforward, hbackward⟩

/-- Extrapolating from `y` one radius beyond `x` gives a signed increment bound for a convex
function on the doubled ball in terms of the diameter of its bounded image. -/
private lemma sub_le_mul_norm_of_bounded_image_double_ball
    {g : H → ℝ} {x₀ : H} {ρ : ℝ} (hg : ConvexOn ℝ (Metric.ball x₀ (2 * ρ)) g)
    (hρ : 0 < ρ) (hbounded : Bornology.IsBounded (g '' Metric.ball x₀ (2 * ρ)))
    {x y : H} (hx : x ∈ Metric.ball x₀ ρ) (hy : y ∈ Metric.ball x₀ ρ) :
    g x - g y ≤ (Metric.diam (g '' Metric.ball x₀ (2 * ρ)) / ρ) * ‖x - y‖ := by
  obtain rfl | hxy := eq_or_ne x y
  · simp
  let d : ℝ := ‖x - y‖
  let α : ℝ := d / (d + ρ)
  let z : H := x + ((1 / α) - 1) • (x - y)
  have hd_pos : 0 < d := by
    dsimp [d]
    exact norm_sub_pos_iff.mpr hxy
  have hd_nonneg : 0 ≤ d := le_of_lt hd_pos
  have hα0 : 0 < α := by
    dsimp [α]
    positivity
  have hα1 : α < 1 := by
    -- The extrapolation coefficient lies strictly between `0` and `1`.
    dsimp [α]
    have hsum_pos : 0 < d + ρ := by
      linarith
    refine (div_lt_one hsum_pos).2 ?_
    linarith
  have hd_ne : d ≠ 0 := ne_of_gt hd_pos
  have hα_ne : α ≠ 0 := ne_of_gt hα0
  have hαmul : α * ((1 / α) - 1) = 1 - α := by
    field_simp [hα_ne]
  have hcoeff_mul : ((1 / α) - 1) * d = ρ := by
    dsimp [α]
    field_simp [hd_ne, show d + ρ ≠ 0 by positivity]
    ring
  have hα_le : α ≤ d / ρ := by
    -- The textbook coefficient is dominated by the normalized displacement.
    dsimp [α]
    exact div_le_div_of_nonneg_left hd_nonneg hρ (by linarith)
  have hcoeff_nonneg : 0 ≤ (1 / α) - 1 := by
    by_contra hneg
    have hmul_nonpos : ((1 / α) - 1) * d ≤ 0 := by
      exact mul_nonpos_of_nonpos_of_nonneg (le_of_lt (lt_of_not_ge hneg)) hd_nonneg
    linarith [hcoeff_mul]
  have hz_sub : z - x = ((1 / α) - 1) • (x - y) := by
    dsimp [z]
    abel_nf
  have hdist_zx : dist z x = ρ := by
    -- The extrapolated point is placed exactly one radius beyond `x`.
    rw [dist_eq_norm, hz_sub, norm_smul, Real.norm_of_nonneg hcoeff_nonneg]
    simpa [d] using hcoeff_mul
  have hy_double : y ∈ Metric.ball x₀ (2 * ρ) := by
    -- Every point of the small ball lies in the doubled ball.
    rw [Metric.mem_ball] at hy ⊢
    linarith
  have hz_double : z ∈ Metric.ball x₀ (2 * ρ) := by
    -- The exact `ρ`-step from `x` keeps `z` inside the doubled ball.
    rw [Metric.mem_ball] at hx ⊢
    have htriangle := dist_triangle z x x₀
    have hdist_zx_le : dist z x ≤ ρ := le_of_eq hdist_zx
    linarith
  have hx_decomp : x = α • z + (1 - α) • y := by
    -- The extrapolated point and `y` express `x` as a convex combination.
    have hx_decomp' : α • z + (1 - α) • y = x := by
      dsimp [z]
      rw [smul_add, smul_smul, hαmul, smul_sub]
      module
    exact hx_decomp'.symm
  have hjensen := hg.2 hz_double hy_double hα0.le (sub_nonneg.mpr hα1.le)
    (show α + (1 - α) = 1 by ring)
  simp only [← hx_decomp, smul_eq_mul] at hjensen
  have hgap : g z - g y ≤ Metric.diam (g '' Metric.ball x₀ (2 * ρ)) := by
    calc
      g z - g y ≤ dist (g z) (g y) := by rw [Real.dist_eq]; exact le_abs_self _
      _ ≤ Metric.diam (g '' Metric.ball x₀ (2 * ρ)) :=
        Metric.dist_le_diam_of_mem hbounded
          (Set.mem_image_of_mem g hz_double) (Set.mem_image_of_mem g hy_double)
  calc
    g x - g y ≤ α * (g z - g y) := by linarith
    _ ≤ α * Metric.diam (g '' Metric.ball x₀ (2 * ρ)) :=
      mul_le_mul_of_nonneg_left hgap hα0.le
    _ ≤ (d / ρ) * Metric.diam (g '' Metric.ball x₀ (2 * ρ)) :=
      mul_le_mul_of_nonneg_right hα_le Metric.diam_nonneg
    _ = (Metric.diam (g '' Metric.ball x₀ (2 * ρ)) / ρ) * ‖x - y‖ := by
      simp only [d, div_eq_mul_inv]
      ring

/-- A real-valued function convex on the open ball of radius `2 * ρ` about `x₀` with bounded
image is Lipschitz on the open ball of radius `ρ > 0`, with constant equal to the diameter of
the larger ball's image divided by `ρ`. -/
theorem lipschitzOnWith_ball_of_bounded_image_double_ball
    {g : H → ℝ} {x₀ : H} {ρ : ℝ} (hg : ConvexOn ℝ (Metric.ball x₀ (2 * ρ)) g)
    (hρ : 0 < ρ) (hbounded : Bornology.IsBounded (g '' Metric.ball x₀ (2 * ρ))) :
    LipschitzOnWith (Metric.diam (g '' Metric.ball x₀ (2 * ρ)) / ρ).toNNReal g
      (Metric.ball x₀ ρ) := by
  refine LipschitzOnWith.of_dist_le' fun x hx y hy ↦ ?_
  rw [Real.dist_eq, dist_eq_norm, abs_sub_le_iff]
  exact ⟨hg.sub_le_mul_norm_of_bounded_image_double_ball hρ hbounded hx hy,
    norm_sub_rev y x ▸ hg.sub_le_mul_norm_of_bounded_image_double_ball hρ hbounded hy hx⟩

end ConvexOn

end

namespace ERealFunction

variable {H : Type u} [NormedAddCommGroup H]

/-- When the extended-real supremum on an open ball is finite, each point of the ball belongs to
the effective domain and its real value is bounded above by the real part of the supremum. -/
private lemma mem_effectiveDomain_and_toReal_le_sSup_image_ball
    (f : H → Set.Ioi (⊥ : EReal))
    {x₀ : H} {ρ : ℝ} {u : H}
    (hsup : sSup ((fun y ↦ (f y : EReal)) '' Metric.ball x₀ ρ) < ⊤)
    (hu : u ∈ Metric.ball x₀ ρ) :
    u ∈ effectiveDomain f ∧
      (f u : EReal).toReal ≤
        (sSup ((fun y ↦ (f y : EReal)) '' Metric.ball x₀ ρ)).toReal := by
  -- Image membership places `f u` below the `EReal` supremum of the ball image.
  have hfu_le :
      (f u : EReal) ≤ sSup ((fun y ↦ (f y : EReal)) '' Metric.ball x₀ ρ) := by
    exact le_sSup (Set.mem_image_of_mem (fun y ↦ (f y : EReal)) hu)
  have hu_dom : u ∈ effectiveDomain f := by
    -- A value below a finite supremum is itself finite.
    rw [mem_effectiveDomain_iff]
    exact lt_of_le_of_lt hfu_le hsup
  have hfu_bot : (f u : EReal) ≠ ⊥ := by
    exact ne_of_gt (show (⊥ : EReal) < (f u : EReal) from (f u).2)
  have hsup_ne_top :
      sSup ((fun y ↦ (f y : EReal)) '' Metric.ball x₀ ρ) ≠ ⊤ := ne_of_lt hsup
  refine ⟨hu_dom, ?_⟩
  -- `toReal` preserves the comparison against the finite supremum.
  simpa using EReal.toReal_le_toReal hfu_le hfu_bot hsup_ne_top

/-- A real upper bound on a positive-radius open ball makes the center value finite, so the
center belongs to the effective domain. -/
private lemma center_mem_effectiveDomain_of_boundedAbove_ball
    {f : H → Set.Ioi (⊥ : EReal)} {x : H} {δ M : ℝ}
    (hδ : 0 < δ)
    (hM : ∀ y ∈ Metric.ball x δ, (f y : EReal) ≤ (M : EReal)) :
    x ∈ effectiveDomain f := by
  -- Evaluate the upper bound at the center point, which lies in the ball by positive radius.
  rw [mem_effectiveDomain_iff]
  exact lt_of_le_of_lt (hM x (Metric.mem_ball_self hδ)) (EReal.coe_lt_top M)

/-- A real upper bound on the values on an open ball puts the extended-real supremum of the
ball image strictly below `⊤`. -/
private lemma finite_sup_ball_lt_top_of_boundedAbove_ball
    {f : H → Set.Ioi (⊥ : EReal)} {x : H} {δ M : ℝ}
    (hM : ∀ y ∈ Metric.ball x δ, (f y : EReal) ≤ (M : EReal)) :
    sSup ((fun y ↦ (f y : EReal)) '' Metric.ball x δ) < ⊤ := by
  -- Every image value is bounded by the same real number `M`, so the supremum stays finite.
  refine lt_of_le_of_lt ?_ (EReal.coe_lt_top M)
  refine sSup_le ?_
  rintro _ ⟨y, hy, rfl⟩
  exact hM y hy

/-- If the real-valued representative is Lipschitz on a positive-radius open ball contained in
the effective domain, the real-height epigraph contains an open product ball and has nonempty
interior. -/
private lemma interior_epigraph_nonempty_of_local_lipschitz
    {f : H → Set.Ioi (⊥ : EReal)} {x : H} {β : NNReal} {r : ℝ}
    (hr : 0 < r)
    (hball_dom : Metric.ball x r ⊆ effectiveDomain f)
    (hLip : LipschitzOnWith β (fun y ↦ (f y : EReal).toReal) (Metric.ball x r)) :
    (interior (_root_.realEpigraph (fun y : H ↦ (f y : EReal)))).Nonempty := by
  let σ : ℝ := 2 * (β : ℝ) * r + 1
  let γ : ℝ := min r (σ / 2)
  have hβ_nonneg : 0 ≤ (β : ℝ) := β.2
  have hσ_pos : 0 < σ := by
    dsimp [σ]
    positivity
  have hγ_pos : 0 < γ := by
    dsimp [γ]
    exact lt_min hr (half_pos hσ_pos)
  have hγ_le_r : γ ≤ r := by
    dsimp [γ]
    exact min_le_left _ _
  have hγ_le_halfσ : γ ≤ σ / 2 := by
    dsimp [γ]
    exact min_le_right _ _
  have hβr_lt_halfσ : (β : ℝ) * r < σ / 2 := by
    dsimp [σ]
    linarith
  refine ⟨(x, (f x : EReal).toReal + σ), ?_⟩
  rw [mem_interior_iff_mem_nhds]
  -- It is enough to exhibit one metric ball around the chosen point that stays in the epigraph.
  refine Filter.mem_of_superset (Metric.ball_mem_nhds _ hγ_pos) ?_
  intro p hp
  rcases p with ⟨y, η⟩
  rw [Metric.mem_ball, Prod.dist_eq] at hp
  rw [_root_.mem_realEpigraph]
  rcases max_lt_iff.mp hp with ⟨hy_dist, hη_dist⟩
  have hy_ball : y ∈ Metric.ball x r := by
    rw [Metric.mem_ball]
    exact lt_of_lt_of_le hy_dist hγ_le_r
  have hy_dom : y ∈ effectiveDomain f := hball_dom hy_ball
  have hx_ball : x ∈ Metric.ball x r := Metric.mem_ball_self hr
  have hdist_le :
      dist ((f y : EReal).toReal) ((f x : EReal).toReal) ≤ (β : ℝ) * dist y x := by
    simpa using hLip.dist_le_mul y hy_ball x hx_ball
  have hvalue_sub_le :
      (f y : EReal).toReal - (f x : EReal).toReal ≤ (β : ℝ) * dist y x := by
    have habs_le :
        |(f y : EReal).toReal - (f x : EReal).toReal| ≤ (β : ℝ) * dist y x := by
      simpa [Real.dist_eq] using hdist_le
    exact (abs_le.mp habs_le).2
  have hvalue_lt : (f y : EReal).toReal < (f x : EReal).toReal + σ / 2 := by
    have hy_dist_lt_r : dist y x < r := lt_of_lt_of_le hy_dist hγ_le_r
    have hmul_le : (β : ℝ) * dist y x ≤ (β : ℝ) * r := by
      exact mul_le_mul_of_nonneg_left (le_of_lt hy_dist_lt_r) hβ_nonneg
    have hvalue_sub_lt : (f y : EReal).toReal - (f x : EReal).toReal < σ / 2 := by
      exact lt_of_le_of_lt (le_trans hvalue_sub_le hmul_le) hβr_lt_halfσ
    linarith
  have hη_gt : (f x : EReal).toReal + σ / 2 < η := by
    have hη_abs :
        |η - ((f x : EReal).toReal + σ)| < γ := by
      simpa [Real.dist_eq] using hη_dist
    have hlower : -γ < η - ((f x : EReal).toReal + σ) := (abs_lt.mp hη_abs).1
    linarith
  have hfy_top : (f y : EReal) ≠ ⊤ := ne_of_lt (mem_effectiveDomain_iff.mp hy_dom)
  have hfy_bot : (f y : EReal) ≠ ⊥ := by
    exact ne_of_gt (show (⊥ : EReal) < (f y : EReal) from (f y).2)
  have hfy_eq : (f y : EReal) = (((f y : EReal).toReal : ℝ) : EReal) := by
    symm
    exact EReal.coe_toReal hfy_top hfy_bot
  have hcast_le : (((f y : EReal).toReal : ℝ) : EReal) ≤ (η : EReal) := by
    exact EReal.coe_le_coe (le_of_lt (lt_trans hvalue_lt hη_gt))
  -- Rewrite the finite function value through `toReal`, then compare with the real ordinate `η`.
  rw [hfy_eq]
  exact hcast_le

variable [NormedSpace ℝ H]

/-- For a `]-∞,+∞]`-valued function Jensen convex on its effective domain, a finite supremum
on the open ball of radius `ρ > 0` bounds the absolute real increment from the center on the ball
of radius `α * ρ` by `α` times the gap between the real supremum and the center value, for
`0 < α < 1`. -/
theorem abs_sub_toReal_le_of_sSup_ball
    (f : H → Set.Ioi (⊥ : EReal))
    (hconv : IsConvexOn f (effectiveDomain f))
    {x₀ : H} {ρ : ℝ} (hρ : 0 < ρ)
    (hx₀ : x₀ ∈ effectiveDomain f)
    (hsup : sSup ((fun y ↦ (f y : EReal)) '' Metric.ball x₀ ρ) < ⊤)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {x : H} (hx : x ∈ Metric.ball x₀ (α * ρ)) (hx_dom : x ∈ effectiveDomain f) :
    |((f x : EReal).toReal - (f x₀ : EReal).toReal)| ≤
      α * ((sSup ((fun y ↦ (f y : EReal)) '' Metric.ball x₀ ρ)).toReal -
        (f x₀ : EReal).toReal) := by
  have _center_mem := hx₀
  have _point_mem := hx_dom
  have hball : Metric.ball x₀ ρ ⊆ effectiveDomain f := fun _ hu ↦
    (mem_effectiveDomain_and_toReal_le_sSup_image_ball f hsup hu).1
  have hg := hconv.toReal_convexOn_effectiveDomain.subset hball (convex_ball x₀ ρ)
  exact hg.abs_sub_le_of_le_on_ball
    (fun _ hu ↦ (mem_effectiveDomain_and_toReal_le_sSup_image_ball f hsup hu).2)
    hρ hα0 hα1 hx

/-- If a `]-∞,+∞]`-valued function Jensen convex on its effective domain is finite on the open
ball of radius `2 * ρ` and has bounded real image there, the absolute difference between its
real values on the open ball of radius `ρ > 0` is bounded by the distance times the diameter
of the larger ball's real image divided by `ρ`. -/
theorem abs_sub_toReal_le_diam_image_div_mul_norm
    (f : H → Set.Ioi (⊥ : EReal))
    (hconv : IsConvexOn f (effectiveDomain f))
    {x₀ : H} {ρ : ℝ} (hρ : 0 < ρ)
    (hx₀ : x₀ ∈ effectiveDomain f)
    (hball_dom : Metric.ball x₀ (2 * ρ) ⊆ effectiveDomain f)
    (hbounded : Bornology.IsBounded
      (((fun y ↦ (f y : EReal).toReal) '' Metric.ball x₀ (2 * ρ)) : Set ℝ))
    {x y : H} (hx : x ∈ Metric.ball x₀ ρ) (hy : y ∈ Metric.ball x₀ ρ)
    (hx_dom : x ∈ effectiveDomain f) (hy_dom : y ∈ effectiveDomain f) :
    |((f x : EReal).toReal - (f y : EReal).toReal)| ≤
      (Metric.diam (((fun z ↦ (f z : EReal).toReal) '' Metric.ball x₀ (2 * ρ)) : Set ℝ) / ρ) *
        ‖x - y‖ := by
  have _center_mem := hx₀
  have _left_mem := hx_dom
  have _right_mem := hy_dom
  have hg := hconv.toReal_convexOn_effectiveDomain.subset hball_dom (convex_ball x₀ (2 * ρ))
  have hLip := hg.lipschitzOnWith_ball_of_bounded_image_double_ball hρ hbounded
  have hK : 0 ≤ Metric.diam ((fun z ↦ (f z : EReal).toReal) '' Metric.ball x₀ (2 * ρ)) / ρ :=
    div_nonneg Metric.diam_nonneg hρ.le
  simpa only [dist_eq_norm, Real.norm_eq_abs, Real.toNNReal_of_nonneg hK, NNReal.coe_mk] using
    hLip.dist_le_mul x hx y hy

omit [NormedAddCommGroup H] [NormedSpace ℝ H] in
/-- A finite weighted sum of two effective-domain values is the cast of
the corresponding real weighted sum of their `toReal` values. -/
private lemma weighted_value_sum_eq_coe_two_points
    (f : H → Set.Ioi (⊥ : EReal))
    {x y : H} (hx : x ∈ effectiveDomain f) (hy : y ∈ effectiveDomain f) (α : ℝ) :
    (α : EReal) * (f x : EReal) + (1 - α : EReal) * (f y : EReal) =
      ((α * (f x : EReal).toReal + (1 - α) * (f y : EReal).toReal : ℝ) : EReal) := by
  -- Effective-domain membership lets us rewrite both endpoint values as real casts.
  have hx_top : (f x : EReal) ≠ ⊤ := ne_of_lt (mem_effectiveDomain_iff.mp hx)
  have hx_bot : (f x : EReal) ≠ ⊥ := by
    exact ne_of_gt (show (⊥ : EReal) < (f x : EReal) from (f x).2)
  have hy_top : (f y : EReal) ≠ ⊤ := ne_of_lt (mem_effectiveDomain_iff.mp hy)
  have hy_bot : (f y : EReal) ≠ ⊥ := by
    exact ne_of_gt (show (⊥ : EReal) < (f y : EReal) from (f y).2)
  rw [← EReal.coe_toReal hx_top hx_bot,
    show (1 - α : EReal) = ((1 - α : ℝ) : EReal) by
      rw [show (1 : EReal) = ((1 : ℝ) : EReal) by norm_num, ← EReal.coe_sub],
    ← EReal.coe_toReal hy_top hy_bot, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add]
  simp

omit [NormedSpace ℝ H] in
/-- A finite supremum on a ball gives effective-domain membership on that
whole ball. -/
private lemma finite_sup_ball_subset_effectiveDomain
    (f : H → Set.Ioi (⊥ : EReal))
    {x₀ : H} {ρ : ℝ}
    (hsup : sSup ((fun y ↦ (f y : EReal)) '' Metric.ball x₀ ρ) < ⊤) :
    Metric.ball x₀ ρ ⊆ effectiveDomain f := by
  intro u hu
  exact (mem_effectiveDomain_and_toReal_le_sSup_image_ball f hsup hu).1

omit [NormedSpace ℝ H] in
/-- A bounded real image on a ball contained in the effective domain gives a finite
extended-real supremum on that ball. -/
private lemma finite_sup_of_bounded_toReal_image_ball
    (f : H → Set.Ioi (⊥ : EReal))
    {x₀ : H} {ρ : ℝ}
    (hball_dom : Metric.ball x₀ ρ ⊆ effectiveDomain f)
    (hbounded : Bornology.IsBounded
      (((fun x ↦ (f x : EReal).toReal) '' Metric.ball x₀ ρ) : Set ℝ)) :
    sSup ((fun x ↦ (f x : EReal)) '' Metric.ball x₀ ρ) < ⊤ := by
  -- Extract a real upper bound for the bounded real image.
  rcases hbounded.bddAbove with ⟨M, hM⟩
  have hsSup_le :
      sSup ((fun x ↦ (f x : EReal)) '' Metric.ball x₀ ρ) ≤ (M : EReal) := by
    refine sSup_le ?_
    rintro _ ⟨x, hx, rfl⟩
    have hx_dom : x ∈ effectiveDomain f := hball_dom hx
    have hM_real :
        (f x : EReal).toReal ≤ M := by
      exact hM (Set.mem_image_of_mem (fun y ↦ (f y : EReal).toReal) hx)
    -- Rewrite the finite function value as a real cast and compare with the real upper bound.
    calc
      (f x : EReal) = (((f x : EReal).toReal : ℝ) : EReal) := by
        symm
        exact EReal.coe_toReal
          (ne_of_lt (mem_effectiveDomain_iff.mp hx_dom))
          (ne_of_gt (show (⊥ : EReal) < (f x : EReal) from (f x).2))
      _ ≤ (M : EReal) := by
        exact_mod_cast hM_real
  exact lt_of_le_of_lt hsSup_le (EReal.coe_lt_top M)

/-- A finite supremum on a ball gives continuity of the real-valued
representative at the center together with a domain ball. -/
private lemma continuousAt_of_finite_sup_ball
    (f : H → Set.Ioi (⊥ : EReal))
    (hconv : IsConvexOn f (effectiveDomain f))
    {x₀ : H} (hx₀ : x₀ ∈ effectiveDomain f)
    {ρ : ℝ} (hρ : 0 < ρ)
    (hsup : sSup ((fun y ↦ (f y : EReal)) '' Metric.ball x₀ ρ) < ⊤) :
    ∃ r > 0,
      Metric.ball x₀ r ⊆ effectiveDomain f ∧
        ContinuousAt (fun x ↦ (f x : EReal).toReal) x₀ := by
  let g : H → ℝ := fun x ↦ (f x : EReal).toReal
  let η : EReal := sSup ((fun y ↦ (f y : EReal)) '' Metric.ball x₀ ρ)
  let hball_dom : Metric.ball x₀ ρ ⊆ effectiveDomain f :=
    finite_sup_ball_subset_effectiveDomain f hsup
  have hx₀_ball : x₀ ∈ Metric.ball x₀ ρ := Metric.mem_ball_self hρ
  have hx₀_le_eta : (f x₀ : EReal).toReal ≤ η.toReal := by
    simpa [η] using
      (mem_effectiveDomain_and_toReal_le_sSup_image_ball f hsup hx₀_ball).2
  have hC_nonneg : 0 ≤ η.toReal - (f x₀ : EReal).toReal := by
    linarith
  refine ⟨ρ, hρ, hball_dom, ?_⟩
  -- The oscillation estimate gives an explicit continuity modulus.
  rw [Metric.continuousAt_iff]
  intro ε hε
  let α : ℝ := min (1 / 2) (ε / (2 * (η.toReal - (f x₀ : EReal).toReal + 1)))
  have hα0 : 0 < α := by
    dsimp [α]
    have hden : 0 < 2 * (η.toReal - (f x₀ : EReal).toReal + 1) := by
      positivity
    positivity
  have hα1 : α < 1 := by
    dsimp [α]
    have hhalf_lt_one : (1 / 2 : ℝ) < 1 := by norm_num
    exact lt_of_le_of_lt (min_le_left _ _) hhalf_lt_one
  refine ⟨α * ρ, mul_pos hα0 hρ, ?_⟩
  intro x hx
  have hx_small : x ∈ Metric.ball x₀ (α * ρ) := by simpa [Metric.mem_ball] using hx
  have hx_large : x ∈ Metric.ball x₀ ρ := by
    rw [Metric.mem_ball] at hx_small ⊢
    have hαρ_lt : α * ρ < ρ := by
      nlinarith [hα1, hρ]
    exact lt_of_lt_of_le hx_small hαρ_lt.le
  have hx_dom : x ∈ effectiveDomain f := hball_dom hx_large
  have hosc :
      |g x - g x₀| ≤ α * (η.toReal - (f x₀ : EReal).toReal) := by
    simpa [g, η] using
      abs_sub_toReal_le_of_sSup_ball f hconv hρ hx₀ hsup hα0 hα1 hx_small hx_dom
  have hα_le :
      α ≤ ε / (2 * (η.toReal - (f x₀ : EReal).toReal + 1)) := by
    dsimp [α]
    exact min_le_right _ _
  have hscale_le :
      α * (η.toReal - (f x₀ : EReal).toReal) ≤ ε / 2 := by
    have hgap_le :
        η.toReal - (f x₀ : EReal).toReal ≤ η.toReal - (f x₀ : EReal).toReal + 1 := by
      linarith
    have hstep1 :
        α * (η.toReal - (f x₀ : EReal).toReal) ≤
          α * (η.toReal - (f x₀ : EReal).toReal + 1) := by
      exact mul_le_mul_of_nonneg_left hgap_le hα0.le
    have hstep2 :
        α * (η.toReal - (f x₀ : EReal).toReal + 1) ≤
          (ε / (2 * (η.toReal - (f x₀ : EReal).toReal + 1))) *
            (η.toReal - (f x₀ : EReal).toReal + 1) := by
      have hgap1_nonneg : 0 ≤ η.toReal - (f x₀ : EReal).toReal + 1 := by linarith
      exact mul_le_mul_of_nonneg_right hα_le hgap1_nonneg
    have hden_nonzero : 2 * (η.toReal - (f x₀ : EReal).toReal + 1) ≠ 0 := by
      positivity
    calc
      α * (η.toReal - (f x₀ : EReal).toReal)
          ≤ α * (η.toReal - (f x₀ : EReal).toReal + 1) := hstep1
      _ ≤ (ε / (2 * (η.toReal - (f x₀ : EReal).toReal + 1))) *
            (η.toReal - (f x₀ : EReal).toReal + 1) := hstep2
      _ = ε / 2 := by
            field_simp [hden_nonzero]
  have hscale_lt : α * (η.toReal - (f x₀ : EReal).toReal) < ε := by
    linarith
  -- Convert the explicit oscillation estimate into the metric continuity bound.
  simpa [g, Real.dist_eq] using lt_of_le_of_lt hosc hscale_lt

/-- A finite supremum at one center transports to a smaller finite
supremum ball around any interior point of the effective domain. -/
private lemma transport_finite_sup_ball_to_interior_point
    (f : H → Set.Ioi (⊥ : EReal))
    (hconv : IsConvexOn f (effectiveDomain f))
    {x₀ : H} {ρ : ℝ} (hρ : 0 < ρ)
    (hsup₀ : sSup ((fun y ↦ (f y : EReal)) '' Metric.ball x₀ ρ) < ⊤)
    {x : H} (hx : x ∈ interior (effectiveDomain f)) :
    ∃ r > 0, sSup ((fun z ↦ (f z : EReal)) '' Metric.ball x r) < ⊤ := by
  let η : EReal := sSup ((fun y ↦ (f y : EReal)) '' Metric.ball x₀ ρ)
  let hball₀_dom : Metric.ball x₀ ρ ⊆ effectiveDomain f :=
    finite_sup_ball_subset_effectiveDomain f hsup₀
  by_cases hxx₀ : x = x₀
  · -- At the original center we can reuse the given finite-sup ball directly.
    subst hxx₀
    exact ⟨ρ, hρ, hsup₀⟩
  · have hx_dom : x ∈ effectiveDomain f := interior_subset hx
    rcases Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx) with ⟨γ, hγ, hγball⟩
    let γ' : ℝ := γ / 2
    have hγ'_pos : 0 < γ' := by
      dsimp [γ']
      positivity
    let d : ℝ := ‖x - x₀‖
    have hd_pos : 0 < d := by
      dsimp [d]
      simpa [norm_pos_iff] using sub_ne_zero.mpr hxx₀
    let α : ℝ := γ' / (γ' + d)
    have hα0 : 0 < α := by
      dsimp [α]
      positivity
    have hα1 : α < 1 := by
      -- The transport coefficient lies strictly between `0` and `1`.
      dsimp [α]
      have hsum_pos : 0 < γ' + d := by
        positivity
      refine (div_lt_one hsum_pos).2 ?_
      linarith
    let y : H := x₀ + (1 / (1 - α)) • (x - x₀)
    have hy_ball : y ∈ Metric.ball x γ := by
      -- Choose the extrapolated point strictly inside the interior-domain ball.
      rw [Metric.mem_ball, dist_eq_norm]
      have hy_sub : y - x = (α / (1 - α)) • (x - x₀) := by
        dsimp [y]
        have hsub : x₀ + (1 / (1 - α)) • (x - x₀) - x =
            ((1 / (1 - α)) - 1) • (x - x₀) := by
          module
        rw [hsub]
        congr 1
        field_simp [sub_ne_zero.mpr (ne_of_gt hα1)]
        ring
      rw [hy_sub, norm_smul]
      have hcoeff_nonneg : 0 ≤ α / (1 - α) := by
        have h1α_pos : 0 < 1 - α := by
          linarith
        exact div_nonneg hα0.le h1α_pos.le
      rw [Real.norm_of_nonneg hcoeff_nonneg]
      have hcoeff_eq : (α / (1 - α)) * d = γ' := by
        have h1α_ne : 1 - α ≠ 0 := sub_ne_zero.mpr (ne_of_gt hα1)
        have hd_ne : d ≠ 0 := ne_of_gt hd_pos
        dsimp [α, γ']
        field_simp [h1α_ne, hd_ne]
        ring
      have hγ'_lt_γ : γ' < γ := by
        dsimp [γ']
        linarith
      calc
        (α / (1 - α)) * ‖x - x₀‖ = γ' := by
          simpa [d] using hcoeff_eq
        _ < γ := hγ'_lt_γ
    have hy_dom : y ∈ effectiveDomain f := hγball hy_ball
    let r : ℝ := α * ρ
    have hr_pos : 0 < r := by
      dsimp [r]
      positivity
    refine ⟨r, hr_pos, ?_⟩
    let B : EReal :=
      ((α * η.toReal + (1 - α) * (f y : EReal).toReal : ℝ) : EReal)
    have hsSup_le : sSup ((fun z ↦ (f z : EReal)) '' Metric.ball x r) ≤ B := by
      refine sSup_le ?_
      rintro _ ⟨z, hz, rfl⟩
      let w : H := x₀ + α⁻¹ • (z - x)
      have hw_ball : w ∈ Metric.ball x₀ ρ := by
        -- The transported point lands back in the original finite-sup ball.
        rw [Metric.mem_ball, dist_eq_norm]
        have hw_sub : w - x₀ = α⁻¹ • (z - x) := by
          dsimp [w]
          abel_nf
        rw [hw_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hα0.le)]
        have hz_norm : ‖z - x‖ < α * ρ := by
          simpa [Metric.mem_ball, dist_eq_norm, r] using hz
        have hscale :
            α⁻¹ * ‖z - x‖ < α⁻¹ * (α * ρ) := by
          exact mul_lt_mul_of_pos_left hz_norm (inv_pos.mpr hα0)
        calc
          α⁻¹ * ‖z - x‖ < α⁻¹ * (α * ρ) := hscale
          _ = ρ := by
                field_simp [hα0.ne']
      have hw_dom : w ∈ effectiveDomain f := hball₀_dom hw_ball
      have hz_eq : z = α • w + (1 - α) • y := by
        -- Express `z` as a convex combination of `w` and `y`.
        have hz_eq' : α • w + (1 - α) • y = z := by
          dsimp [w, y]
          rw [smul_add, smul_add, smul_smul, smul_smul]
          have hαinv : α * α⁻¹ = 1 := by
            field_simp [hα0.ne']
          have h1αinv : (1 - α) * (1 / (1 - α)) = 1 := by
            have h1α_ne : 1 - α ≠ 0 := sub_ne_zero.mpr (ne_of_gt hα1)
            field_simp [h1α_ne]
          rw [hαinv, h1αinv, one_smul, one_smul]
          module
        exact hz_eq'.symm
      have hineq :
          (f z : EReal) ≤
            (α : EReal) * (f w : EReal) + (1 - α : EReal) * (f y : EReal) := by
        -- Convexity compares `f z` with the values at the transported endpoints.
        simpa [hz_eq] using IsConvexOn.ineq hconv hw_dom hy_dom hα0 hα1
      have hw_le : (f w : EReal).toReal ≤ η.toReal := by
        simpa [η] using
          (mem_effectiveDomain_and_toReal_le_sSup_image_ball f hsup₀ hw_ball).2
      have hright_le :
          (α : EReal) * (f w : EReal) + (1 - α : EReal) * (f y : EReal) ≤ B := by
        dsimp [B]
        rw [weighted_value_sum_eq_coe_two_points f hw_dom hy_dom α]
        exact_mod_cast
          add_le_add
            (mul_le_mul_of_nonneg_left hw_le hα0.le)
            (le_rfl : (1 - α) * (f y : EReal).toReal ≤ (1 - α) * (f y : EReal).toReal)
      exact le_trans hineq hright_le
    exact lt_of_le_of_lt hsSup_le (by
      dsimp [B]
      exact EReal.coe_lt_top _)

/-- For a Jensen-convex `]-∞,+∞]`-valued function at a point `x₀` of its effective
domain, the following are equivalent: local Lipschitz continuity of the real-valued representative
near `x₀`, continuity at `x₀`, boundedness of the real image near `x₀`, and finiteness of the
extended-real supremum on an open ball around `x₀`. The first three conditions require a
positive-radius open ball contained in the effective domain. -/
-- A finite supremum controls local oscillation, and the bounded-image estimate gives a
-- Lipschitz bound on a smaller ball.
theorem tfae_toReal_at
    (f : H → Set.Ioi (⊥ : EReal))
    (hconv : IsConvexOn f (effectiveDomain f))
    {x₀ : H} (hx₀ : x₀ ∈ effectiveDomain f) :
    List.TFAE
      [∃ β : NNReal, ∃ ρ > 0,
          Metric.ball x₀ ρ ⊆ effectiveDomain f ∧
            LipschitzOnWith β (fun x ↦ (f x : EReal).toReal) (Metric.ball x₀ ρ),
        ∃ ρ > 0,
          Metric.ball x₀ ρ ⊆ effectiveDomain f ∧
            ContinuousAt (fun x ↦ (f x : EReal).toReal) x₀,
        ∃ ρ > 0, Metric.ball x₀ ρ ⊆ effectiveDomain f ∧
          Bornology.IsBounded (((fun x ↦ (f x : EReal).toReal) '' Metric.ball x₀ ρ) : Set ℝ),
        ∃ ρ > 0, sSup ((fun x ↦ (f x : EReal)) '' Metric.ball x₀ ρ) < ⊤] := by
  tfae_have 1 → 2 := by
    rintro ⟨β, ρ, hρ, hball_dom, hlip⟩
    refine ⟨ρ, hρ, hball_dom, ?_⟩
    -- A Lipschitz map on a neighborhood ball is continuous at the center.
    exact hlip.continuousOn.continuousAt (Metric.ball_mem_nhds x₀ hρ)
  tfae_have 2 → 3 := by
    rintro ⟨ρ, hρ, hball_dom, hcont⟩
    rw [Metric.continuousAt_iff] at hcont
    obtain ⟨δ, hδ, hδprop⟩ := hcont 1 zero_lt_one
    let r : ℝ := min ρ δ
    have hr_pos : 0 < r := by
      dsimp [r]
      exact lt_min hρ hδ
    refine ⟨r, hr_pos, ?_⟩
    constructor
    · intro x hx
      apply hball_dom
      rw [Metric.mem_ball] at hx ⊢
      exact lt_of_lt_of_le hx (min_le_left _ _)
    · have himage_subset :
          ((fun x ↦ (f x : EReal).toReal) '' Metric.ball x₀ r) ⊆
            Set.Icc ((f x₀ : EReal).toReal - 1) ((f x₀ : EReal).toReal + 1) := by
        rintro _ ⟨x, hx, rfl⟩
        have hxδ : dist x x₀ < δ := by
          rw [Metric.mem_ball] at hx
          exact lt_of_lt_of_le hx (min_le_right _ _)
        have hdist : dist ((f x : EReal).toReal) ((f x₀ : EReal).toReal) < 1 := hδprop hxδ
        have habs := abs_lt.mp hdist
        constructor <;> linarith
      -- The image lies in a bounded real interval around the center value.
      exact (Metric.isBounded_Icc _ _).subset himage_subset
  tfae_have 3 → 4 := by
    rintro ⟨ρ, hρ, hball_dom, hbounded⟩
    refine ⟨ρ, hρ, ?_⟩
    -- A bounded real image gives a finite `EReal` supremum on the same ball.
    exact finite_sup_of_bounded_toReal_image_ball f hball_dom hbounded
  tfae_have 4 → 2 := by
    rintro ⟨ρ, hρ, hsup⟩
    -- The finite-supremum bound controls the oscillation on smaller balls, hence continuity at the center.
    exact continuousAt_of_finite_sup_ball f hconv hx₀ hρ hsup
  tfae_have 3 → 1 := by
    rintro ⟨ρ, hρ, hball_dom, hbounded⟩
    let K : ℝ :=
      Metric.diam (((fun z ↦ (f z : EReal).toReal) '' Metric.ball x₀ ρ) : Set ℝ) / (ρ / 2)
    have hhalf : 0 < ρ / 2 := by positivity
    have htwo : 2 * (ρ / 2) = ρ := by ring
    have hsmall_dom : Metric.ball x₀ (ρ / 2) ⊆ effectiveDomain f := by
      intro x hx
      apply hball_dom
      rw [Metric.mem_ball] at hx ⊢
      linarith
    refine ⟨Real.toNNReal K, ρ / 2, hhalf, hsmall_dom, ?_⟩
    have hK_nonneg : 0 ≤ K := by
      dsimp [K]
      positivity
    have hball_dom' : Metric.ball x₀ (2 * (ρ / 2)) ⊆ effectiveDomain f := by
      simpa [htwo] using hball_dom
    have hbounded' :
        Bornology.IsBounded
          (((fun z ↦ (f z : EReal).toReal) '' Metric.ball x₀ (2 * (ρ / 2))) : Set ℝ) := by
      simpa [htwo] using hbounded
    -- The diameter bound gives the Lipschitz estimate on the half-radius ball.
    refine LipschitzOnWith.of_dist_le' ?_
    intro x hx y hy
    have hx_dom : x ∈ effectiveDomain f := hsmall_dom hx
    have hy_dom : y ∈ effectiveDomain f := hsmall_dom hy
    have hgap :
        |((f x : EReal).toReal - (f y : EReal).toReal)| ≤ K * ‖x - y‖ := by
      simpa [K, htwo] using
        abs_sub_toReal_le_diam_image_div_mul_norm
          f hconv hhalf hx₀ hball_dom' hbounded' hx hy hx_dom hy_dom
    simpa [Real.toNNReal_of_nonneg hK_nonneg, dist_eq_norm, Real.norm_eq_abs, K] using hgap
  tfae_finish

/-- If a Jensen-convex `]-∞,+∞]`-valued function has finite supremum on some open ball
of positive radius around `x₀`, then every interior point of its effective domain admits a
positive-radius open ball contained in the effective domain on which the real-valued
representative is Lipschitz. -/
-- Transport a bounded-above ball near `x₀` to each interior point by convexity, then apply
-- the pointwise equivalence there.
theorem exists_lipschitzOnWith_toReal_ball_of_sSup_lt_top
    (f : H → Set.Ioi (⊥ : EReal))
    (hconv : IsConvexOn f (effectiveDomain f))
    {x₀ : H} :
    (∃ ρ > 0, sSup ((fun x ↦ (f x : EReal)) '' Metric.ball x₀ ρ) < ⊤) →
      ∀ x ∈ interior (effectiveDomain f),
        ∃ β : NNReal, ∃ ρ > 0,
          Metric.ball x ρ ⊆ effectiveDomain f ∧
            LipschitzOnWith β (fun y ↦ (f y : EReal).toReal) (Metric.ball x ρ) := by
  intro hsup₀ x hx
  obtain ⟨ρ, hρ, hsupρ⟩ := hsup₀
  have hx_dom : x ∈ effectiveDomain f := interior_subset hx
  have htfae :=
    tfae_toReal_at
      f hconv (x₀ := x) hx_dom
  obtain ⟨r, hr, hsupx⟩ :=
    transport_finite_sup_ball_to_interior_point f hconv hρ hsupρ hx
  -- Use the finite-supremum condition at the interior point to obtain the Lipschitz bound.
  have hfour : ∃ ρ > 0, sSup ((fun y ↦ (f y : EReal)) '' Metric.ball x ρ) < ⊤ := ⟨r, hr, hsupx⟩
  exact (List.TFAE.out htfae 3 0).mp hfour

/-- A `]-∞,+∞]`-valued function on a real normed space that is Jensen convex on its effective
domain and bounded above by a real number on a positive-radius open ball has a real-height
epigraph with nonempty interior. -/
theorem IsConvexOn.interior_realEpigraph_nonempty_of_le_on_ball
    {f : H → Set.Ioi (⊥ : EReal)} {x : H} {δ M : ℝ}
    (hconv : IsConvexOn f (effectiveDomain f)) (hδ : 0 < δ)
    (hM : ∀ y ∈ Metric.ball x δ, (f y : EReal) ≤ (M : EReal)) :
    (interior (_root_.realEpigraph (fun y : H ↦ (f y : EReal)))).Nonempty := by
  have hx : x ∈ effectiveDomain f :=
    center_mem_effectiveDomain_of_boundedAbove_ball hδ hM
  have htfae :=
    tfae_toReal_at
      f hconv (x₀ := x) hx
  have hfour : ∃ ρ > 0, sSup ((fun y ↦ (f y : EReal)) '' Metric.ball x ρ) < ⊤ := by
    -- The bounded-above hypothesis provides the clause-(4) input at the same center and radius.
    exact ⟨δ, hδ, finite_sup_ball_lt_top_of_boundedAbove_ball hM⟩
  obtain ⟨β, r, hr, hball_dom, hLip⟩ := (List.TFAE.out htfae 3 0).mp hfour
  -- The local Lipschitz estimate creates a full product ball above the graph.
  exact interior_epigraph_nonempty_of_local_lipschitz hr hball_dom hLip

end ERealFunction

/-- The real-valued restriction of a proper convex function is Lipschitz on every closed
bounded subset of the relative interior of its effective domain in Euclidean coordinates. -/
theorem ProperConvexFunctionOn.lipschitzRelativeTo_toReal_on_ri
    {n : ℕ} {f : (Fin n → Real) → EReal}
    (hf : ProperConvexFunctionOn (Set.univ : Set (Fin n → Real)) f)
    {S : Set (EuclideanSpace Real (Fin n))} (hSclosed : IsClosed S)
    (hSbdd : Bornology.IsBounded S)
    (hSsubset :
      S ⊆
        euclideanRelativeInterior n
          ((fun x : EuclideanSpace Real (Fin n) => (x : Fin n → Real)) ⁻¹'
            effectiveDomain (Set.univ : Set (Fin n → Real)) f)) :
    Function.LipschitzRelativeTo
        (fun x : EuclideanSpace Real (Fin n) => EReal.toReal (f (x : Fin n → Real))) S := by
  let A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] (Fin n → ℝ) :=
    (EuclideanSpace.equiv (Fin n) ℝ).toLinearMap
  have hdom : effectiveDomain Set.univ f = effective_domain f := by
    ext x
    simp [effectiveDomain_eq]
  have hconv := convexOn_toReal_of_is_convex_function
    ((convexFunctionOn_univ_iff_is_convex_function f).mp hf.1)
    (fun x _ => hf.2.2 x (Set.mem_univ x))
  rw [← hdom] at hconv
  rw [euclideanRelativeInterior_eq_intrinsicInterior] at hSsubset
  exact LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (Metric.isCompact_of_isClosed_isBounded hSclosed hSbdd)
    ((hconv.comp_linearMap A).locallyLipschitzOn_intrinsicInterior.mono hSsubset)


/-- A real-valued convex function on a finite-dimensional real normed space is uniformly
continuous and Lipschitz on each bounded subset. -/
theorem ConvexOn.uniformContinuousOn_and_lipschitzRelativeTo_of_bounded
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f) (S : Set E) (hS : Bornology.IsBounded S) :
    UniformContinuousOn f S ∧ Function.LipschitzRelativeTo f S := by
  have hlocal : LocallyLipschitzOn (Set.univ : Set E) f := by
    simpa only [interior_univ] using hf.locallyLipschitzOn_interior
  have hcompact : IsCompact (closure S) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure hS.closure
  have hLip : Function.LipschitzRelativeTo f (closure S) :=
    LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hcompact (hlocal.mono (Set.subset_univ _))
  have hS' := hLip.mono subset_closure
  exact ⟨hS'.uniformContinuousOn, hS'⟩
