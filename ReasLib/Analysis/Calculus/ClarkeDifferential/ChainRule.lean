/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Calculus.ClarkeDifferential
import ReasLib.Analysis.LocallyConvex.WeakDual
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import ReasLib.Analysis.Convex.StrongDualSubdifferential
import ReasLib.Analysis.Calculus.ClarkeDifferential.ContDiff
import ReasLib.Analysis.Calculus.ClarkeDifferential.Convex
import ReasLib.Analysis.Convex.Lipschitz
public import Mathlib.Analysis.Convex.Topology
import ReasLib.Analysis.InnerProductSpace.CoordinateLipschitz
public import Mathlib.Analysis.InnerProductSpace.PiL2
import ReasLib.Analysis.InnerProductSpace.EuclideanSpace.Coordinates
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A Clarke chain rule for locally Lipschitz compositions

For a real-valued outer function and a finite-dimensional inner map, local
Lipschitz bounds on the outer function and each inner coordinate give a
chain-rule inclusion. In the weak dual, the Clarke differential of the
composition is contained in the weak-* closed convex hull of sums of inner
coordinate subgradients weighted by the coordinates of a single outer subgradient.

For a continuously differentiable inner map and a convex outer function,
the generators are the outer convex subgradients precomposed with the
derivative of the inner map.
-/

public section

noncomputable section

open Filter
open scoped BigOperators ClarkeDifferential ClarkeDirectionalDerivative Pointwise Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {n : ℕ}

/-- The chain-rule generator set consists of the weak-* images
of sums `∑ i, α_i • ξ_i` with `α ∈ ∂ᶜ g(h x)` and `ξ_i ∈ ∂ᶜ h_i(x)`, where
`α_i` is the value of `α` on the `i`-th standard basis vector. -/
@[expose] def clarkeChainRuleGeneratorSet
    (g : EuclideanSpace ℝ (Fin n) → ℝ) (h : E → EuclideanSpace ℝ (Fin n)) (x : E) :
    Set (WeakDual ℝ E) :=
  ((fun p : StrongDual ℝ (EuclideanSpace ℝ (Fin n)) × (Fin n → StrongDual ℝ E) ↦
      (StrongDual.toWeakDual
        (∑ i : Fin n, (p.1 (EuclideanSpace.single i (1 : ℝ))) • p.2 i) :
          (WeakDual ℝ E))) ''
    {p : StrongDual ℝ (EuclideanSpace ℝ (Fin n)) × (Fin n → StrongDual ℝ E) |
      p.1 ∈ (∂ᶜ g) (h x) ∧
        ∀ i : Fin n, p.2 i ∈ (∂ᶜ (fun y ↦ h y i)) x})

/-- A weak-dual functional belongs to the chain-rule generator set exactly when it is
the weak-dual image of a sum of coordinate Clarke subgradients weighted by the
standard-basis evaluations of one outer Clarke subgradient. -/
theorem mem_clarkeChainRuleGeneratorSet
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {h : E → EuclideanSpace ℝ (Fin n)} {x : E}
    {η : WeakDual ℝ E} :
    η ∈ clarkeChainRuleGeneratorSet g h x ↔
      ∃ α ∈ (∂ᶜ g) (h x), ∃ ξ : Fin n → StrongDual ℝ E,
        (∀ i, ξ i ∈ (∂ᶜ (fun y ↦ h y i)) x) ∧
          StrongDual.toWeakDual (∑ i, (α (EuclideanSpace.single i (1 : ℝ))) • ξ i) = η := by
  constructor
  · rintro ⟨⟨α, ξ⟩, ⟨hα, hξ⟩, hη⟩
    exact ⟨α, hα, ξ, hξ, hη⟩
  · rintro ⟨α, hα, ξ, hξ, hη⟩
    exact ⟨(α, ξ), ⟨hα, hξ⟩, hη⟩

/-- For a continuously differentiable inner map with Euclidean codomain and a convex
outer function, the Clarke chain-rule generators are precisely the weak-dual images
of the outer subgradients precomposed with the derivative of the inner map. -/
theorem clarkeChainRuleGeneratorSet_eq_image_comp_subdifferential
    (g : EuclideanSpace ℝ (Fin n) → ℝ) (h : E → EuclideanSpace ℝ (Fin n)) (x : E)
    (hh : ContDiff ℝ 1 h) (hg : ConvexOn ℝ Set.univ g) :
    clarkeChainRuleGeneratorSet g h x =
      StrongDual.toWeakDual ''
        ((fun lam : StrongDual ℝ (EuclideanSpace ℝ (Fin n)) ↦
          lam.comp (fderiv ℝ h x)) '' subdifferentialAt g (h x)) := by
  let A : E →L[ℝ] EuclideanSpace ℝ (Fin n) := fderiv ℝ h x
  have h_outer_local :
      LocallyLipschitzAt g (h x) :=
    convexOn_univ_locallyLipschitzAt
      g (h x) hg
  have h_outer_clarke :
      (∂ᶜ g) (h x) =
        subdifferentialAt g (h x) :=
    clarkeDifferential_eq_subdifferential_of_convexOn_of_locallyLipschitzAt
      g (h x)
      hg h_outer_local
  have h_component_contDiff :
      ∀ i : Fin n, ContDiff ℝ 1 (fun y : E ↦ h y i) := by
    intro i
    exact ((contDiff_piLp (p := (2 : ENNReal))).1 hh) i
  have h_component_eval :
      ∀ i : Fin n, ∀ d : E,
        fderiv ℝ (fun y : E ↦ h y i) x d = (A d) i := by
    intro i d
    have h_diff : DifferentiableAt ℝ h x :=
      hh.contDiffAt.differentiableAt
        (by norm_num : (1 : WithTop ℕ∞) ≠ 0)
    have hA : HasFDerivAt h A x := by
      simpa [A] using h_diff.hasFDerivAt
    let projCoord : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj i).comp
        ((PiLp.continuousLinearEquiv (p := (2 : ENNReal)) ℝ
          (fun _ : Fin n ↦ ℝ)).toContinuousLinearMap)
    have hproj :
        HasFDerivAt (fun y : E ↦ h y i)
          (projCoord.comp A) x := by
      have hcoord_fun :
          (fun y : E ↦ h y i) =
            fun y : E ↦ projCoord (h y) := by
        funext y
        simp [projCoord]
      rw [hcoord_fun]
      exact projCoord.hasFDerivAt.comp x hA
    have hAi := congrArg (fun T ↦ T d) hproj.fderiv
    simpa [projCoord, ContinuousLinearMap.comp_apply] using hAi
  ext η
  constructor
  · rw [mem_clarkeChainRuleGeneratorSet]
    rintro ⟨lamStar, hlam_clarke, ξ, hξ, rfl⟩
    have hlam_sub : lamStar ∈ subdifferentialAt g (h x) := by
      rwa [h_outer_clarke] at hlam_clarke
    have hξ_eval :
        ∀ i : Fin n, ∀ d : E, ξ i d = (A d) i := by
      intro i d
      have hξi :
          ξ i = fderiv ℝ (fun y : E ↦ h y i) x := by
        exact (mem_clarkeDifferential_iff_eq_fderiv_of_contDiff
          (fun y : E ↦ h y i) x (ξ i) (h_component_contDiff i)).mp (hξ i)
      have hξid := congrArg (fun T : E →L[ℝ] ℝ ↦ T d) hξi
      simpa [h_component_eval i d] using hξid
    refine ⟨lamStar.comp A, ⟨lamStar, hlam_sub, rfl⟩, ?_⟩
    exact (StrongDual.toWeakDual_inj _ _).2 <| by
      ext d
      let ev : StrongDual ℝ E →ₗ[ℝ] ℝ :=
        { toFun := fun ζ ↦ ζ d
          map_add' := by intro ζ₁ ζ₂; rfl
          map_smul' := by intro c ζ; rfl }
      calc
        (lamStar.comp A) d = lamStar (A d) := rfl
        _ = ∑ i : Fin n, (lamStar (EuclideanSpace.single i (1 : ℝ))) * (A d) i := by
              simpa [A, mul_comm] using
                EuclideanSpace.dual_apply_eq_sum_mul_single lamStar.toLinearMap (A d)
        _ = ∑ i : Fin n, ev ((lamStar (EuclideanSpace.single i (1 : ℝ))) • ξ i) := by
              refine Finset.sum_congr rfl ?_
              intro i hi
              simp [ev, hξ_eval i d]
        _ = (∑ i : Fin n, (lamStar (EuclideanSpace.single i (1 : ℝ))) • ξ i) d := by
              change ∑ i : Fin n, ev ((lamStar (EuclideanSpace.single i (1 : ℝ))) • ξ i) =
                ev (∑ i : Fin n, (lamStar (EuclideanSpace.single i (1 : ℝ))) • ξ i)
              symm
              rw [map_sum]
  · rintro ⟨η, ⟨lamStar, hlam_sub, rfl⟩, rfl⟩
    have hlam_clarke : lamStar ∈ (∂ᶜ g) (h x) := by
      rwa [h_outer_clarke]
    let ξ : Fin n → StrongDual ℝ E :=
      fun i ↦ fderiv ℝ (fun y : E ↦ h y i) x
    have hξ :
        ∀ i : Fin n, ξ i ∈ (∂ᶜ (fun y : E ↦ h y i)) x := by
      intro i
      exact (mem_clarkeDifferential_iff_eq_fderiv_of_contDiff
        (fun y : E ↦ h y i) x (ξ i) (h_component_contDiff i)).2 rfl
    refine mem_clarkeChainRuleGeneratorSet.mpr ⟨lamStar, hlam_clarke, ξ, hξ, ?_⟩
    exact (StrongDual.toWeakDual_inj _ _).2 <| by
      ext d
      let ev : StrongDual ℝ E →ₗ[ℝ] ℝ :=
        { toFun := fun ζ ↦ ζ d
          map_add' := by intro ζ₁ ζ₂; rfl
          map_smul' := by intro c ζ; rfl }
      calc
        (∑ i : Fin n, (lamStar (EuclideanSpace.single i (1 : ℝ))) • ξ i) d
            = ∑ i : Fin n, ev ((lamStar (EuclideanSpace.single i (1 : ℝ))) • ξ i) := by
                change ev (∑ i : Fin n, (lamStar (EuclideanSpace.single i (1 : ℝ))) • ξ i) =
                  ∑ i : Fin n, ev ((lamStar (EuclideanSpace.single i (1 : ℝ))) • ξ i)
                rw [map_sum]
        _ = ∑ i : Fin n, (lamStar (EuclideanSpace.single i (1 : ℝ))) * (A d) i := by
              refine Finset.sum_congr rfl ?_
              intro i hi
              simp [ev, ξ, h_component_eval i d]
        _ = lamStar (A d) := by
              simpa [A, mul_comm] using
                (EuclideanSpace.dual_apply_eq_sum_mul_single lamStar.toLinearMap (A d)).symm
        _ = (lamStar.comp A) d := rfl

/-- The Euclidean vector whose coordinates are the real-valued Clarke directional derivatives
of the components of `h` at `x` in direction `d`. -/
private def componentClarkeVector (h : E → EuclideanSpace ℝ (Fin n)) (x d : E) :
    EuclideanSpace ℝ (Fin n) :=
  ∑ i : Fin n, clarkeDirectionalDerivReal (fun y ↦ h y i) x d • EuclideanSpace.single i (1 : ℝ)

/-- The `i`-th coordinate of the component Clarke vector is the
Clarke directional derivative of the `i`-th component. -/
@[simp] private lemma componentClarkeVector_apply
    (h : E → EuclideanSpace ℝ (Fin n)) (x d : E) (i : Fin n) :
    componentClarkeVector h x d i =
      clarkeDirectionalDerivReal (fun y ↦ h y i) x d := by
  -- Read the standard-basis expansion coordinatewise.
  let c : Fin n → ℝ := fun j ↦ clarkeDirectionalDerivReal (fun y ↦ h y j) x d
  have hsum : ∑ j : Fin n, c j • Pi.single j (1 : ℝ) = c := by
    simpa using (Module.Basis.sum_repr (b := Pi.basisFun ℝ (Fin n)) c)
  have hi' := congrArg (fun u : Fin n → ℝ ↦ u i) hsum
  simpa [c, componentClarkeVector, PiLp.ofLp_single] using hi'

/-- Every direction `d` admits a generator whose evaluation at
`d` realizes the outer Clarke support value on the vector of componentwise support values. -/
private lemma exists_mem_chainRule_generator_eval_eq
    (g : EuclideanSpace ℝ (Fin n) → ℝ) (h : E → EuclideanSpace ℝ (Fin n)) (x d : E)
    (h_local_h : ∀ i : Fin n, LocallyLipschitzAt (fun y ↦ h y i) x)
    (h_local_g : LocallyLipschitzAt g (h x)) :
    ∃ η ∈ clarkeChainRuleGeneratorSet g h x,
      η d = clarkeDirectionalDerivReal g (h x)
        (componentClarkeVector h x d) := by
  classical
  let v : EuclideanSpace ℝ (Fin n) := componentClarkeVector h x d
  obtain ⟨α, hαmem, hαeval⟩ :=
    (isGreatest_eval_clarkeDifferential
      g (h x) v h_local_g).1
  have hcoord :
      ∀ i : Fin n,
        ∃ ξ : StrongDual ℝ E,
          ξ ∈ (∂ᶜ (fun y ↦ h y i)) x ∧
            ξ d = clarkeDirectionalDerivReal (fun y ↦ h y i) x d := by
    intro i
    exact
      (isGreatest_eval_clarkeDifferential
        (fun y ↦ h y i) x d (h_local_h i)).1
  choose ξ hξmem hξeval using hcoord
  refine ⟨StrongDual.toWeakDual (∑ i : Fin n, (α (EuclideanSpace.single i (1 : ℝ))) • ξ i), ?_, ?_⟩
  · -- Package the maximizing outer subgradient and the maximizing coordinate subgradients into
    -- one point of the displayed generator image.
    refine ⟨(α, ξ), ?_, rfl⟩
    exact ⟨hαmem, hξmem⟩
  · -- Evaluate the packaged witness in direction `d` and rewrite it as the outer support value.
    calc
      (StrongDual.toWeakDual (∑ i : Fin n, (α (EuclideanSpace.single i (1 : ℝ))) • ξ i)) d
          = (∑ i : Fin n, (α (EuclideanSpace.single i (1 : ℝ))) • ξ i) d := by
              rfl
      _ = ∑ i : Fin n,
            ((α (EuclideanSpace.single i (1 : ℝ))) • ξ i) d := by
            let ev : StrongDual ℝ E →ₗ[ℝ] ℝ :=
              { toFun := fun ζ ↦ ζ d
                map_add' := by intro ζ₁ ζ₂; rfl
                map_smul' := by intro a ζ; rfl }
            change ev (∑ i : Fin n, (α (EuclideanSpace.single i (1 : ℝ))) • ξ i) =
              ∑ i : Fin n, ev ((α (EuclideanSpace.single i (1 : ℝ))) • ξ i)
            rw [map_sum]
      _ = ∑ i : Fin n,
            (α (EuclideanSpace.single i (1 : ℝ))) *
              clarkeDirectionalDerivReal (fun y ↦ h y i) x d := by
            refine Finset.sum_congr rfl ?_
            intro i hi
            simp [hξeval i]
      _ = α v := by
            symm
            simpa [v, mul_comm] using EuclideanSpace.dual_apply_eq_sum_mul_single α.toLinearMap v
      _ = clarkeDirectionalDerivReal g (h x) v := hαeval

/-- The exact componentwise quotient vector of `h` along the
nearby pair `p = (y, t)` in direction `d`. -/
private def exactComponentQuotientVector
    (h : E → EuclideanSpace ℝ (Fin n)) (d : E) (p : E × ℝ) : EuclideanSpace ℝ (Fin n) :=
  ∑ i : Fin n,
    (((h (p.1 + p.2 • d) i - h p.1 i) / p.2) : ℝ) • EuclideanSpace.single i (1 : ℝ)

/-- The `i`-th coordinate of the exact quotient vector is the
corresponding scalar difference quotient. -/
@[simp] private lemma exactComponentQuotientVector_apply
    (h : E → EuclideanSpace ℝ (Fin n)) (d : E) (p : E × ℝ) (i : Fin n) :
    exactComponentQuotientVector h d p i =
      (h (p.1 + p.2 • d) i - h p.1 i) / p.2 := by
  let c : Fin n → ℝ := fun j ↦ (h (p.1 + p.2 • d) j - h p.1 j) / p.2
  have hsum : ∑ j : Fin n, c j • Pi.single j (1 : ℝ) = c := by
    simpa using (Module.Basis.sum_repr (b := Pi.basisFun ℝ (Fin n)) c)
  have hi' := congrArg (fun u : Fin n → ℝ ↦ u i) hsum
  simpa [c, exactComponentQuotientVector, PiLp.ofLp_single] using hi'

/-- Negating `h` negates each exact component quotient. -/
@[simp] private lemma exactComponentQuotientVector_neg_apply
    (h : E → EuclideanSpace ℝ (Fin n)) (d : E) (p : E × ℝ) (i : Fin n) :
    exactComponentQuotientVector (fun y ↦ -h y) d p i =
      -exactComponentQuotientVector h d p i := by
  simp [exactComponentQuotientVector_apply]
  ring

/-- Along any nearby positive-time sequence converging to
`(x, 0)`, a strict upper real cutoff for one component Clarke derivative forces the matching exact
component quotients below the same cutoff eventually. -/
private lemma component_exactQuotient_eventually_le_of_lt_bound
    (h : E → EuclideanSpace ℝ (Fin n)) (x d : E) (i : Fin n)
    (h_local_i : LocallyLipschitzAt (fun y ↦ h y i) x)
    {y : ℕ → E} {t : ℕ → ℝ} {b : ℝ}
    (hy : Filter.Tendsto y Filter.atTop (nhds x))
    (ht : Filter.Tendsto t Filter.atTop (nhds 0))
    (ht_pos : ∀ k : ℕ, 0 < t k)
    (hb : clarkeDirectionalDerivReal (fun z ↦ h z i) x d < b) :
    ∀ᶠ k in Filter.atTop,
      exactComponentQuotientVector h d (y k, t k) i ≤ b := by
  have hbE : (fun z ↦ h z i)ᵒ(x; d) < ((b : ℝ) : EReal) := by
    -- Rewrite the scalar Clarke derivative cutoff into the canonical `EReal` form expected by
    -- the closed-ball quotient lemma.
    rw [← coe_clarkeDirectionalDerivReal_of_locallyLipschitzAt (fun z ↦ h z i) x d h_local_i]
    exact_mod_cast hb
  obtain ⟨ρ, hρ, hρbound⟩ :=
    clarkeQuotient_eventually_le_of_lt_bound (f := fun z ↦ h z i) (x := x) (d := d) hbE
  have hpair :
      Filter.Tendsto (fun k : ℕ ↦ ((y k : E), (t k : ℝ))) Filter.atTop
        (nhds ((x : E), (0 : ℝ))) := by
    -- The pair sequence converges to the source Clarke base point `(x, 0)`.
    simpa using Filter.Tendsto.prodMk_nhds hy ht
  have hball :
      ∀ᶠ k in Filter.atTop,
        (y k, t k) ∈ Metric.closedBall ((x : E), (0 : ℝ)) ρ :=
    hpair.eventually <| Metric.closedBall_mem_nhds ((x : E), (0 : ℝ)) hρ
  filter_upwards [hball] with k hk
  have hkE := hρbound hk (ht_pos k)
  -- The closed-ball cutoff lemma already returns the desired scalar bound.
  simpa using hkE

/-- Any cluster point of exact componentwise quotient vectors
inherits the signed component support bounds required by the chain-rule generator lemma. -/
private lemma cluster_exactComponentQuotientVector_has_signed_component_bounds
    (h : E → EuclideanSpace ℝ (Fin n)) (x d : E)
    (h_local_h : ∀ i : Fin n, LocallyLipschitzAt (fun y ↦ h y i) x)
    {y : ℕ → E} {t : ℕ → ℝ} {a : EuclideanSpace ℝ (Fin n)}
    (hy : Filter.Tendsto y Filter.atTop (nhds x))
    (ht : Filter.Tendsto t Filter.atTop (nhds 0))
    (ht_pos : ∀ k : ℕ, 0 < t k)
    (ha : Filter.Tendsto (fun k ↦ exactComponentQuotientVector h d (y k, t k))
      Filter.atTop (nhds a)) :
    (∀ i : Fin n, a i ≤ clarkeDirectionalDerivReal (fun z ↦ h z i) x d) ∧
      (∀ i : Fin n, -a i ≤ clarkeDirectionalDerivReal (fun z ↦ -h z i) x d) := by
  constructor
  · intro i
    by_contra hai
    obtain ⟨b, hb_left, hb_right⟩ := exists_between (lt_of_not_ge hai)
    have hcoord_tendsto_raw :
        Filter.Tendsto
          (((fun x : EuclideanSpace ℝ (Fin n) ↦ x.ofLp i) : EuclideanSpace ℝ (Fin n) → ℝ) ∘
            fun k ↦ exactComponentQuotientVector h d (y k, t k))
          Filter.atTop (nhds (a.ofLp i)) := by
      -- Project the Euclidean-valued cluster-point convergence onto coordinate `i`.
      exact (((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).continuous.tendsto a).comp ha)
    have hcoord_gt :
        ∀ᶠ k in Filter.atTop, b < (exactComponentQuotientVector h d (y k, t k)).ofLp i :=
      hcoord_tendsto_raw.eventually <| Ioi_mem_nhds hb_right
    have hcoord_le :
        ∀ᶠ k in Filter.atTop, (exactComponentQuotientVector h d (y k, t k)).ofLp i ≤ b := by
      simpa using
        (component_exactQuotient_eventually_le_of_lt_bound
          h x d i (h_local_h i) hy ht ht_pos hb_left)
    obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.1 hcoord_gt
    obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.1 hcoord_le
    have hbad :=
      And.intro (hN₁ (max N₁ N₂) <| le_max_left _ _) (hN₂ (max N₁ N₂) <| le_max_right _ _)
    linarith
  · intro i
    by_contra hai
    obtain ⟨b, hb_left, hb_right⟩ := exists_between (lt_of_not_ge hai)
    have hcoord_base :
        Filter.Tendsto
          (((fun x : EuclideanSpace ℝ (Fin n) ↦ x.ofLp i) : EuclideanSpace ℝ (Fin n) → ℝ) ∘
            fun k ↦ exactComponentQuotientVector h d (y k, t k))
          Filter.atTop (nhds (a.ofLp i)) := by
      -- Project the Euclidean-valued cluster-point convergence onto coordinate `i`.
      exact (((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).continuous.tendsto a).comp ha)
    have hcoord_tendsto :
        Filter.Tendsto
          (fun k ↦ -((exactComponentQuotientVector h d (y k, t k)).ofLp i))
          Filter.atTop (nhds (-a.ofLp i)) := by
      -- Negate the projected coordinate limit so the lower bound becomes another upper cutoff.
      simpa using hcoord_base.neg
    have hcoord_gt :
        ∀ᶠ k in Filter.atTop, b < -((exactComponentQuotientVector h d (y k, t k)).ofLp i) :=
      hcoord_tendsto.eventually <| Ioi_mem_nhds hb_right
    have hcoord_le_raw :
        ∀ᶠ k in Filter.atTop,
          exactComponentQuotientVector (fun y ↦ -h y) d (y k, t k) i ≤ b :=
      component_exactQuotient_eventually_le_of_lt_bound
        (fun y ↦ -h y) x d i
        (by simpa using (h_local_h i).neg)
        hy ht ht_pos hb_left
    have hcoord_le :
        ∀ᶠ k in Filter.atTop, -((exactComponentQuotientVector h d (y k, t k)).ofLp i) ≤ b := by
      -- Rewrite the negated-component quotient back to the original `h` sequence.
      filter_upwards [hcoord_le_raw] with k hk
      have hnegquot :
          (-(h (y k + t k • d) i) + h (y k) i) / t k =
            -(((h (y k + t k • d) i - h (y k) i) / t k : ℝ)) := by
        ring
      simpa [exactComponentQuotientVector_apply, hnegquot] using hk
    obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.1 hcoord_gt
    obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.1 hcoord_le
    have hbad :=
      And.intro (hN₁ (max N₁ N₂) <| le_max_left _ _) (hN₂ (max N₁ N₂) <| le_max_right _ _)
    linarith

/-- Exact componentwise quotient vectors coming from one
small positive-time product ball stay in a fixed closed ball of the Euclidean codomain. -/
private lemma exactComponentQuotientVector_bounded_of_nearby_pairs
    (h : E → EuclideanSpace ℝ (Fin n)) (x d : E)
    (h_local_h : ∀ i : Fin n, LocallyLipschitzAt (fun y ↦ h y i) x) :
    ∃ ρ > 0, ∃ R > 0, ∀ {p : E × ℝ},
      p ∈ Metric.closedBall ((x : E), (0 : ℝ)) ρ →
      0 < p.2 →
      exactComponentQuotientVector h d p ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R := by
  rcases locallyLipschitzAt_iff.mp (locallyLipschitzAt_euclidean_of_components h x h_local_h) with
    ⟨ε, hε, K, hK⟩
  obtain ⟨ρ, hρ, hgeom⟩ :=
    clarkeWitness_points_mem_closedBall_of_nearby_pair (x := x) (d := d) hε
  refine ⟨ρ, hρ, (K : ℝ) * ‖d‖ + 1, by positivity, ?_⟩
  intro p hp hp_pos
  rcases hgeom (x' := x) (d' := d) (Metric.mem_closedBall_self hρ.le) hp hp_pos with
    ⟨hp_mem, hpd_mem, _⟩
  have hp_ne : p.2 ≠ 0 := ne_of_gt hp_pos
  have hrepr :
      exactComponentQuotientVector h d p =
        (1 / p.2 : ℝ) • (h (p.1 + p.2 • d) - h p.1) := by
    -- Rewrite the exact quotient vector as one scalar multiple of the codomain difference.
    ext i
    simp [exactComponentQuotientVector_apply, hp_ne]
    field_simp [hp_ne]
  have hmove : dist (p.1 + p.2 • d) p.1 = p.2 * ‖d‖ := by
    -- The displacement from `p.1` to the endpoint in direction `d` has the expected size.
    calc
      dist (p.1 + p.2 • d) p.1 = ‖(p.1 + p.2 • d) - p.1‖ := by rw [dist_eq_norm]
      _ = ‖p.2 • d‖ := by simp
      _ = p.2 * ‖d‖ := by rw [norm_smul, Real.norm_of_nonneg hp_pos.le]
  have hnorm :
      ‖exactComponentQuotientVector h d p‖ ≤ (K : ℝ) * ‖d‖ := by
    -- Divide the Lipschitz estimate for `h` by the positive time step `p.2`.
    calc
      ‖exactComponentQuotientVector h d p‖
          = ‖(1 / p.2 : ℝ) • (h (p.1 + p.2 • d) - h p.1)‖ := by
              rw [hrepr]
      _ = |1 / p.2| * ‖h (p.1 + p.2 • d) - h p.1‖ := norm_smul _ _
      _ = (1 / p.2 : ℝ) * ‖h (p.1 + p.2 • d) - h p.1‖ := by
            have h_inv_nonneg : 0 ≤ (1 / p.2 : ℝ) := by positivity
            rw [abs_of_nonneg h_inv_nonneg]
      _ = (1 / p.2 : ℝ) * dist (h (p.1 + p.2 • d)) (h p.1) := by
            rw [dist_eq_norm]
      _ ≤ (1 / p.2 : ℝ) * ((K : ℝ) * dist (p.1 + p.2 • d) p.1) := by
            exact mul_le_mul_of_nonneg_left
              (hK.dist_le_mul (p.1 + p.2 • d) hpd_mem p.1 hp_mem) (by positivity)
      _ = (1 / p.2 : ℝ) * ((K : ℝ) * (p.2 * ‖d‖)) := by rw [hmove]
      _ = (K : ℝ) * ‖d‖ := by
            field_simp [hp_ne]
  have hnorm_closed :
      ‖exactComponentQuotientVector h d p‖ ≤ (K : ℝ) * ‖d‖ + 1 := by
    linarith
  -- The norm bound is exactly the closed-ball membership needed for compactness later.
  simpa [Metric.mem_closedBall, dist_eq_norm] using hnorm_closed

/-- The composite quotient can be rewritten exactly as the
outer quotient for `g` in the direction of the exact componentwise quotient vector. -/
private lemma composite_quotient_eq_outer_exactComponentQuotient
    (g : EuclideanSpace ℝ (Fin n) → ℝ) (h : E → EuclideanSpace ℝ (Fin n)) (d : E) (p : E × ℝ)
    (hp : 0 < p.2) :
    ((g (h (p.1 + p.2 • d)) - g (h p.1)) / p.2 : ℝ) =
      ((g (h p.1 + p.2 • exactComponentQuotientVector h d p) - g (h p.1)) / p.2 : ℝ) := by
  have hp_ne : p.2 ≠ 0 := ne_of_gt hp
  have hvector :
      h p.1 + p.2 • exactComponentQuotientVector h d p = h (p.1 + p.2 • d) := by
    -- Compare the two codomain vectors coordinatewise and clear the scalar denominator.
    ext i
    simp [exactComponentQuotientVector_apply, hp_ne]
    field_simp [hp_ne]
    ring
  -- Once the codomain vectors agree, the two real difference quotients are identical.
  rw [hvector]

/-- A strict real cutoff above the frozen outer Clarke support
at `(x0, a)` eventually bounds the actual nearby outer quotients of `g` along any nearby
base-direction sequence. -/
private lemma outer_quotient_eventually_le_of_lt_bound
    (g : EuclideanSpace ℝ (Fin n) → ℝ) (x0 a : EuclideanSpace ℝ (Fin n))
    {u q : ℕ → EuclideanSpace ℝ (Fin n)} {t : ℕ → ℝ} {b : ℝ}
    (h_local : LocallyLipschitzAt g x0)
    (hu : Filter.Tendsto u Filter.atTop (nhds x0))
    (hq : Filter.Tendsto q Filter.atTop (nhds a))
    (ht : Filter.Tendsto t Filter.atTop (nhds 0))
    (ht_pos : ∀ k : ℕ, 0 < t k)
    (hb : clarkeDirectionalDerivReal g x0 a < b) :
    ∀ᶠ k in Filter.atTop,
      ((g (u k + t k • q k) - g (u k)) / t k : ℝ) ≤ b := by
  rcases locallyLipschitzAt_iff.mp h_local with ⟨ε, hε, K, hK⟩
  have hbE : gᵒ(x0; a) < ((b : ℝ) : EReal) := by
    rw [← coe_clarkeDirectionalDerivReal_of_locallyLipschitzAt g x0 a h_local]
    exact_mod_cast hb
  obtain ⟨c, hc_left, hc_right⟩ := EReal.lt_iff_exists_real_btwn.mp hbE
  obtain ⟨ρq, hρq, hρq_bound⟩ :=
    clarkeQuotient_eventually_le_of_lt_bound (f := g) (x := x0) (d := a) hc_left
  obtain ⟨ρg, hρg, hgeom⟩ :=
    clarkeWitness_points_mem_closedBall_of_nearby_pair (x := x0) (d := a) hε
  have hcb : c < b := by
    exact_mod_cast hc_right
  let ρe : ℝ := (b - c) / ((K : ℝ) + 1)
  have hρe_pos : 0 < ρe := by
    dsimp [ρe]
    exact div_pos (sub_pos.mpr hcb) (by positivity)
  let ρ : ℝ := min ρg (min (ρq / 2) ρe)
  have hρ_pos : 0 < ρ := by
    dsimp [ρ]
    exact lt_min hρg (lt_min (by linarith) hρe_pos)
  have hρ_le_g : ρ ≤ ρg := by
    dsimp [ρ]
    exact min_le_left _ _
  have hρ_le_half : ρ ≤ ρq / 2 := by
    dsimp [ρ]
    exact le_trans (min_le_right _ _) (min_le_left _ _)
  have hρ_le_e : ρ ≤ ρe := by
    dsimp [ρ]
    exact le_trans (min_le_right _ _) (min_le_right _ _)
  have hpair :
      Filter.Tendsto (fun k : ℕ ↦ ((u k : EuclideanSpace ℝ (Fin n)), (q k : EuclideanSpace ℝ (Fin n))))
        Filter.atTop (nhds (x0, a)) := by
    simpa using Filter.Tendsto.prodMk_nhds hu hq
  have hpair_ball :
      ∀ᶠ k in Filter.atTop, (u k, q k) ∈ Metric.closedBall (x0, a) ρ :=
    hpair.eventually <| Metric.closedBall_mem_nhds (x0, a) hρ_pos
  have ht_ball :
      ∀ᶠ k in Filter.atTop, t k ∈ Metric.closedBall (0 : ℝ) ρ :=
    ht.eventually <| Metric.closedBall_mem_nhds 0 hρ_pos
  filter_upwards [hpair_ball, ht_ball] with k hk_pair hk_t
  have hx_pair : dist (u k) x0 ≤ ρ ∧ dist (q k) a ≤ ρ := by
    simpa [Metric.mem_closedBall, Prod.dist_eq, max_le_iff] using hk_pair
  have ht_dist : dist (t k) 0 ≤ ρ := by
    simpa [Metric.mem_closedBall] using hk_t
  have hx'd'_g : (u k, q k) ∈ Metric.closedBall (x0, a) ρg := by
    have hk_pair' : dist (u k, q k) (x0, a) ≤ ρ := by
      simpa [Metric.mem_closedBall] using hk_pair
    simpa [Metric.mem_closedBall] using le_trans hk_pair' hρ_le_g
  have hp_ball_g : (u k, t k) ∈ Metric.closedBall ((u k : EuclideanSpace ℝ (Fin n)), (0 : ℝ)) ρg := by
    rw [Metric.mem_closedBall, Prod.dist_eq, max_le_iff]
    constructor
    · simpa using hρg.le
    · exact le_trans ht_dist hρ_le_g
  obtain ⟨hu_mem, hua_mem, huq_mem⟩ := hgeom hx'd'_g hp_ball_g (ht_pos k)
  have hp_fixed : (u k, t k) ∈ Metric.closedBall ((x0 : EuclideanSpace ℝ (Fin n)), (0 : ℝ)) ρq := by
    rw [Metric.mem_closedBall, Prod.dist_eq, max_le_iff]
    constructor
    · calc
        dist (u k) x0 ≤ ρ := hx_pair.1
        _ ≤ ρq / 2 := hρ_le_half
        _ ≤ ρq := by linarith
    · calc
        dist (t k) 0 ≤ ρ := ht_dist
        _ ≤ ρq / 2 := hρ_le_half
        _ ≤ ρq := by linarith
  have hcompare :=
    clarkeQuotient_le_add_norm_sub_of_closedBallLipschitz
      (f := g) (x := x0) (y := u k) (d := a) (d' := q k) (t := t k) (eps := ε)
      (ht_pos k) K hK hu_mem hua_mem huq_mem
  have hfixed_le :
      (((g (u k + t k • a) - g (u k)) / t k : ℝ) : EReal) ≤ c :=
    hρq_bound hp_fixed (ht_pos k)
  have hρe_eq : ((K : ℝ) + 1) * ρe = b - c := by
    have hden_ne : ((K : ℝ) + 1) ≠ 0 := by positivity
    dsimp [ρe]
    field_simp [hden_ne]
  have herror :
      (K : ℝ) * ‖q k - a‖ < b - c := by
    calc
      (K : ℝ) * ‖q k - a‖ = (K : ℝ) * dist (q k) a := by
        rw [dist_eq_norm]
      _ ≤ (K : ℝ) * ρ := by
        exact mul_le_mul_of_nonneg_left hx_pair.2 K.2
      _ ≤ (K : ℝ) * ρe := by
        exact mul_le_mul_of_nonneg_left hρ_le_e K.2
      _ < ((K : ℝ) + 1) * ρe := by
        exact mul_lt_mul_of_pos_right (by linarith) hρe_pos
      _ = b - c := hρe_eq
  have hmidE :
      (((g (u k + t k • q k) - g (u k)) / t k : ℝ) : EReal) ≤
        (((c + (K : ℝ) * ‖q k - a‖ : ℝ)) : EReal) := by
    calc
      (((g (u k + t k • q k) - g (u k)) / t k : ℝ) : EReal)
          ≤ (((g (u k + t k • a) - g (u k)) / t k : ℝ) : EReal) +
              ((((K : ℝ) * ‖q k - a‖ : ℝ)) : EReal) := by
            simpa using hcompare
      _ ≤ (c : EReal) + ((((K : ℝ) * ‖q k - a‖ : ℝ)) : EReal) := by
            exact add_le_add hfixed_le le_rfl
      _ = (((c + (K : ℝ) * ‖q k - a‖ : ℝ)) : EReal) := by
            simp
  have hmid :
      ((g (u k + t k • q k) - g (u k)) / t k : ℝ) ≤
        c + (K : ℝ) * ‖q k - a‖ := by
    exact_mod_cast hmidE
  have hsum_lt : c + (K : ℝ) * ‖q k - a‖ < b := by
    linarith
  -- Compare the nearby quotient to the frozen `a`-quotient, then absorb the perturbation margin.
  exact le_of_lt (lt_of_le_of_lt hmid hsum_lt)

/-- The limsup of nearby outer quotients is bounded by the
frozen outer Clarke support once the base points, directions, and times converge to
`(x0, a, 0)`. -/
private lemma limsup_outer_quotient_le_clarkeDirectionalDerivReal
    (g : EuclideanSpace ℝ (Fin n) → ℝ) (x0 a : EuclideanSpace ℝ (Fin n))
    {u q : ℕ → EuclideanSpace ℝ (Fin n)} {t : ℕ → ℝ}
    (h_local : LocallyLipschitzAt g x0)
    (hu : Filter.Tendsto u Filter.atTop (nhds x0))
    (hq : Filter.Tendsto q Filter.atTop (nhds a))
    (ht : Filter.Tendsto t Filter.atTop (nhds 0))
    (ht_pos : ∀ k : ℕ, 0 < t k) :
    Filter.limsup
        (fun k ↦ ((((g (u k + t k • q k) - g (u k)) / t k : ℝ)) : EReal))
        Filter.atTop ≤ (((clarkeDirectionalDerivReal g x0 a : ℝ)) : EReal) := by
  let s : ℕ → EReal :=
    fun k ↦ ((((g (u k + t k • q k) - g (u k)) / t k : ℝ)) : EReal)
  have hs_cobdd :
      Filter.atTop.IsCoboundedUnder (· ≤ ·) s :=
    Filter.isCoboundedUnder_le_of_le Filter.atTop (x := (⊥ : EReal)) fun _ ↦ by
      simp [s]
  by_contra hlt
  have hlt' :
      (((clarkeDirectionalDerivReal g x0 a : ℝ)) : EReal) < Filter.limsup s Filter.atTop :=
    lt_of_not_ge hlt
  obtain ⟨b, hb_left, hb_right⟩ := EReal.lt_iff_exists_real_btwn.mp hlt'
  have hb_real : clarkeDirectionalDerivReal g x0 a < b := by
    exact_mod_cast hb_left
  have h_event : ∀ᶠ k in Filter.atTop, s k ≤ (b : EReal) := by
    filter_upwards
        [outer_quotient_eventually_le_of_lt_bound
          g x0 a h_local hu hq ht ht_pos hb_real] with k hk
    change ((((g (u k + t k • q k) - g (u k)) / t k : ℝ)) : EReal) ≤ ((b : ℝ) : EReal)
    exact_mod_cast hk
  have hlimsup_le :
      Filter.limsup s Filter.atTop ≤ (b : EReal) :=
    Filter.limsup_le_of_le (hf := hs_cobdd) h_event
  exact (not_le_of_gt hb_right) hlimsup_le

/-- A Clarke subgradient of `-f` at `x` negates to a Clarke
subgradient of `f` at `x`. -/
private lemma neg_mem_clarkeDifferential_of_mem_neg
    (f : E → ℝ) (x : E) (h_local : LocallyLipschitzAt f x) {ξ : StrongDual ℝ E}
    (hξ : ξ ∈ (∂ᶜ (fun y ↦ -f y)) x) :
    -ξ ∈ (∂ᶜ f) x := by
  rw [mem_clarkeDifferential_iff] at hξ ⊢
  intro d
  have hξ_eval : (((ξ (-d) : ℝ)) : EReal) ≤ (fun y ↦ -f y)ᵒ(x; -d) := hξ (-d)
  have hdir :
      (fun y ↦ -f y)ᵒ(x; -d) = fᵒ(x; d) := by
    -- Reapply the sign-change identity to the original `f` with direction `-d`.
    change (-f)ᵒ(x; -d) = fᵒ(x; d)
    simpa [neg_neg] using
      (clarkeDirectionalDerivative_neg_direction
        (f := f) (x := x) (h_lipschitz := h_local) (-d)).symm
  simpa [hdir] using hξ_eval

/-- Signed component bounds on a codomain vector `a` let us
choose a chain-rule generator whose evaluation at `d` dominates `gᵒ(h x; a)`. -/
private lemma exists_mem_chainRule_generator_eval_ge_of_signed_component_bounds
    (g : EuclideanSpace ℝ (Fin n) → ℝ) (h : E → EuclideanSpace ℝ (Fin n)) (x : E) (a : EuclideanSpace ℝ (Fin n)) (d : E)
    (h_local_h : ∀ i : Fin n, LocallyLipschitzAt (fun y ↦ h y i) x)
    (h_local_g : LocallyLipschitzAt g (h x))
    (ha_pos : ∀ i : Fin n, a i ≤ clarkeDirectionalDerivReal (fun y ↦ h y i) x d)
    (ha_neg : ∀ i : Fin n, -a i ≤ clarkeDirectionalDerivReal (fun y ↦ -h y i) x d) :
    ∃ η ∈ clarkeChainRuleGeneratorSet g h x,
      clarkeDirectionalDerivReal g (h x) a ≤ η d := by
  classical
  obtain ⟨α, hαmem, hαeval⟩ :=
    (isGreatest_eval_clarkeDifferential
      g (h x) a h_local_g).1
  let coeff : Fin n → ℝ := fun i ↦ α (EuclideanSpace.single i (1 : ℝ))
  have hcomponent :
      ∀ i : Fin n,
        ∃ ξ : StrongDual ℝ E,
          ξ ∈ (∂ᶜ (fun y ↦ h y i)) x ∧ coeff i * a i ≤ coeff i * ξ d := by
    intro i
    by_cases hcoeff_nonneg : 0 ≤ coeff i
    · obtain ⟨ξ, hξmem, hξeval⟩ :=
        (isGreatest_eval_clarkeDifferential
          (fun y ↦ h y i) x d (h_local_h i)).1
      refine ⟨ξ, hξmem, ?_⟩
      have hbound : a i ≤ ξ d := by
        simpa [hξeval] using ha_pos i
      -- Nonnegative outer coefficients preserve the componentwise upper bound.
      exact mul_le_mul_of_nonneg_left hbound hcoeff_nonneg
    · have hcoeff_nonpos : coeff i ≤ 0 := le_of_lt (lt_of_not_ge hcoeff_nonneg)
      obtain ⟨ζ, hζmem, hζeval⟩ :=
        (isGreatest_eval_clarkeDifferential
          (fun y ↦ -h y i) x d (h_local_h i).neg).1
      refine ⟨-ζ, neg_mem_clarkeDifferential_of_mem_neg
        (f := fun y ↦ h y i) (x := x) (h_local := h_local_h i) hζmem, ?_⟩
      have hbound : -a i ≤ ζ d := by
        simpa [hζeval] using ha_neg i
      have hbound' : -ζ d ≤ a i := by
        linarith
      -- Negative outer coefficients require maximizing `-h_i` and then negating back.
      simpa [coeff] using mul_le_mul_of_nonpos_left hbound' hcoeff_nonpos
  choose ξ hξmem hξbound using hcomponent
  refine ⟨StrongDual.toWeakDual (∑ i : Fin n, coeff i • ξ i), ?_, ?_⟩
  · -- Package the maximizing outer subgradient together with the signed component witnesses.
    refine ⟨(α, ξ), ?_, rfl⟩
    exact ⟨hαmem, hξmem⟩
  · -- Sum the coordinatewise inequalities to dominate the outer support value at `a`.
    calc
      clarkeDirectionalDerivReal g (h x) a = α a := hαeval.symm
      _ = ∑ i : Fin n, coeff i * a i := by
            simpa [coeff, mul_comm] using EuclideanSpace.dual_apply_eq_sum_mul_single α.toLinearMap a
      _ ≤ ∑ i : Fin n, coeff i * ξ i d := by
            exact Finset.sum_le_sum fun i _ ↦ hξbound i
      _ = (∑ i : Fin n, coeff i • ξ i) d := by
            let ev : StrongDual ℝ E →ₗ[ℝ] ℝ :=
              { toFun := fun ζ ↦ ζ d
                map_add' := by intro ζ₁ ζ₂; rfl
                map_smul' := by intro c ζ; rfl }
            symm
            change ev (∑ i : Fin n, coeff i • ξ i) = ∑ i : Fin n, ev (coeff i • ξ i)
            rw [map_sum]
      _ = (StrongDual.toWeakDual (∑ i : Fin n, coeff i • ξ i)) d := by
            rfl

/-- Every composite direction `d` admits a chain-rule
generator whose evaluation dominates the Clarke directional derivative of `g ∘ h`. -/
private lemma exists_mem_chainRule_generator_eval_ge_comp
    (g : EuclideanSpace ℝ (Fin n) → ℝ) (h : E → EuclideanSpace ℝ (Fin n)) (x d : E)
    (h_local_h : ∀ i : Fin n, LocallyLipschitzAt (fun y ↦ h y i) x)
    (h_local_g : LocallyLipschitzAt g (h x)) :
    ∃ η ∈ clarkeChainRuleGeneratorSet g h x,
      clarkeDirectionalDerivReal (fun y ↦ g (h y)) x d ≤ η d := by
  -- Select a generator that dominates the composite support in the given direction.
  have h_local_comp :
      LocallyLipschitzAt (fun y ↦ g (h y)) x :=
    locallyLipschitzAt_comp_of_components g h x h_local_h h_local_g
  let l : Filter (E × ℝ) := nhdsWithin ((x : E), (0 : ℝ)) {p : E × ℝ | 0 < p.2}
  let qcomp : E × ℝ → EReal :=
    fun p ↦ ((((g (h (p.1 + p.2 • d)) - g (h p.1)) / p.2 : ℝ)) : EReal)
  have hqlimsup :
      Filter.limsup qcomp l =
        (((clarkeDirectionalDerivReal (fun y ↦ g (h y)) x d : ℝ)) : EReal) := by
    calc
      Filter.limsup qcomp l = (fun y ↦ g (h y))ᵒ(x; d) := by
        rw [clarkeDirectionalDeriv_eq_limsup]
        simp [l, qcomp, wholeSpaceClarkePairDomain_eq_positiveTimes]
      _ = (((clarkeDirectionalDerivReal (fun y ↦ g (h y)) x d : ℝ)) : EReal) := by
        symm
        exact coe_clarkeDirectionalDerivReal_of_locallyLipschitzAt
          (fun y ↦ g (h y)) x d h_local_comp
  have hl_ne : l.NeBot := by
    simpa [l, wholeSpaceClarkePairDomain_eq_positiveTimes] using wholeSpaceClarkePairFilter_neBot x d
  rcases locallyLipschitzAt_iff.mp h_local_comp with ⟨εc, hεc, Kc, hKc⟩
  have hqcomp_upper :
      ∀ᶠ p in l, qcomp p ≤ (((Kc : ℝ) * ‖d‖ : ℝ) : EReal) := by
    filter_upwards
        [show ∀ᶠ p in l,
            |((fun y ↦ g (h y)) (p.1 + p.2 • d) - (fun y ↦ g (h y)) p.1) / p.2|
              ≤ (Kc : ℝ) * ‖d‖ from
          by
            simpa [l, wholeSpaceClarkePairDomain_eq_positiveTimes] using
              eventuallyAbsClarkeQuotient_le_of_closedBallLipschitz
                (f := fun y ↦ g (h y)) (x := x) (d := d) Kc hεc hKc] with p hp
    change ((((g (h (p.1 + p.2 • d)) - g (h p.1)) / p.2 : ℝ)) : EReal) ≤
      (((Kc : ℝ) * ‖d‖ : ℝ) : EReal)
    exact_mod_cast (abs_le.mp hp).2
  have hqcomp_bdd : l.IsBoundedUnder (· ≤ ·) qcomp :=
    ⟨(((Kc : ℝ) * ‖d‖ : ℝ) : EReal), hqcomp_upper⟩
  have hqcomp_cobdd : l.IsCoboundedUnder (· ≤ ·) qcomp :=
    @Filter.isCoboundedUnder_le_of_le _ _ _ l hl_ne qcomp (⊥ : EReal) fun _ ↦ by
      simp [qcomp]
  obtain ⟨pseq, hpseq_q, hpseq⟩ :=
    @exists_seq_tendsto_limsup _ _ _ _ _ _ l hl_ne inferInstance qcomp
      hqcomp_cobdd hqcomp_bdd
  have hpseq_q_tendsto :
      Filter.Tendsto (qcomp ∘ pseq) Filter.atTop
        (nhds (((clarkeDirectionalDerivReal (fun y ↦ g (h y)) x d : ℝ)) : EReal)) := by
    simpa [hqlimsup] using hpseq_q
  have hpseq_base :
      Filter.Tendsto pseq Filter.atTop (nhds ((x : E), (0 : ℝ))) :=
    hpseq.mono_right nhdsWithin_le_nhds
  have hpseq_pos :
      ∀ᶠ k in Filter.atTop, 0 < (pseq k).2 := by
    have hpos_mem : {p : E × ℝ | 0 < p.2} ∈ l := by
      change {p : E × ℝ | 0 < p.2} ∈
        nhds ((x : E), (0 : ℝ)) ⊓ Filter.principal {p : E × ℝ | 0 < p.2}
      rw [Filter.mem_inf_iff]
      refine ⟨Set.univ, Filter.univ_mem, {p : E × ℝ | 0 < p.2}, by simp, ?_⟩
      ext p
      simp
    simpa using hpseq.eventually hpos_mem
  have hbounded :
      ∃ ρ > 0, ∃ R > 0, ∀ {p : E × ℝ},
        p ∈ Metric.closedBall ((x : E), (0 : ℝ)) ρ →
        0 < p.2 →
        exactComponentQuotientVector h d p ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R :=
    exactComponentQuotientVector_bounded_of_nearby_pairs h x d h_local_h
  rcases hbounded with ⟨ρ, hρ, R, hR, hboundExact⟩
  have hpseq_ball :
      ∀ᶠ k in Filter.atTop, pseq k ∈ Metric.closedBall ((x : E), (0 : ℝ)) ρ :=
    hpseq_base.eventually <| Metric.closedBall_mem_nhds ((x : E), (0 : ℝ)) hρ
  obtain ⟨Npos, hNpos⟩ := Filter.eventually_atTop.1 hpseq_pos
  obtain ⟨Nball, hNball⟩ := Filter.eventually_atTop.1 hpseq_ball
  let N : ℕ := max Npos Nball
  let shift : ℕ → ℕ := fun k ↦ k + N
  have hshift_mono : StrictMono shift := by
    intro m n hmn
    dsimp [shift]
    exact Nat.add_lt_add_right hmn N
  let y : ℕ → E := fun k ↦ (pseq (shift k)).1
  let t : ℕ → ℝ := fun k ↦ (pseq (shift k)).2
  let qExact : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦ exactComponentQuotientVector h d (y k, t k)
  have ht_pos : ∀ k : ℕ, 0 < t k := by
    intro k
    dsimp [t, shift]
    exact hNpos (k + N) (le_trans (le_max_left _ _) (Nat.le_add_left N k))
  have hpair_shift :
      Filter.Tendsto (fun k ↦ pseq (shift k)) Filter.atTop
        (nhds ((x : E), (0 : ℝ))) :=
    hpseq_base.comp hshift_mono.tendsto_atTop
  have hy : Filter.Tendsto y Filter.atTop (nhds x) := by
    exact continuous_fst.continuousAt.tendsto.comp hpair_shift
  have ht : Filter.Tendsto t Filter.atTop (nhds 0) := by
    exact continuous_snd.continuousAt.tendsto.comp hpair_shift
  have hqcomp_shift :
      Filter.Tendsto (fun k ↦ qcomp (pseq (shift k))) Filter.atTop
        (nhds (((clarkeDirectionalDerivReal (fun y ↦ g (h y)) x d : ℝ)) : EReal)) :=
    hpseq_q_tendsto.comp hshift_mono.tendsto_atTop
  have hqExact_mem : ∀ k : ℕ, qExact k ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R := by
    intro k
    have hk_ball : pseq (shift k) ∈ Metric.closedBall ((x : E), (0 : ℝ)) ρ := by
      dsimp [shift]
      exact hNball (k + N) (le_trans (le_max_right _ _) (Nat.le_add_left N k))
    exact hboundExact hk_ball (ht_pos k)
  obtain ⟨a, ha_mem, φ, hφ, hqφ_tendsto⟩ :=
    IsCompact.tendsto_subseq (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) R) hqExact_mem
  have hyφ : Filter.Tendsto (fun k ↦ y (φ k)) Filter.atTop (nhds x) :=
    hy.comp hφ.tendsto_atTop
  have htφ : Filter.Tendsto (fun k ↦ t (φ k)) Filter.atTop (nhds 0) :=
    ht.comp hφ.tendsto_atTop
  have htφ_pos : ∀ k : ℕ, 0 < t (φ k) := fun k ↦ ht_pos (φ k)
  have hqφ :
      Filter.Tendsto
        (fun k ↦ exactComponentQuotientVector h d (y (φ k), t (φ k)))
        Filter.atTop (nhds a) := by
    change Filter.Tendsto ((fun k ↦ exactComponentQuotientVector h d (y k, t k)) ∘ φ)
      Filter.atTop (nhds a)
    simpa [Function.comp] using hqφ_tendsto
  obtain ⟨ha_pos, ha_neg⟩ :=
    cluster_exactComponentQuotientVector_has_signed_component_bounds
      h x d h_local_h hyφ htφ htφ_pos hqφ
  have hhφ :
      Filter.Tendsto (fun k ↦ h (y (φ k))) Filter.atTop (nhds (h x)) := by
    exact
      (LocallyLipschitzAt.continuousAt
        (locallyLipschitzAt_euclidean_of_components h x h_local_h)).tendsto.comp hyφ
  have hqcomp_subseq :
      Filter.Tendsto (fun k ↦ qcomp (pseq (shift (φ k)))) Filter.atTop
        (nhds (((clarkeDirectionalDerivReal (fun y ↦ g (h y)) x d : ℝ)) : EReal)) :=
    hqcomp_shift.comp hφ.tendsto_atTop
  have houter_support :
      clarkeDirectionalDerivReal (fun y ↦ g (h y)) x d ≤
        clarkeDirectionalDerivReal g (h x) a := by
    by_contra hlt
    obtain ⟨b, hb_left, hb_right⟩ :=
      exists_between (lt_of_not_ge hlt)
    have houter_event :
        ∀ᶠ k in Filter.atTop,
          ((g (h (y (φ k)) + t (φ k) • exactComponentQuotientVector h d (y (φ k), t (φ k))) -
                g (h (y (φ k)))) / t (φ k) : ℝ) ≤ b :=
      outer_quotient_eventually_le_of_lt_bound
        g (h x) a h_local_g hhφ hqφ htφ htφ_pos hb_left
    have hcomp_event :
        ∀ᶠ k in Filter.atTop, qcomp (pseq (shift (φ k))) ≤ ((b : ℝ) : EReal) := by
      filter_upwards [houter_event] with k hk
      have hk_eq :
          qcomp (pseq (shift (φ k))) =
            ((((g (h (y (φ k)) + t (φ k) •
                    exactComponentQuotientVector h d (y (φ k), t (φ k))) -
                    g (h (y (φ k)))) / t (φ k) : ℝ)) : EReal) := by
        dsimp [qcomp, y, t, shift]
        exact congrArg (fun r : ℝ ↦ ((r : ℝ) : EReal))
          (composite_quotient_eq_outer_exactComponentQuotient
            g h d (y (φ k), t (φ k)) (htφ_pos k))
      rw [hk_eq]
      exact_mod_cast hk
    have hbE :
        (((b : ℝ)) : EReal) <
          (((clarkeDirectionalDerivReal (fun y ↦ g (h y)) x d : ℝ)) : EReal) := by
      exact_mod_cast hb_right
    have hgt_event :
        ∀ᶠ k in Filter.atTop, ((b : ℝ) : EReal) < qcomp (pseq (shift (φ k))) :=
      hqcomp_subseq.eventually <| Ioi_mem_nhds hbE
    obtain ⟨Nle, hNle⟩ := Filter.eventually_atTop.1 hcomp_event
    obtain ⟨Ngt, hNgt⟩ := Filter.eventually_atTop.1 hgt_event
    exact (not_le_of_gt (hNgt (max Nle Ngt) (le_max_right _ _)))
      (hNle (max Nle Ngt) (le_max_left _ _))
  obtain ⟨η, hηmem, hηbound⟩ :=
    exists_mem_chainRule_generator_eval_ge_of_signed_component_bounds
      g h x a d h_local_h h_local_g ha_pos ha_neg
  refine ⟨η, hηmem, ?_⟩
  -- The subsequence outer-support bound and the signed component inequalities now match the
  -- chain-rule generator witness returned above.
  calc
    clarkeDirectionalDerivReal (fun y ↦ g (h y)) x d
        ≤ clarkeDirectionalDerivReal g (h x) a := houter_support
    _ ≤ η d := hηbound

/-- Every composite Clarke subgradient lies in the weak-* closed
convex hull generated by the chain-rule witnesses. -/
private lemma toWeakDual_mem_chainRule_closedConvexHull_of_mem_clarkeDifferential
    (g : EuclideanSpace ℝ (Fin n) → ℝ) (h : E → EuclideanSpace ℝ (Fin n)) (x : E) {ξ : StrongDual ℝ E}
    (h_local_h : ∀ i : Fin n, LocallyLipschitzAt (fun y ↦ h y i) x)
    (h_local_g : LocallyLipschitzAt g (h x))
    (hξ : ξ ∈ (∂ᶜ (fun y ↦ g (h y))) x) :
    StrongDual.toWeakDual ξ ∈ closedConvexHull ℝ (clarkeChainRuleGeneratorSet g h x) := by
  have h_local_comp :
      LocallyLipschitzAt (fun y ↦ g (h y)) x :=
    locallyLipschitzAt_comp_of_components g h x h_local_h h_local_g
  rw [WeakDual.mem_closedConvex_iff_eval_le convex_closedConvexHull isClosed_closedConvexHull]
  intro d
  have hξ_support :
      ξ d ≤ clarkeDirectionalDerivReal (fun y ↦ g (h y)) x d := by
    have hξE :
        (((ξ d : ℝ)) : EReal) ≤
          (((clarkeDirectionalDerivReal (fun y ↦ g (h y)) x d : ℝ)) : EReal) := by
      simpa [coe_clarkeDirectionalDerivReal_of_locallyLipschitzAt
        (fun y ↦ g (h y)) x d h_local_comp] using
        (mem_clarkeDifferential_iff (fun y ↦ g (h y)) x ξ).1 hξ d
    exact_mod_cast hξE
  obtain ⟨η, hηmem, hηdom⟩ :=
    exists_mem_chainRule_generator_eval_ge_comp g h x d h_local_h h_local_g
  refine ⟨η, subset_closedConvexHull (𝕜 := ℝ) hηmem, ?_⟩
  -- Compare the composite support value with the dominating generator returned above.
  calc
    (StrongDual.toWeakDual ξ) d = ξ d := by
      rfl
    _ ≤ clarkeDirectionalDerivReal (fun y ↦ g (h y)) x d := hξ_support
    _ ≤ η d := hηdom

/-- If `f = g ∘ h`, every component `h_i` is Lipschitz near `x`,
and `g` is Lipschitz near `h x`, then the image of `∂ f(x)` in `WeakDual ℝ E` is contained in the
weak-* closed convex hull of the finite sums `∑ i, α_i • ξ_i` with `ξ_i ∈ ∂ h_i(x)` and
`α ∈ ∂ g(h x)`, where the coefficient `α_i` is the value of the codomain dual element `α` on the
`i`-th standard basis vector. -/
theorem clarkeDifferential_comp_subset_weakClosedConvexHull
    (g : EuclideanSpace ℝ (Fin n) → ℝ) (h : E → EuclideanSpace ℝ (Fin n)) (x : E)
    (h_local_h : ∀ i : Fin n, LocallyLipschitzAt (fun y ↦ h y i) x)
    (h_local_g : LocallyLipschitzAt g (h x)) :
    StrongDual.toWeakDual ''
        (∂ᶜ (fun y ↦ g (h y))) x ⊆
      closedConvexHull ℝ (clarkeChainRuleGeneratorSet g h x) := by
  intro η hη
  rcases hη with ⟨ξ, hξ, rfl⟩
  -- Reduce the set inclusion to the closed-convex membership lemma for one subgradient `ξ`.
  exact toWeakDual_mem_chainRule_closedConvexHull_of_mem_clarkeDifferential
    g h x h_local_h h_local_g hξ
