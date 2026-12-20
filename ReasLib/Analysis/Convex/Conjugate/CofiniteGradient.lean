/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Conjugate.Cofinite
public import ReasLib.Analysis.Convex.Conjugate.CoordinateFenchelYoung
public import ReasLib.Analysis.Convex.EuclideanSubdifferentialGradient
import ReasLib.Analysis.Convex.Separation
import ReasLib.Analysis.Convex.SubdifferentialBounded
import ReasLib.Analysis.Convex.SubdifferentialExistence
import Mathlib.Topology.MetricSpace.Sequences

/-!
# Cofiniteness and growth of the gradient

For an everywhere differentiable convex function on a finite-dimensional
Euclidean space, the Fenchel conjugate is finite everywhere exactly when the
gradient norm tends to infinity along every sequence whose norm tends to
infinity. The proof uses the coordinate form of the reciprocal subgradient
relation between the function and its conjugate.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 26.
-/

public section

open Filter Set
open scoped Topology

namespace ReasLib

/-- For a differentiable convex Euclidean function, the coordinates of a primal point
represent a subgradient of the Fenchel conjugate at the transported gradient value. -/
theorem mem_conjugate_subgradient_at_coordinateGradient
    {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (hc : ConvexOn ℝ Set.univ f) (hd : Differentiable ℝ f)
    (x : EuclideanSpace ℝ (Fin n)) :
    let e := EuclideanSpace.equiv (Fin n) ℝ
    let F := fun y => (f (e.symm y) : EReal)
    dotProductEquiv ℝ (Fin n) (e x) ∈
      subgradientInequalitySet (ERealConvex.fenchelConjugate F) (e (gradient f x)) := by
  intro e F
  apply (ERealConvex.mem_subgradient_iff_mem_conjugate_subgradient F
    hc.closedConvexFunction_coe_comp_toLp hc.properConvexFunctionOn_coe_comp_toLp
    (e x) (e (gradient f x))).mp
  let fFin := fun y => f (e.symm y)
  have hdFin : Differentiable ℝ fFin := hd.comp e.symm.differentiable
  have heq : (fun z => fFin (e z)) = f := by
    funext z
    exact congrArg f (e.symm_apply_apply z)
  have h := euclideanGradientAt_eq_coords_gradient (f := fFin) (x := e x) hdFin.differentiableAt
  change e (gradient (fun z => fFin (e z)) (e.symm (e x))) = _ at h
  rw [heq, e.symm_apply_apply] at h
  rw [coordinateLift_subgradient_eq_singleton_gradient f hc hd, ← h]
  exact mem_singleton _

/-- An unbounded sequence in a normed space has a subsequence whose norms dominate its indices. -/
private theorem exists_subseq_norm_ge_of_unbounded_range
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {u : ℕ → E}
    (hu : ¬ Bornology.IsBounded (Set.range u)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k : ℕ, (k : ℝ) ≤ ‖u (φ k)‖ := by
  have hfreq : ∀ K : ℕ, ∃ᶠ i : ℕ in Filter.atTop, (K : ℝ) ≤ ‖u i‖ := by
    intro K
    by_contra hK
    have hEventBase :
        ∀ᶠ i : ℕ in Filter.atTop, ¬ (K : ℝ) ≤ ‖u i‖ :=
      Filter.not_frequently.mp hK
    have hEvent : ∀ᶠ i : ℕ in Filter.atTop, ‖u i‖ < K := by
      -- Negating the frequent lower bound turns the tail into a uniform closed-ball bound.
      filter_upwards [hEventBase] with i hi
      exact lt_of_not_ge hi
    rcases Filter.eventually_atTop.mp hEvent with ⟨N, hN⟩
    have hheadFinite : (u '' Set.Iic N).Finite := (Set.finite_Iic N).image u
    have hheadBounded : Bornology.IsBounded (u '' Set.Iic N) := hheadFinite.isBounded
    have htailBounded : Bornology.IsBounded (Metric.closedBall (0 : E) K) :=
      Metric.isBounded_closedBall
    have hrangeSubset : Set.range u ⊆ u '' Set.Iic N ∪ Metric.closedBall (0 : E) K := by
      intro y hy
      rcases hy with ⟨i, rfl⟩
      by_cases hi : i ≤ N
      · exact Or.inl ⟨i, hi, rfl⟩
      · exact Or.inr (by
          have hlt : ‖u i‖ < (K : ℝ) := hN i (Nat.le_of_lt (Nat.lt_of_not_ge hi))
          have hle : ‖u i‖ ≤ (K : ℝ) := le_of_lt hlt
          simpa [Metric.mem_closedBall, dist_eq_norm] using hle)
    exact hu ((hheadBounded.union htailBounded).subset hrangeSubset)
  -- Diagonal extraction turns the frequent lower bounds into one strict-mono subsequence.
  rcases Filter.extraction_forall_of_frequently hfreq with ⟨φ, hφ, hφprop⟩
  exact ⟨φ, hφ, hφprop⟩

/-- If the gradient sends escaping sequences to escaping sequences, primal witnesses in the
Fenchel subdifferential over a bounded sequence of dual points have bounded range. -/
private theorem isBounded_primalWitnesses_of_gradient_escape
    {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (hf_convex : ConvexOn ℝ (Set.univ : Set (EuclideanSpace ℝ (Fin n))) f)
    (hf_differentiable : Differentiable ℝ f)
    (hSeq :
      ∀ xSeq : ℕ → EuclideanSpace ℝ (Fin n),
        Filter.Tendsto (fun i : ℕ => ‖xSeq i‖) Filter.atTop Filter.atTop →
        Filter.Tendsto (fun i : ℕ => ‖gradient f (xSeq i)‖) Filter.atTop Filter.atTop)
    (xStarSeq xSeq : ℕ → Fin n → ℝ) :
    let e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] (Fin n → ℝ) := EuclideanSpace.equiv (Fin n) ℝ
    let fFin : (Fin n → ℝ) → ℝ := fun y => f (e.symm y)
    let F : (Fin n → ℝ) → EReal := fun y => (fFin y : EReal)
    Bornology.IsBounded (Set.range xStarSeq) →
      (∀ i : ℕ, dotProductEquiv ℝ (Fin n) (xSeq i) ∈
          subgradientInequalitySet (ERealConvex.fenchelConjugate F) (xStarSeq i)) →
      Bornology.IsBounded (Set.range xSeq) := by
  intro e fFin F hDualBounded hWitness
  have hfFin_differentiable : Differentiable ℝ fFin :=
    hf_differentiable.comp e.symm.differentiable
  by_contra hPrimalUnbounded
  let primalSeq : ℕ → EuclideanSpace ℝ (Fin n) := fun i => e.symm (xSeq i)
  have hPrimalSeqUnbounded : ¬ Bornology.IsBounded (Set.range primalSeq) := by
    intro hPrimalBounded
    have hImageBounded :
        Bornology.IsBounded
          ((e : EuclideanSpace ℝ (Fin n) →L[ℝ] (Fin n → ℝ)) '' Set.range primalSeq) :=
      (e : EuclideanSpace ℝ (Fin n) →L[ℝ] (Fin n → ℝ)).lipschitzWith.isBounded_image hPrimalBounded
    have hImageEq :
        ((e : EuclideanSpace ℝ (Fin n) →L[ℝ] (Fin n → ℝ)) '' Set.range primalSeq) =
          Set.range xSeq := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        rcases hx with ⟨i, rfl⟩
        exact ⟨i, by simp [primalSeq]⟩
      · rintro ⟨i, rfl⟩
        exact ⟨primalSeq i, ⟨i, rfl⟩, by simp [primalSeq]⟩
    exact hPrimalUnbounded (hImageEq ▸ hImageBounded)
  rcases
      exists_subseq_norm_ge_of_unbounded_range
        (u := primalSeq) hPrimalSeqUnbounded with
    ⟨φ, _, hφnorm⟩
  have hNormTend :
      Filter.Tendsto (fun k : ℕ => ‖primalSeq (φ k)‖) Filter.atTop Filter.atTop := by
    -- The extracted subsequence has norms eventually above every real threshold.
    rw [Filter.tendsto_atTop]
    intro R
    filter_upwards [Filter.eventually_ge_atTop (Nat.ceil R)] with k hk
    have hRle : R ≤ (k : ℝ) := by
      exact le_trans (Nat.le_ceil R) (by exact_mod_cast hk)
    exact le_trans hRle (hφnorm k)
  have hDualSubgradientEq :
      ∀ i : ℕ, xStarSeq i = e (gradient f (primalSeq i)) := by
    intro i
    have hs := (ERealConvex.mem_subgradient_iff_mem_conjugate_subgradient F
      hf_convex.closedConvexFunction_coe_comp_toLp hf_convex.properConvexFunctionOn_coe_comp_toLp
      (xSeq i) (xStarSeq i)).mpr (hWitness i)
    rw [coordinateLift_subgradient_eq_singleton_gradient f hf_convex hf_differentiable,
      mem_singleton_iff] at hs
    have hCoordGrad : xStarSeq i = euclideanGradientAt fFin (xSeq i) :=
      (dotProductEquiv ℝ (Fin n)).injective hs
    have hTransport :
        e (gradient f (primalSeq i)) = euclideanGradientAt fFin (xSeq i) := by
      have heq : (fun z => fFin (e z)) = f := by
        funext z
        exact congrArg f (e.symm_apply_apply z)
      have hh := euclideanGradientAt_eq_coords_gradient
        (f := fFin) (x := xSeq i) hfFin_differentiable.differentiableAt
      change e (gradient (fun z => fFin (e z)) (primalSeq i)) = _ at hh
      rwa [heq] at hh
    exact hCoordGrad.trans hTransport.symm
  have hDualSubseqBounded :
      Bornology.IsBounded (Set.range fun k : ℕ => xStarSeq (φ k)) :=
    hDualBounded.subset (by
      intro y hy
      rcases hy with ⟨k, rfl⟩
      exact ⟨φ k, rfl⟩)
  have hGradSubseqBounded :
      Bornology.IsBounded (Set.range fun k : ℕ => gradient f (primalSeq (φ k))) := by
    -- Rewrite the gradient subsequence as the image of the bounded dual subsequence under `e.symm`.
    have hImageBounded :
        Bornology.IsBounded
          (((e.symm : (Fin n → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n))) ''
            Set.range (fun k : ℕ => xStarSeq (φ k))) :=
      (e.symm : (Fin n → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n)).lipschitzWith.isBounded_image hDualSubseqBounded
    have hImageEq :
        (((e.symm : (Fin n → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n))) ''
            Set.range (fun k : ℕ => xStarSeq (φ k))) =
          Set.range (fun k : ℕ => gradient f (primalSeq (φ k))) := by
      ext y
      constructor
      · rintro ⟨xStar, hxStar, rfl⟩
        rcases hxStar with ⟨k, rfl⟩
        refine ⟨k, ?_⟩
        calc
          gradient f (primalSeq (φ k)) = e.symm (e (gradient f (primalSeq (φ k)))) := by simp
          _ = e.symm (xStarSeq (φ k)) := by rw [hDualSubgradientEq (φ k)]
      · rintro ⟨k, rfl⟩
        refine ⟨xStarSeq (φ k), ⟨k, rfl⟩, ?_⟩
        calc
          e.symm (xStarSeq (φ k)) = e.symm (e (gradient f (primalSeq (φ k)))) := by
            rw [hDualSubgradientEq (φ k)]
          _ = gradient f (primalSeq (φ k)) := by simp
    exact hImageEq ▸ hImageBounded
  rcases
      (isBounded_iff_forall_norm_le
        (s := Set.range fun k : ℕ => gradient f (primalSeq (φ k)))).1
        hGradSubseqBounded with
    ⟨R, hR⟩
  have hGradNotTend :
      ¬ Filter.Tendsto
        (fun k : ℕ => ‖gradient f (primalSeq (φ k))‖)
        Filter.atTop Filter.atTop := by
    intro hGradTend
    have hEventuallySmall :
        ∀ᶠ k : ℕ in Filter.atTop, ‖gradient f (primalSeq (φ k))‖ ≤ R :=
      Filter.Eventually.of_forall (fun k => hR _ ⟨k, rfl⟩)
    have hEventuallyLarge :
        ∀ᶠ k : ℕ in Filter.atTop, R + 1 ≤ ‖gradient f (primalSeq (φ k))‖ :=
      (Filter.tendsto_atTop.1 hGradTend) (R + 1)
    have hFalse : ∀ᶠ k : ℕ in Filter.atTop, False :=
      (hEventuallySmall.and hEventuallyLarge).mono (fun _ hk =>
        (not_le_of_gt (lt_add_of_pos_right R zero_lt_one))
          (le_trans hk.2 hk.1))
    rcases Filter.eventually_atTop.mp hFalse with ⟨N, hN⟩
    exact hN N le_rfl
  -- The escaping primal subsequence violates the sequencewise blow-up hypothesis.
  exact
    hGradNotTend
      (hSeq (fun k : ℕ => primalSeq (φ k)) hNormTend)

private noncomputable def supportingSlopeEquiv (n : ℕ) :
    (Fin n → ℝ) ≃L[ℝ] StrongDual ℝ (Fin n → ℝ) :=
  ((dotProductEquiv ℝ (Fin n)).trans LinearMap.toContinuousLinearMap).toContinuousLinearEquiv

private theorem supportingSlopeEquiv_mem {n : ℕ} {G : (Fin n → ℝ) → EReal}
    (hG : (effective_domain G).Nonempty) {x z : Fin n → ℝ} :
    supportingSlopeEquiv n z ∈ strongDualSubdifferential G x ↔
      dotProductEquiv ℝ (Fin n) z ∈ subgradientInequalitySet G x := by
  rw [subgradientInequalitySet_eq_subdifferential_of_nonempty_domain hG]
  rfl

/-- Co-finiteness makes the Fenchel conjugate finite everywhere. Over a bounded sequence of
dual points, its subgradients then form a bounded sequence of primal witnesses. -/
private theorem isBounded_primalWitnesses_of_cofinite
    {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (hf_convex : ConvexOn ℝ (Set.univ : Set (EuclideanSpace ℝ (Fin n))) f)
    (hf_differentiable : Differentiable ℝ f)
    (xStarSeq xSeq : ℕ → Fin n → ℝ) :
    let e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] (Fin n → ℝ) := EuclideanSpace.equiv (Fin n) ℝ
    let fFin : (Fin n → ℝ) → ℝ := fun y => f (e.symm y)
    let F : (Fin n → ℝ) → EReal := fun y => (fFin y : EReal)
    ERealConvex.IsCofinite (fun x => (fFin x : EReal)) →
      Bornology.IsBounded (Set.range xStarSeq) →
      (∀ i : ℕ, dotProductEquiv ℝ (Fin n) (xSeq i) ∈
          subgradientInequalitySet (ERealConvex.fenchelConjugate F) (xStarSeq i)) →
      Bornology.IsBounded (Set.range xSeq) := by
  intro e fFin F hcofinite hDualBounded hWitness
  let G := ERealConvex.fenchelConjugate F
  have hc : ConvexOn ℝ Set.univ fFin := by
    simpa [fFin, Function.comp_def] using hf_convex.comp_linearMap e.symm.toLinearMap
  have hp : ProperConvexFunctionOn Set.univ G :=
    proper_fenchelConjugate_of_proper n hf_convex.properConvexFunctionOn_coe_comp_toLp
  have hdom : effective_domain G = Set.univ := by
    rw [← effectiveDomain_univ_eq_effective_domain]
    exact ((ERealConvex.isCofinite_coe_iff_fenchelConjugate_finite fFin hc).mp hcofinite).1
  have hd : (effective_domain G).Nonempty := by
    rw [hdom]
    exact ⟨0, mem_univ _⟩
  obtain ⟨R, hR⟩ := (isBounded_iff_forall_norm_le (s := Set.range xStarSeq)).mp hDualBounded
  have hb := subdifferential_biUnion_isBounded_of_isCompact_subset_interior G
    (Metric.closedBall 0 R) (fun y _ => hp.2.2 y (mem_univ y))
    ((convexFunctionOn_univ_iff_is_convex_function G).mp hp.1)
    (isCompact_closedBall _ _) (by rw [hdom, interior_univ]; exact subset_univ _)
  apply ((supportingSlopeEquiv n).symm.toContinuousLinearMap.lipschitzWith.isBounded_image hb).subset
  rintro _ ⟨i, rfl⟩
  refine ⟨supportingSlopeEquiv n (xSeq i), mem_iUnion₂.mpr ⟨xStarSeq i, ?_, ?_⟩,
    (supportingSlopeEquiv n).symm_apply_apply _⟩
  · simpa [Metric.mem_closedBall, dist_eq_norm] using hR _ (mem_range_self i)
  · exact (supportingSlopeEquiv_mem hd).mpr (hWitness i)

/-- If the gradient sends escaping sequences to escaping sequences, the domain of the
conjugate's subdifferential is closed. -/
private theorem isClosed_conjugate_subdiffDomain_of_gradient_escape
    {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (hf_convex : ConvexOn ℝ (Set.univ : Set (EuclideanSpace ℝ (Fin n))) f)
    (hf_differentiable : Differentiable ℝ f)
    (hSeq :
      ∀ xSeq : ℕ → EuclideanSpace ℝ (Fin n),
        Filter.Tendsto (fun i : ℕ => ‖xSeq i‖) Filter.atTop Filter.atTop →
        Filter.Tendsto (fun i : ℕ => ‖gradient f (xSeq i)‖) Filter.atTop Filter.atTop) :
    let e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] (Fin n → ℝ) := EuclideanSpace.equiv (Fin n) ℝ
    let fFin : (Fin n → ℝ) → ℝ := fun y => f (e.symm y)
    let F : (Fin n → ℝ) → EReal := fun y => (fFin y : EReal)
    IsClosed (subdifferential_domain (ERealConvex.fenchelConjugate F)) := by
  intro e fFin F
  let G := ERealConvex.fenchelConjugate F
  have hp : ProperConvexFunctionOn Set.univ G :=
    proper_fenchelConjugate_of_proper n hf_convex.properConvexFunctionOn_coe_comp_toLp
  have hd := properConvexFunctionOn_effectiveDomain_nonempty hp
  rw [effectiveDomain_univ_eq_effective_domain] at hd
  rw [← isSeqClosed_iff_isClosed]
  intro ys y hmem hy
  have hex (i : ℕ) : ∃ x : Fin n → ℝ,
      dotProductEquiv ℝ (Fin n) x ∈ subgradientInequalitySet G (ys i) := by
    obtain ⟨p, hp⟩ := mem_subdifferential_domain.mp (hmem i)
    obtain ⟨x, rfl⟩ := (dotProductEquiv ℝ (Fin n)).surjective p
    rw [subgradientInequalitySet_eq_subdifferential_of_nonempty_domain hd]
    exact ⟨x, hp⟩
  choose xs hxs using hex
  have hb := isBounded_primalWitnesses_of_gradient_escape f hf_convex hf_differentiable hSeq
    ys xs (Metric.isBounded_range_of_tendsto ys hy) hxs
  obtain ⟨x, _, φ, hφ, hx⟩ := tendsto_subseq_of_bounded hb (fun i => mem_range_self i)
  have hlim := mem_strongDualSubdifferential_of_tendsto_subgradient_sequences G
    (fenchelConjugate_closedConvex (n := n) (f := F)).1
    (fun i => supportingSlopeEquiv n (xs (φ i))) (fun i => ys (φ i))
    (fun i => (supportingSlopeEquiv_mem hd).mpr (hxs (φ i)))
    ((supportingSlopeEquiv n).continuous.continuousAt.tendsto.comp hx)
    (hy.comp hφ.tendsto_atTop)
  exact mem_subdifferential_domain.mpr
    ⟨dotProductEquiv ℝ (Fin n) x, mem_strongDualSubdifferential.mp hlim⟩

/-- If the gradient sends escaping sequences to escaping sequences, each nonempty dual
subdifferential is bounded. A supporting normal at a boundary point would give an
unbounded ray, so the subdifferential domain is exactly the effective-domain interior. -/
private theorem conjugate_subdiffDomain_eq_interior_of_gradient_escape
    {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (hf_convex : ConvexOn ℝ (Set.univ : Set (EuclideanSpace ℝ (Fin n))) f)
    (hf_differentiable : Differentiable ℝ f)
    (hSeq :
      ∀ xSeq : ℕ → EuclideanSpace ℝ (Fin n),
        Filter.Tendsto (fun i : ℕ => ‖xSeq i‖) Filter.atTop Filter.atTop →
        Filter.Tendsto (fun i : ℕ => ‖gradient f (xSeq i)‖) Filter.atTop Filter.atTop) :
    let e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] (Fin n → ℝ) := EuclideanSpace.equiv (Fin n) ℝ
    let fFin : (Fin n → ℝ) → ℝ := fun y => f (e.symm y)
    let F : (Fin n → ℝ) → EReal := fun y => (fFin y : EReal)
    subdifferential_domain (ERealConvex.fenchelConjugate F) =
      interior (effectiveDomain (Set.univ : Set (Fin n → ℝ)) (ERealConvex.fenchelConjugate F)) := by
  intro e fFin F
  let G := ERealConvex.fenchelConjugate F
  have hp : ProperConvexFunctionOn Set.univ G :=
    proper_fenchelConjugate_of_proper n hf_convex.properConvexFunctionOn_coe_comp_toLp
  have hd := properConvexFunctionOn_effectiveDomain_nonempty hp
  rw [effectiveDomain_univ_eq_effective_domain] at hd
  have hc := (convexFunctionOn_univ_iff_is_convex_function G).mp hp.1
  have hfib {y : Fin n → ℝ} {q : Module.Dual ℝ (Fin n → ℝ)} :
      q ∈ subgradientInequalitySet G y ↔ q ∈ subdifferential G y := by
    rw [subgradientInequalitySet_eq_subdifferential_of_nonempty_domain hd]
  rw [effectiveDomain_univ_eq_effective_domain]
  ext y
  constructor
  · intro hy
    by_contra hyInt
    obtain ⟨p, hpne, hpmax⟩ := supporting_hyperplane_of_not_mem_interior hd
      (effective_domain_convex_of_is_convex_function hc) hyInt
    obtain ⟨q, hq⟩ := mem_subdifferential_domain.mp hy
    let D := dotProductEquiv ℝ (Fin n)
    let v := D.symm p.toLinearMap
    let z := D.symm q
    have hv : v ≠ 0 := by
      intro hv
      apply hpne
      ext u
      have h := congrArg (fun l : Module.Dual ℝ (Fin n → ℝ) => l u) (congrArg D hv)
      simpa [v] using h
    have hray (k : ℕ) : D (z + (k : ℝ) • v) ∈ subgradientInequalitySet G y := by
      apply hfib.mpr
      rw [mem_subdifferential, is_subgradient_at_iff_forall_mem_effective_domain] at hq ⊢
      refine ⟨hq.1, fun u hu => ?_⟩
      have hnorm : p (u - y) ≤ 0 := by rw [map_sub]; linarith [hpmax u hu]
      have hle : D (z + (k : ℝ) • v) (u - y) ≤ q (u - y) := by
        simp only [map_add, map_smul, z, v, LinearEquiv.apply_symm_apply,
          LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
        apply add_le_of_nonpos_right
        exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg k) hnorm
      exact le_trans (add_le_add_right (EReal.coe_le_coe_iff.mpr hle) _) (hq.2 u hu)
    have hconst : Bornology.IsBounded (range (fun _ : ℕ => y)) :=
      (isBounded_iff_forall_norm_le).mpr ⟨‖y‖, by rintro _ ⟨i, rfl⟩; exact le_rfl⟩
    have hb := isBounded_primalWitnesses_of_gradient_escape f hf_convex hf_differentiable hSeq
      (fun _ => y) (fun k => z + (k : ℝ) • v) hconst hray
    obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hb
    have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    obtain ⟨k, hk⟩ := exists_nat_gt ((R + ‖z‖) / ‖v‖)
    have hk' : R + ‖z‖ < (k : ℝ) * ‖v‖ := (div_lt_iff₀ hvpos).mp hk
    have htri := norm_sub_le (z + (k : ℝ) • v) z
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg k)] at htri
    linarith [hR _ (mem_range_self k)]
  · intro hy
    exact mem_subdifferential_domain.mpr (subdifferential_nonempty_at_interior_point G y hc hy)

/-- If the gradient sends escaping sequences to escaping sequences, the conjugate has a
nonempty clopen subdifferential domain. It is finite everywhere, yielding co-finiteness. -/
private theorem isCofinite_of_gradient_escape
    {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (hf_convex : ConvexOn ℝ (Set.univ : Set (EuclideanSpace ℝ (Fin n))) f)
    (hf_differentiable : Differentiable ℝ f)
    (hSeq :
      ∀ xSeq : ℕ → EuclideanSpace ℝ (Fin n),
        Filter.Tendsto (fun i : ℕ => ‖xSeq i‖) Filter.atTop Filter.atTop →
        Filter.Tendsto (fun i : ℕ => ‖gradient f (xSeq i)‖) Filter.atTop Filter.atTop) :
    let e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] (Fin n → ℝ) := EuclideanSpace.equiv (Fin n) ℝ
    let fFin : (Fin n → ℝ) → ℝ := fun x => f (e.symm x)
    let F : (Fin n → ℝ) → EReal := fun x => (fFin x : EReal)
    ERealConvex.IsCofinite (fun x => (fFin x : EReal)) := by
  intro e fFin F
  let G := ERealConvex.fenchelConjugate F
  have hc : ConvexOn ℝ Set.univ fFin := by
    simpa [fFin, Function.comp_def] using hf_convex.comp_linearMap e.symm.toLinearMap
  have hp : ProperConvexFunctionOn Set.univ G :=
    proper_fenchelConjugate_of_proper n hf_convex.properConvexFunctionOn_coe_comp_toLp
  have hd := properConvexFunctionOn_effectiveDomain_nonempty hp
  rw [effectiveDomain_univ_eq_effective_domain] at hd
  have heq : subdifferential_domain G = interior (effectiveDomain Set.univ G) :=
    conjugate_subdiffDomain_eq_interior_of_gradient_escape f hf_convex hf_differentiable hSeq
  have hclosed : IsClosed (subdifferential_domain G) :=
    isClosed_conjugate_subdiffDomain_of_gradient_escape f hf_convex hf_differentiable hSeq
  have hnonempty : (interior (effectiveDomain Set.univ G)).Nonempty := by
    apply Nonempty.mono (le_of_eq heq)
    refine ⟨e (gradient f 0), mem_subdifferential_domain.mpr ⟨dotProductEquiv ℝ (Fin n) (e 0), ?_⟩⟩
    rw [← subgradientInequalitySet_eq_subdifferential_of_nonempty_domain hd]
    exact mem_conjugate_subgradient_at_coordinateGradient f hf_convex hf_differentiable 0
  have hclopen : IsClopen (interior (effectiveDomain Set.univ G)) :=
    ⟨heq ▸ hclosed, isOpen_interior⟩
  have hall := (isClopen_iff.mp hclopen).resolve_left hnonempty.ne_empty
  apply (ERealConvex.isCofinite_coe_iff_fenchelConjugate_finite fFin hc).mpr
  refine ⟨eq_univ_of_univ_subset ?_, fun y => hp.2.2 y (mem_univ y)⟩
  intro y hy
  have hy' : y ∈ interior (effectiveDomain Set.univ G) := hall.symm ▸ hy
  exact interior_subset hy'

/-- A differentiable convex function on Euclidean space has a co-finite coordinate lift
exactly when gradient norms tend to infinity along every sequence whose norms tend to infinity. -/
theorem isCofinite_iff_gradient_norm_tendsto_atTop
    {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (hf_convex : ConvexOn ℝ (Set.univ : Set (EuclideanSpace ℝ (Fin n))) f)
    (hf_differentiable : Differentiable ℝ f) :
    let fFin : (Fin n → ℝ) → ℝ := fun x => f ((EuclideanSpace.equiv (Fin n) ℝ).symm x)
    ERealConvex.IsCofinite (fun x => (fFin x : EReal)) ↔
      ∀ xSeq : ℕ → EuclideanSpace ℝ (Fin n),
        Filter.Tendsto (fun i : ℕ => ‖xSeq i‖) Filter.atTop Filter.atTop →
        Filter.Tendsto (fun i : ℕ => ‖gradient f (xSeq i)‖) Filter.atTop Filter.atTop := by
  intro fFin
  constructor
  · intro hcofinite xSeq hxTend
    let e := EuclideanSpace.equiv (Fin n) ℝ
    by_contra hGradNotTend
    have hex : ∃ R : ℝ, ∃ᶠ i in atTop, ‖gradient f (xSeq i)‖ < R := by
      simpa only [tendsto_atTop, not_forall, not_eventually, not_le] using hGradNotTend
    obtain ⟨R, hR⟩ := hex
    obtain ⟨φ, hφmono, hφlt⟩ := extraction_of_frequently_atTop hR
    have hφBounded (k : ℕ) := (hφlt k).le
    have hGradientSubseqBounded :
        Bornology.IsBounded (Set.range fun k : ℕ => gradient f (xSeq (φ k))) := by
      -- The extracted subsequence keeps the gradient norm uniformly bounded by `R`.
      refine (isBounded_iff_forall_norm_le (s := Set.range fun k : ℕ => gradient f (xSeq (φ k)))).2 ?_
      refine ⟨R, ?_⟩
      intro y hy
      rcases hy with ⟨k, rfl⟩
      exact hφBounded k
    have hDualSubseqImageBounded :
        Bornology.IsBounded
          (((e : EuclideanSpace ℝ (Fin n) →L[ℝ] (Fin n → ℝ)) ''
            Set.range (fun k : ℕ => gradient f (xSeq (φ k))))) :=
      (e : EuclideanSpace ℝ (Fin n) →L[ℝ] (Fin n → ℝ)).lipschitzWith.isBounded_image hGradientSubseqBounded
    have hDualSubseqImageEq :
        (((e : EuclideanSpace ℝ (Fin n) →L[ℝ] (Fin n → ℝ)) ''
            Set.range (fun k : ℕ => gradient f (xSeq (φ k))))) =
          Set.range (fun k : ℕ => e (gradient f (xSeq (φ k)))) := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        rcases hx with ⟨k, rfl⟩
        exact ⟨k, rfl⟩
      · rintro ⟨k, rfl⟩
        exact ⟨gradient f (xSeq (φ k)), ⟨k, rfl⟩, rfl⟩
    have hDualSubseqBounded :
        Bornology.IsBounded (Set.range fun k : ℕ => e (gradient f (xSeq (φ k)))) :=
      hDualSubseqImageEq ▸ hDualSubseqImageBounded
    have hDualWitness (k : ℕ) :=
      mem_conjugate_subgradient_at_coordinateGradient f hf_convex hf_differentiable (xSeq (φ k))
    have hCoordinateSubseqBounded :
        Bornology.IsBounded (Set.range fun k : ℕ => e (xSeq (φ k))) :=
      isBounded_primalWitnesses_of_cofinite
        (f := f) hf_convex hf_differentiable
        (xStarSeq := fun k : ℕ => e (gradient f (xSeq (φ k))))
        (xSeq := fun k : ℕ => e (xSeq (φ k)))
        hcofinite hDualSubseqBounded hDualWitness
    have hPrimalSubseqImageBounded :
        Bornology.IsBounded
          (((e.symm : (Fin n → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n)) ''
            Set.range (fun k : ℕ => e (xSeq (φ k))))) :=
      e.symm.toContinuousLinearMap.lipschitzWith.isBounded_image hCoordinateSubseqBounded
    have hPrimalSubseqImageEq :
        (((e.symm : (Fin n → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n)) ''
            Set.range (fun k : ℕ => e (xSeq (φ k))))) =
          Set.range (fun k : ℕ => xSeq (φ k)) := by
      ext y
      constructor
      · rintro ⟨xCoord, hxCoord, rfl⟩
        rcases hxCoord with ⟨k, rfl⟩
        refine ⟨k, ?_⟩
        simp [e]
      · rintro ⟨k, rfl⟩
        exact ⟨e (xSeq (φ k)), ⟨k, rfl⟩, by simp [e]⟩
    have hPrimalSubseqBounded :
        Bornology.IsBounded (Set.range fun k : ℕ => xSeq (φ k)) :=
      hPrimalSubseqImageEq ▸ hPrimalSubseqImageBounded
    have hxSubseqTend :
        Filter.Tendsto (fun k : ℕ => ‖xSeq (φ k)‖) Filter.atTop Filter.atTop :=
      hxTend.comp hφmono.tendsto_atTop
    rcases
        (isBounded_iff_forall_norm_le (s := Set.range fun k : ℕ => xSeq (φ k))).1
          hPrimalSubseqBounded with
      ⟨M, hM⟩
    have hEventuallySmall :
        ∀ᶠ k : ℕ in Filter.atTop, ‖xSeq (φ k)‖ ≤ M :=
      Filter.Eventually.of_forall (fun k => hM _ ⟨k, rfl⟩)
    have hEventuallyLarge :
        ∀ᶠ k : ℕ in Filter.atTop, M + 1 ≤ ‖xSeq (φ k)‖ :=
      (Filter.tendsto_atTop.1 hxSubseqTend) (M + 1)
    have hFalse : ∀ᶠ k : ℕ in Filter.atTop, False :=
      (hEventuallySmall.and hEventuallyLarge).mono (fun _ hk =>
        (not_le_of_gt (lt_add_of_pos_right M zero_lt_one))
          (le_trans hk.2 hk.1))
    rcases Filter.eventually_atTop.mp hFalse with ⟨N, hN⟩
    exact hN N le_rfl
  · intro hSeq
    exact
      isCofinite_of_gradient_escape
        (f := f) hf_convex hf_differentiable hSeq

end ReasLib
