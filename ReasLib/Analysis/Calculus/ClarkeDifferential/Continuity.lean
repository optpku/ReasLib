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
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.Semicontinuity.Hemicontinuity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Upper hemicontinuity of the Clarke differential

At a point where a function is locally Lipschitz, its Clarke differential in the
weak dual is the intersection over positive radii of the weak-* closed convex
hulls of all Clarke subgradients at points in the corresponding closed balls.
In finite dimension the Clarke differential is upper hemicontinuous on the
locally Lipschitz locus, in both the weak and strong dual formulations.
-/

public section

noncomputable section

open scoped BigOperators ClarkeDifferential ClarkeDirectionalDerivative Pointwise Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- An evaluation halfspace in `WeakDual ℝ E` is stable under
weak-* closed convex hull. -/
private lemma eval_halfspace_closedConvexHull_subset
    (d : E) (c : ℝ) {s : Set (WeakDual ℝ E)}
    (hs : s ⊆ {η : WeakDual ℝ E | η d ≤ c}) :
    closedConvexHull ℝ s ⊆ {η : WeakDual ℝ E | η d ≤ c} := by
  -- The target halfspace is weak-* closed because evaluation at `d` is continuous.
  have hclosed : IsClosed {η : WeakDual ℝ E | η d ≤ c} :=
    isClosed_le (WeakDual.eval_continuous d) continuous_const
  -- The same halfspace is convex because evaluation at `d` is linear.
  have hconv : Convex ℝ {η : WeakDual ℝ E | η d ≤ c} := by
    simpa using
      convex_halfSpace_le
        (show IsLinearMap ℝ (fun η : WeakDual ℝ E ↦ η d) by
          refine ⟨?_, ?_⟩
          · intro x y
            rfl
          · intro a x
            rfl)
        c
  exact closedConvexHull_min hs hconv hclosed

/-- Upper semicontinuity of the Clarke directional derivative
at `(x, d)` gives a closed-ball neighborhood on which the fixed-direction support values stay
below `clarkeDirectionalDerivReal f x d + ε`. -/
private lemma clarkeDirectionalDeriv_nearby_le_of_upperSemicontinuousAt
    (f : E → ℝ) (x d : E) (h_local : LocallyLipschitzAt f x) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ y ∈ Metric.closedBall x δ,
      fᵒ(y; d) ≤ (((clarkeDirectionalDerivReal f x d + ε : ℝ)) : EReal) := by
  let F : E → EReal := fun y ↦ fᵒ(y; d)
  have husc_pair : UpperSemicontinuousAt (fun p : E × E ↦ fᵒ(p.1; p.2)) (x, d) :=
    clarkeDirectionalDerivative_upperSemicontinuousAt (f := f) (x := x) h_local d
  have hcont : ContinuousAt (fun y : E ↦ (y, d)) x :=
    (continuous_id.prodMk continuous_const).continuousAt
  have husc : UpperSemicontinuousAt F x := by
    -- Fix the direction `e = d` in the joint upper-semicontinuity theorem.
    convert husc_pair.comp (g := fun y : E ↦ (y, d)) hcont using 1
    ext y
    simp [F]
  have hstrict_real :
      clarkeDirectionalDerivReal f x d < clarkeDirectionalDerivReal f x d + ε := by
    linarith
  have hstrict :
      F x < (((clarkeDirectionalDerivReal f x d + ε : ℝ)) : EReal) := by
    -- Replace the base value by the finite real-valued Clarke derivative before lifting the
    -- strict inequality from `ℝ` to `EReal`.
    change fᵒ(x; d) < (((clarkeDirectionalDerivReal f x d + ε : ℝ)) : EReal)
    rw [← coe_clarkeDirectionalDerivReal_of_locallyLipschitzAt f x d h_local]
    exact_mod_cast hstrict_real
  rw [upperSemicontinuousAt_iff] at husc
  have h_event :
      ∀ᶠ y in nhds x, F y < (((clarkeDirectionalDerivReal f x d + ε : ℝ)) : EReal) :=
    husc _ hstrict
  obtain ⟨δ, hδ, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1 h_event
  refine ⟨δ, hδ, ?_⟩
  intro y hy
  -- The closed ball produced by the neighborhood basis is exactly the uniform region we need.
  exact le_of_lt (hball hy)

/-- If `f` is Lipschitz near `x`, then the weak-* image of
`(∂ᶜ f) x` in `WeakDual ℝ E` is the intersection over all radii `δ > 0` of the weak-*
closed convex hulls of the unions of the nearby weak-* images of the Clarke differentials
`(∂ᶜ f) y` for `y ∈ Metric.closedBall x δ`. -/
theorem toWeakDual_image_clarkeDifferential_eq_iInter_closedConvexHull_iUnion
    (f : E → ℝ) (x : E) (h_local : LocallyLipschitzAt f x) :
    StrongDual.toWeakDual '' (∂ᶜ f) x =
      ⋂ (δ : ℝ) (_ : 0 < δ),
        closedConvexHull ℝ
          (⋃ y ∈ Metric.closedBall x δ, StrongDual.toWeakDual '' (∂ᶜ f) y) := by
  classical
  refine Set.Subset.antisymm ?_ ?_
  · intro ξ hξ
    rw [Set.mem_iInter]
    intro δ
    rw [Set.mem_iInter]
    intro hδ
    -- The nearby union already contains the base fiber at `y = x`.
    exact (subset_closedConvexHull (𝕜 := ℝ)) <|
      Set.mem_iUnion.2 ⟨x, Set.mem_iUnion.2 ⟨Metric.mem_closedBall_self hδ.le, hξ⟩⟩
  · intro ξ hξ
    have h_conv :
        Convex ℝ (StrongDual.toWeakDual '' (∂ᶜ f) x) := by
      -- The target set is the linear image of the convex Clarke differential.
      simpa using
        (convex_clarkeDifferential_of_locallyLipschitzAt f x h_local).linear_image
          (StrongDual.toWeakDual.toLinearMap : StrongDual ℝ E →ₗ[ℝ] (WeakDual ℝ E))
    have h_closed :
        IsClosed (StrongDual.toWeakDual '' (∂ᶜ f) x) := by
      -- Weak-* compactness gives closedness in the Hausdorff weak dual.
      exact
        (isCompact_toWeakDual_image_clarkeDifferential_of_locallyLipschitzAt f x h_local).isClosed
    rw [WeakDual.mem_closedConvex_iff_eval_le h_conv h_closed]
    intro d
    obtain ⟨ξmax, hξmax_mem, hξmax_eval⟩ :=
      (isGreatest_eval_clarkeDifferential
        f x d h_local).1
    refine ⟨StrongDual.toWeakDual ξmax, ⟨ξmax, hξmax_mem, rfl⟩, ?_⟩
    have hξ_le : ξ d ≤ clarkeDirectionalDerivReal f x d := by
      by_contra hlt
      have hε : 0 < (ξ d - clarkeDirectionalDerivReal f x d) / 2 := by
        linarith
      obtain ⟨δ, hδ, hnear⟩ :=
        clarkeDirectionalDeriv_nearby_le_of_upperSemicontinuousAt f x d h_local hε
      have hmemδ :
          ξ ∈ closedConvexHull ℝ
            (⋃ y ∈ Metric.closedBall x δ, StrongDual.toWeakDual '' (∂ᶜ f) y) := by
        exact Set.mem_iInter.1 (Set.mem_iInter.1 hξ δ) hδ
      have hhalfspace :
          closedConvexHull ℝ
              (⋃ y ∈ Metric.closedBall x δ, StrongDual.toWeakDual '' (∂ᶜ f) y) ⊆
            {η : WeakDual ℝ E |
              η d ≤ clarkeDirectionalDerivReal f x d + (ξ d - clarkeDirectionalDerivReal f x d) / 2} := by
        refine eval_halfspace_closedConvexHull_subset d _ ?_
        intro η hη
        rcases Set.mem_iUnion.1 hη with ⟨y, hη⟩
        rcases Set.mem_iUnion.1 hη with ⟨hy, hη⟩
        rcases hη with ⟨ζ, hζ, rfl⟩
        have hζ_mem :
            (((ζ d : ℝ)) : EReal) ≤ fᵒ(y; d) := by
          exact (mem_clarkeDifferential_iff (f := f) (x := y) ζ).1 hζ d
        have hζ_near :
            fᵒ(y; d) ≤
              (((clarkeDirectionalDerivReal f x d +
                    (ξ d - clarkeDirectionalDerivReal f x d) / 2 : ℝ)) : EReal) :=
          hnear y hy
        show (StrongDual.toWeakDual ζ) d ≤
            clarkeDirectionalDerivReal f x d +
              (ξ d - clarkeDirectionalDerivReal f x d) / 2
        exact_mod_cast (hζ_mem.trans hζ_near)
      have hbound : ξ d ≤
          clarkeDirectionalDerivReal f x d + (ξ d - clarkeDirectionalDerivReal f x d) / 2 :=
        hhalfspace hmemδ
      have hgt : clarkeDirectionalDerivReal f x d < ξ d := lt_of_not_ge hlt
      linarith
    -- The maximizing subgradient at `x` closes the support inequality.
    calc
      ξ d ≤ clarkeDirectionalDerivReal f x d := hξ_le
      _ = ξmax d := by
        simpa using hξmax_eval.symm
      _ = (StrongDual.toWeakDual ξmax) d := by
        rfl

/-- In finite dimension, the weak-* image of the Clarke
differential is upper hemicontinuous on the local-Lipschitz locus. -/
lemma toWeakDual_image_clarkeDifferential_upperHemicontinuousOn
    [FiniteDimensional ℝ E] (f : E → ℝ) :
    UpperHemicontinuousOn
      (fun x : E ↦ StrongDual.toWeakDual '' (∂ᶜ f) x)
      {x : E | LocallyLipschitzAt f x} := by
  classical
  let F : E → Set (WeakDual ℝ E) := fun y ↦ StrongDual.toWeakDual '' (∂ᶜ f) y
  refine UpperHemicontinuousOn.of_frequently ?_
  intro x hx t ht hfreq
  rcases locallyLipschitzAt_iff.mp hx with ⟨ε, hε, K, hK⟩
  have hε2 : 0 < ε / 2 := by positivity
  let B : Set (WeakDual ℝ E) :=
    WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ E) (K : ℝ)
  have hseqCompactB : IsSeqCompact B := by
    simpa [B] using
      (WeakDual.isSeqCompact_closedBall (𝕜 := ℝ) (E := E) (x' := (0 : StrongDual ℝ E)) (r := (K : ℝ)))
  have hbounded_near :
      ∀ᶠ y in nhdsWithin x {y : E | LocallyLipschitzAt f y}, F y ⊆ B := by
    have hball_nhds :
        Metric.closedBall x (ε / 2) ∈ nhdsWithin x {y : E | LocallyLipschitzAt f y} :=
      mem_nhdsWithin_of_mem_nhds <| Metric.closedBall_mem_nhds x hε2
    filter_upwards [hball_nhds] with y hy η hη
    rcases hη with ⟨ξ, hξ, rfl⟩
    have hy' : y ∈ Metric.closedBall x (ε / 2) := hy
    have hsubset : Metric.closedBall y (ε / 2) ⊆ Metric.closedBall x ε := by
      intro z hz
      rw [Metric.mem_closedBall] at hy' hz ⊢
      calc
        dist z x ≤ dist z y + dist y x := dist_triangle _ _ _
        _ ≤ ε / 2 + ε / 2 := by gcongr
        _ = ε := by ring
    have hξ_norm : ‖ξ‖ ≤ (K : ℝ) :=
      norm_le_of_mem_clarkeDifferential_of_closedBallLipschitz
        f y K ⟨ε / 2, hε2, hK.mono hsubset⟩ hξ
    change ξ ∈ Metric.closedBall (0 : StrongDual ℝ E) (K : ℝ)
    simpa [Metric.mem_closedBall, dist_eq_norm] using hξ_norm
  obtain ⟨xseq, hxseq, hxmem⟩ := Filter.exists_seq_forall_of_frequently hfreq
  choose ξseq hξmem using hxmem
  have hξeventB : ∀ᶠ n in Filter.atTop, ξseq n ∈ B := by
    filter_upwards [hxseq.eventually hbounded_near] with n hn
    exact hn (hξmem n).1
  obtain ⟨ξ₀, -, φ, hφ, hξφ⟩ := hseqCompactB.subseq_of_frequently_in (x := ξseq) <| by
    exact hξeventB.frequently
  have hξ₀_mem_t : ξ₀ ∈ t := by
    exact ht.mem_of_tendsto hξφ <| Filter.Eventually.of_forall fun n ↦ (hξmem (φ n)).2
  have hξ₀_mem_Fx : ξ₀ ∈ F x := by
    dsimp [F]
    rw [toWeakDual_image_clarkeDifferential_eq_iInter_closedConvexHull_iUnion f x hx, Set.mem_iInter]
    intro δ
    rw [Set.mem_iInter]
    intro hδ
    have hball_event :
        ∀ᶠ n in Filter.atTop, xseq (φ n) ∈ Metric.closedBall x δ := by
      exact (hxseq.comp hφ.tendsto_atTop).eventually <|
        mem_nhdsWithin_of_mem_nhds <| Metric.closedBall_mem_nhds x hδ
    have hHull_event :
        ∀ᶠ n in Filter.atTop,
          ξseq (φ n) ∈
            closedConvexHull ℝ (⋃ y ∈ Metric.closedBall x δ, F y) := by
      filter_upwards [hball_event] with n hn
      exact subset_closedConvexHull (𝕜 := ℝ) <|
        Set.mem_iUnion.2 ⟨xseq (φ n), Set.mem_iUnion.2 ⟨hn, (hξmem (φ n)).1⟩⟩
    exact isClosed_closedConvexHull.mem_of_tendsto hξφ hHull_event
  exact ⟨ξ₀, hξ₀_mem_Fx, hξ₀_mem_t⟩

/-- In finite dimension, the norm-dual and weak-* dual
topologies agree along the canonical dual identification. -/
private lemma isInducing_toWeakDual_of_finiteDimensional [FiniteDimensional ℝ E] :
    Topology.IsInducing (StrongDual.toWeakDual : StrongDual ℝ E → WeakDual ℝ E) := by
  let e : StrongDual ℝ E ≃ₗ[ℝ] (WeakDual ℝ E) := StrongDual.toWeakDual
  simpa using
    (e.toContinuousLinearEquiv.toHomeomorph.isInducing :
      Topology.IsInducing (e : StrongDual ℝ E → WeakDual ℝ E))

/-- If `E` is finite-dimensional, then the Clarke differential
`∂ f` is upper hemicontinuous on the locus where `f` is locally Lipschitz. -/
theorem clarkeDifferential_upperHemicontinuousOn_of_finiteDimensional
    [FiniteDimensional ℝ E] (f : E → ℝ) :
    UpperHemicontinuousOn (∂ᶜ f) {x : E | LocallyLipschitzAt f x} := by
  -- Use upper hemicontinuity of the weak-* image correspondence,
  -- then pull it back along the finite-dimensional dual identification.
  have hweak :
      UpperHemicontinuousOn
        (fun x : E ↦ StrongDual.toWeakDual '' (∂ᶜ f) x)
        {x : E | LocallyLipschitzAt f x} :=
    toWeakDual_image_clarkeDifferential_upperHemicontinuousOn f
  have hrange :
      Set.range (StrongDual.toWeakDual : StrongDual ℝ E → WeakDual ℝ E) = Set.univ := by
    ext ξ
    constructor
    · intro _
      simp
    · intro _
      rcases StrongDual.toWeakDual.surjective ξ with ⟨η, rfl⟩
      exact ⟨η, rfl⟩
  simpa [Set.preimage_image_eq, StrongDual.toWeakDual.injective] using
    hweak.isInducing_comp
      (i := (StrongDual.toWeakDual : StrongDual ℝ E → WeakDual ℝ E))
      isInducing_toWeakDual_of_finiteDimensional
      (by simpa [hrange] using (isClosed_univ : IsClosed (Set.univ : Set (WeakDual ℝ E))))
