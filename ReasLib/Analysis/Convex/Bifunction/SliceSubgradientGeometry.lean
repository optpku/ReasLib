/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Changyu Zou, Chenyi Li, Guangxuan Pan, Pengfei Hao, Qiming Dai, Shu Miao, Siyuan Shao, Suwu Wu, Wanli Ma, Weiran Shi, Xinyi Guo, Xuran Sun, Yifan Bai, Yijie Wang, Yunfei Zhang, Yunxi Duan, Yuhao Jiang, Zebo Liu, Zhiyan Wang, Zichen Wang, xdedlhqhw
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Bifunction.SliceDerivative
public import ReasLib.Analysis.Convex.SubdifferentialBounded
public import ReasLib.Analysis.Convex.SubgradientDirectionalDerivative
public import ReasLib.Analysis.Convex.FiniteDomain

/-!
# Geometry of partial supporting slopes

At an interior point of the finite domain of a concave-convex
bifunction, the supergradients of the first section and the
subgradients of the second section each form a nonempty, closed,
bounded convex set. Interiority passes to the two slices, and
reflection and negation reduce the first-section claim to the
corresponding result for a convex function.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 35.
-/

@[expose] public noncomputable section

namespace Bifunction

/-- Interiority in a product set implies interiority in both slices through the point. -/
theorem mem_interior_slices {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {S : Set (X × Y)} {x : X} {y : Y} (h : (x,y) ∈ interior S) :
    x ∈ interior {x' | (x',y) ∈ S} ∧ y ∈ interior {y' | (x,y') ∈ S} :=
  ⟨preimage_interior_subset_interior_preimage (continuous_id.prodMk continuous_const) h,
   preimage_interior_subset_interior_preimage (continuous_const.prodMk continuous_id) h⟩

/-- At an interior point of the finite domain of a convex function, its coordinate supporting
slopes form a nonempty, closed, bounded convex set. -/
theorem coordinateSubgradients_geometry {n : ℕ} (f : (Fin n → ℝ) → EReal) {x}
    (hc : ConvexFunction f) (hx : x ∈ interior (finite_domain f)) :
    let C := (dotProductEquiv ℝ (Fin n)) ⁻¹' subgradientInequalitySet f x
    C.Nonempty ∧ IsClosed C ∧ Bornology.IsBounded C ∧ Convex ℝ C := by
  let C := (dotProductEquiv ℝ (Fin n)) ⁻¹' subgradientInequalitySet f x
  have hconv := (convexFunctionOn_univ_iff_is_convex_function f).1 hc
  have hp := properExtendedRealFunctionOfConvexInteriorFiniteDomain f x hconv hx
  have hfin := mem_finite_domain_iff.mp (interior_subset hx)
  have hint : x ∈ interior (effective_domain f) := by
    rwa [← finite_domain_eq_effective_domain hp.ne_bot]
  obtain ⟨u,hu⟩ := subdifferential_nonempty_of_proper_at_interior hp hconv hint
  have hspec := ERealConvex.directional_subdiff_spec f hc x hfin u
  refine ⟨⟨(dotProductEquiv ℝ (Fin n)).symm u,?_⟩, hspec.2.1,?_,hspec.2.2.1⟩
  · change dotProductEquiv ℝ (Fin n) _ ∈ subgradientInequalitySet f x
    simpa using (mem_subdifferential_iff_mem_inequalitySet.mp hu).2
  have hbdd := subdifferential_bounded_at_interior_point f x (fun y _ => hp.ne_bot y) hconv hint
  let e : (Fin n → ℝ) ≃L[ℝ] StrongDual ℝ (Fin n → ℝ) :=
    ((dotProductEquiv ℝ (Fin n)).trans LinearMap.toContinuousLinearMap).toContinuousLinearEquiv
  have himg : e '' C = strongDualSubdifferential f x := by
    rw [strongDualSubdifferential_eq_image_subdifferential]
    let d := dotProductEquiv ℝ (Fin n)
    let j : Module.Dual ℝ (Fin n → ℝ) ≃ₗ[ℝ] StrongDual ℝ (Fin n → ℝ) := LinearMap.toContinuousLinearMap
    change (fun v => j (d v)) '' (d ⁻¹' subgradientInequalitySet f x) = j '' subdifferential f x
    rw [subgradientInequalitySet_eq_subdifferential (interior_subset hint), ← Set.image_image j d,
      Set.image_preimage_eq _ d.surjective]
  rw [← himg] at hbdd
  simpa [Set.image_image, Function.comp_def] using e.symm.lipschitzWith.isBounded_image hbdd

/-- A kernel that avoids bottom has a reflected negative first slice finite above everywhere. -/
theorem effectiveDomain_neg_reflect_eq_univ {m n : ℕ}
    {K : (Fin m → ℝ) → (Fin n → ℝ) → EReal} (h : ∀ x y, K x y ≠ ⊥) (v) :
    effective_domain (fun x => -K (-x) v) = Set.univ := by
  ext x
  simp [lt_top_iff_ne_top, h]

/-- At an interior finite point of a concave-convex kernel, each of its two partial supporting
slope sets is nonempty, closed, bounded, and convex. -/
theorem partialSubgradients_geometry {m n : ℕ}
    {K : (Fin m → ℝ) → (Fin n → ℝ) → EReal} {u v}
    (hc : ∀ y, ConvexFunction (fun x => -K x y)) (hv : ∀ x, ConvexFunction (K x))
    (hi : (u,v) ∈ interior (finite_domain (Function.uncurry K))) :
    let U := firstSupergradients K u v
    let V := (dotProductEquiv ℝ (Fin n)) ⁻¹' subgradientInequalitySet (K u) v
    U.Nonempty ∧ IsClosed U ∧ Bornology.IsBounded U ∧ Convex ℝ U ∧
      V.Nonempty ∧ IsClosed V ∧ Bornology.IsBounded V ∧ Convex ℝ V := by
  let g := fun x => -K (-x) v
  have hp : Continuous (fun x : Fin m → ℝ => (-x,v)) := continuous_neg.prodMk continuous_const
  have hz : -u ∈ (fun x : Fin m → ℝ => (-x,v)) ⁻¹' interior (finite_domain (Function.uncurry K)) := by
    simpa using hi
  have hg : -u ∈ interior (finite_domain g) := by
    apply interior_mono _ (preimage_interior_subset_interior_preimage hp hz)
    intro z h
    have a := mem_finite_domain_iff.mp h
    apply mem_finite_domain_iff.mpr
    exact ⟨by simpa [g] using a.2, by simpa [g] using a.1⟩
  have hU := coordinateSubgradients_geometry g (convex_reflectedFirstSlice hc v) hg
  dsimp only at hU ⊢
  change Set.Nonempty (_ ⁻¹' subgradientInequalitySet (fun x => -K (-x) v) (-u)) ∧ _ at hU
  rw [subgradient_eq_firstSupergradients (K := K) (u := u) (v := v)] at hU
  have hy := (mem_interior_slices hi).2
  have hV := coordinateSubgradients_geometry (K u) (hv u) hy
  exact ⟨hU.1,hU.2.1,hU.2.2.1,hU.2.2.2,hV⟩

end Bifunction
