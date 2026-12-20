/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.InnerPolarCone
import ReasLib.Analysis.Convex.ConeProjection
import ReasLib.Geometry.Convex.Cone.Hull
import ReasLib.Geometry.Convex.Cone.Closed
import Mathlib.Analysis.InnerProductSpace.Subspace
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Polar tests for finitely generated cones

A vector belongs to the cone of nonnegative linear combinations of a
finite family exactly when every vector pairing nonpositively with all
generators also pairs nonpositively with it. Equivalently, the intersection
of the singleton polar cones of the generators lies in the singleton
polar cone of the candidate vector. The argument uses the
finite-dimensional span of the generators and the candidate, so the
ambient real inner product space need not be complete.

## References

* Heinz H. Bauschke and Patrick L. Combettes, *Convex Analysis and Monotone Operator Theory in
  Hilbert Spaces*, Chapter 6.
-/

public section

open scoped BigOperators InnerProductSpace Set

universe u v

namespace Set

section

variable {ι : Type v} {𝓗 : Type u}
variable [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗]

/-- The inner polar cone is the dual cone for the negative real inner-product pairing. -/
private theorem polarCone_eq_polarDual (C : Set 𝓗) :
    Cᵒ⊖ = (PointedCone.dual (-innerₗ 𝓗) C : Set 𝓗) := by
  ext x
  change x ∈ Cᵒ⊖ ↔ x ∈ PointedCone.dual (-innerₗ 𝓗) C
  simp only [mem_polarCone_iff_forall_inner_nonpos, PointedCone.mem_dual,
    LinearMap.neg_apply, innerₗ_apply_apply, neg_nonneg]

/-- The pointed cone hull of a finite family is closed and thus defines a proper cone. -/
private noncomputable def finite_pointedConeHull_as_properCone
    (s : Finset ι) (u : ι → 𝓗) : ProperCone ℝ 𝓗 :=
  { toSubmodule := PointedCone.hull ℝ (u '' (s : Set ι))
    isClosed' := PointedCone.isClosed_hull_finset_image s u }

/-- For a family `u` indexed by a finite type, a vector `v` belongs to the pointed cone
of nonnegative linear combinations of the generators if and only if the intersection
of their singleton polar cones is contained in the polar cone of `{v}`. -/
theorem mem_hull_range_iff_polar_singletons_subset
    (hι : Finite ι) {u : ι → 𝓗} {v : 𝓗} :
    v ∈ (PointedCone.hull ℝ (range u) : Set 𝓗) ↔
      (⋂ i, ({u i} : Set 𝓗)ᵒ⊖) ⊆ ({v} : Set 𝓗)ᵒ⊖ := by
  classical
  -- Local instance justification (proof-local temporary data): enumerate all indices from hι for the finite sums over Finset.univ.
  letI : Fintype ι := @Fintype.ofFinite ι hι
  let U : Submodule ℝ 𝓗 := Submodule.span ℝ (insert v (Set.range u))
  have hdim : FiniteDimensional ℝ ↥U :=
    FiniteDimensional.span_of_finite (K := ℝ) ((Set.finite_range u).insert v)
  have hComplete : CompleteSpace ↥U :=
    @FiniteDimensional.complete ℝ ↥U _ _ _ _ _ _ _ _ hdim
  let uW : ι → ↥U := fun i ↦
    ⟨u i, by
      dsimp [U]
      exact Submodule.subset_span (Set.mem_insert_of_mem v (Set.mem_range_self i))⟩
  let vW : ↥U := ⟨v, by
    dsimp [U]
    exact Submodule.subset_span (by simp)⟩
  let K : ProperCone ℝ ↥U := finite_pointedConeHull_as_properCone (s := Finset.univ) uW
  have hcoeff :
      v ∈ (PointedCone.hull ℝ (Set.range u) : Set 𝓗) ↔
        ∃ a : ι → NNReal, ∑ i, (a i : ℝ) • u i = v := by
    -- Rewrite cone membership through the explicit finite conical-combination formula.
    simpa [Set.image_univ] using
      (PointedCone.mem_hull_finset_image_iff
        (s := (Finset.univ : Finset ι)) (x := u) (y := v))
  have hcoeffW :
      vW ∈ (PointedCone.hull ℝ (Set.range uW) : Set ↥U) ↔
        ∃ a : ι → NNReal, ∑ i, (a i : ℝ) • uW i = vW := by
    -- The same coefficient description holds in the finite-dimensional span `U`.
    simpa [Set.image_univ] using
      (PointedCone.mem_hull_finset_image_iff
        (s := (Finset.univ : Finset ι)) (x := uW) (y := vW))
  have hlift :
      v ∈ (PointedCone.hull ℝ (Set.range u) : Set 𝓗) ↔
        vW ∈ (PointedCone.hull ℝ (Set.range uW) : Set ↥U) := by
    constructor
    · intro hv
      rcases hcoeff.mp hv with ⟨a, ha⟩
      -- Coefficient representations lift verbatim to the finite-dimensional span.
      refine hcoeffW.mpr ⟨a, ?_⟩
      apply Subtype.ext
      change (Submodule.subtype U) (∑ i, (a i : ℝ) • uW i) = v
      rw [map_sum]
      simpa [uW] using ha
    · intro hv
      rcases hcoeffW.mp hv with ⟨a, ha⟩
      -- Forgetting back to the ambient space recovers the original conical combination.
      refine hcoeff.mpr ⟨a, ?_⟩
      have ha' := congrArg (Submodule.subtype U) ha
      simpa [uW, vW, map_sum] using ha'
  constructor
  · intro hv
    rcases hcoeff.mp hv with ⟨a, ha⟩
    intro x hx
    rw [Set.mem_polarCone_iff_forall_inner_nonpos]
    have hx_singleton (i : ι) : inner (𝕜 := ℝ) (u i) x ≤ 0 := by
      have hxi : x ∈ ({u i} : Set 𝓗)ᵒ⊖ := (Set.mem_iInter.mp hx) i
      exact
        (Set.mem_polarCone_iff_forall_inner_nonpos.mp hxi) (u i) (by simp)
    -- Evaluate the candidate polar vector on the conical-combination formula for `v`.
    have hinner_vx : inner (𝕜 := ℝ) v x ≤ 0 := by
      calc
        inner (𝕜 := ℝ) v x = inner (𝕜 := ℝ) (∑ i, (a i : ℝ) • u i) x := by
          rw [← ha]
        _ = ∑ i, inner (𝕜 := ℝ) ((a i : ℝ) • u i) x := by
          simpa using
            (sum_inner (s := (Finset.univ : Finset ι))
              (f := fun i ↦ (a i : ℝ) • u i) x)
        _ ≤ ∑ i, 0 := by
              refine Finset.sum_le_sum ?_
              intro i hi
              have hai : 0 ≤ (a i : ℝ) := by exact_mod_cast (a i).2
              simpa [real_inner_smul_left] using
                mul_le_mul_of_nonneg_left (hx_singleton i) hai
        _ = 0 := by simp
    simpa using hinner_vx
  · intro hsubset
    let hcheb : IsChebyshev (K : Set ↥U) :=
      @ProperCone.isChebyshev ↥U _ _ hComplete K
    let p : ↥U :=
      projectionPoint (K : Set ↥U) hcheb vW
    let r : ↥U := vW - p
    have hr_polar : r ∈ (K : Set ↥U)ᵒ⊖ := by
      -- The projection residual lies in the polar cone.
      simpa [p, r] using
        (@ProperCone.sub_mem_polarCone_of_eq_projectionPoint
          ↥U _ _ hComplete K (x := vW) (p := p) rfl)
    have hr_inter : (r : 𝓗) ∈ ⋂ i, ({u i} : Set 𝓗)ᵒ⊖ := by
      -- Every generator `u i` belongs to the cone `K`, so the residual lies in each singleton
      -- polar cone.
      rw [Set.mem_iInter]
      intro i
      rw [Set.mem_polarCone_iff_forall_inner_nonpos]
      intro y hy
      have huiK : uW i ∈ K := by
        simpa [K, finite_pointedConeHull_as_properCone, Set.image_univ] using
          (PointedCone.subset_hull (R := ℝ) (s := Set.range uW) (by
            exact Set.mem_range_self i))
      rcases Set.mem_singleton_iff.mp hy with rfl
      simpa [uW, r] using
        (Set.mem_polarCone_iff_forall_inner_nonpos.mp hr_polar) (uW i) huiK
    have hrv : (r : 𝓗) ∈ ({v} : Set 𝓗)ᵒ⊖ := hsubset hr_inter
    have hinner : inner (𝕜 := ℝ) vW (vW - p) ≤ 0 := by
      -- Feed the residual into the assumed singleton-polar inclusion.
      simpa [vW, p, r] using
        (Set.mem_polarCone_iff_forall_inner_nonpos.mp hrv) v (by simp)
    have hvW_mem : vW ∈ K := by
      -- The residual bound implies hull membership in the finite-dimensional span.
      simpa [p, hcheb] using
        (@ProperCone.mem_of_inner_sub_projectionPoint_nonpos ↥U _ _ hComplete K vW hinner)
    -- Forget the finite-dimensional embedding to recover ambient membership.
    exact hlift.mpr <| by
      simpa [K, finite_pointedConeHull_as_properCone, Set.image_univ] using hvW_mem

/-- A vector `v` belongs to the pointed cone generated by the finset image `u '' ↑s` if and only
if the intersection of the singleton polar cones for indices in `s` is contained in the polar cone
of `{v}`. -/
theorem mem_hull_finset_image_iff_polar_singletons_subset
    {s : Finset ι} {u : ι → 𝓗} {v : 𝓗} :
    v ∈ (PointedCone.hull ℝ (u '' (s : Set ι)) : Set 𝓗) ↔
      (⋂ i ∈ s, ({u i} : Set 𝓗)ᵒ⊖) ⊆ ({v} : Set 𝓗)ᵒ⊖ := by
  classical
  let uS : s → 𝓗 := fun i ↦ u i
  have himage : Set.range uS = u '' (s : Set ι) := (Set.image_eq_range u (s : Set ι)).symm
  have hiInter :
      (⋂ i : s, ({uS i} : Set 𝓗)ᵒ⊖) = ⋂ i ∈ s, ({u i} : Set 𝓗)ᵒ⊖ := by
    ext x
    simp [uS]
  -- Specialize the finite-type theorem to the subtype of indices lying in `s`.
  simpa only [himage, hiInter] using
    (mem_hull_range_iff_polar_singletons_subset
      (ι := s) (𝓗 := 𝓗) (hι := inferInstance) (u := uS) (v := v))

/-- The pointed cone hull of a finset image is the double dual of the image for the negative
inner-product pairing. -/
private theorem pointedConeHull_image_finset_eq_polarDual_polarDual
    {s : Finset ι} (u : ι → 𝓗) :
    (PointedCone.dual (-innerₗ 𝓗) (PointedCone.dual (-innerₗ 𝓗) (u '' (s : Set ι))) : Set 𝓗) =
      PointedCone.hull ℝ (u '' (s : Set ι)) := by
  ext x
  -- Rewrite double-dual membership as the singleton-polar containment from the public theorem.
  rw [mem_hull_finset_image_iff_polar_singletons_subset
    (s := s) (u := u) (v := x)]
  rw [polarCone_eq_polarDual ({x} : Set 𝓗)]
  simp [polarCone_eq_polarDual, PointedCone.mem_dual, Set.subset_def, real_inner_comm]

end

end Set
