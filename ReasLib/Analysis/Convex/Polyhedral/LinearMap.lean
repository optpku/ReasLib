/-
Copyright (c) 2026 Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Xinyi Guo, Siyuan Shao, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

import Mathlib.Algebra.Group.Pointwise.Set.BigOperators
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Constructions.SumProd

public import ReasLib.Analysis.Convex.Polyhedral.CoordinateHalfspaces
public import ReasLib.Analysis.Convex.Polyhedral.FiniteGeneration
public import ReasLib.Analysis.Convex.Polyhedral.MatrixPresentation
public import ReasLib.Analysis.Convex.MatrixPolyhedron.LinearImage

import ReasLib.LinearAlgebra.CoordinateProjection

/-!
# Linear maps and arithmetic of coordinate polyhedra

Linear images and preimages of polyhedra in real coordinate space are
polyhedral. Images admit finite generator presentations, and preimages
can be described by pulling back the linear inequalities.

Translations, scalar multiples, Minkowski sums, and differences preserve
polyhedrality. The closure of a finite Minkowski sum is the sum of the
closures if each summand has polyhedral closure.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Sections 19 and 20.
-/

public section

open scoped Matrix

/-- A linear image of a polyhedral convex set is finitely generated. -/
lemma IsPolyhedralConvexSet.finitelyGenerated_image
    {n m : ℕ} {C : Set (Fin n → ℝ)}
    (hCpoly : IsPolyhedralConvexSet n C) (A : (Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ)) :
    IsFinitelyGeneratedConvexSet m (A '' C) := by
  have h := polyhedral_closed_finiteFaces_finitelyGenerated_equiv hCpoly.convex
  have hCfg : IsFinitelyGeneratedConvexSet n C := (h.out 1 3).1 hCpoly
  exact hCfg.linear_image A

/-- Translating the carrier of a polyhedral convex set preserves polyhedrality. -/
lemma IsPolyhedralConvexSet.preimage_add
    {n : ℕ} {C : Set (Fin n → ℝ)} (hC : IsPolyhedralConvexSet n C)
    (a : Fin n → ℝ) :
    IsPolyhedralConvexSet n {z : Fin n → ℝ | z + a ∈ C} := by
  rcases hC with ⟨ι, hιfin, b, β, hCeq⟩
  refine ⟨ι, hιfin, b, fun i => β i - a ⬝ᵥ b i, ?_⟩
  ext z
  change z + a ∈ C ↔ z ∈ ⋂ i, {x : Fin n → ℝ | x ⬝ᵥ b i ≤ β i - a ⬝ᵥ b i}
  rw [hCeq, Set.mem_iInter, Set.mem_iInter]
  exact forall_congr' fun i => by
    change (z + a) ⬝ᵥ b i ≤ β i ↔ z ⬝ᵥ b i ≤ β i - a ⬝ᵥ b i
    rw [add_dotProduct, le_sub_iff_add_le]

/-- The image of a polyhedral convex set under a linear map is polyhedral. -/
lemma IsPolyhedralConvexSet.linear_image
    {n m : ℕ} {C : Set (Fin n → ℝ)}
    (hCpoly : IsPolyhedralConvexSet n C) (A : (Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ)) :
    IsPolyhedralConvexSet m (A '' C) := by
  exact (isPolyhedralConvexSet_iff_is_polyhedron _).2
    (linearImage_isPolyhedron_of_polyhedron A C
      ((isPolyhedralConvexSet_iff_is_polyhedron C).1 hCpoly))

/-- The preimage of a dot-product sublevel set has normal given by the transpose
of the coordinate matrix of the linear map, with the same threshold. -/
lemma LinearMap.preimage_dotProduct_le
    {n m : ℕ} (A : (Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ))
    (b : Fin m → ℝ) (β : ℝ) :
    A ⁻¹' {y | y ⬝ᵥ b ≤ β} =
      {x | x ⬝ᵥ ((A.toMatrix (Pi.basisFun ℝ (Fin n)) (Pi.basisFun ℝ (Fin m))).transpose.mulVec b) ≤ β} := by
  let M : Matrix (Fin m) (Fin n) ℝ :=
    (LinearMap.toMatrix (Pi.basisFun ℝ (Fin n)) (Pi.basisFun ℝ (Fin m))) A
  ext x
  have hAx : A x = M.mulVec x := by
    have hrepr :
        M.mulVec (⇑((Pi.basisFun ℝ (Fin n)).repr x)) =
          ⇑((Pi.basisFun ℝ (Fin m)).repr (A x)) :=
      LinearMap.toMatrix_mulVec_repr (Pi.basisFun ℝ (Fin n)) (Pi.basisFun ℝ (Fin m)) A x
    have hsource : ⇑((Pi.basisFun ℝ (Fin n)).repr x) = x :=
      funext fun i => Pi.basisFun_repr ℝ (Fin n) x i
    have htarget : ⇑((Pi.basisFun ℝ (Fin m)).repr (A x)) = A x :=
      funext fun i => Pi.basisFun_repr ℝ (Fin m) (A x) i
    rw [hsource, htarget] at hrepr
    exact hrepr.symm
  have hvec : Matrix.vecMul b M = M.transpose.mulVec b := by
    simpa using (Matrix.mulVec_transpose (A := M) (x := b)).symm
  have hdot :
      dotProduct (A x) b = dotProduct x (M.transpose.mulVec b) := by
    calc
      dotProduct (A x) b = dotProduct (M.mulVec x) b := by simp [hAx]
      _ = b ⬝ᵥ M.mulVec x := by simp [dotProduct_comm]
      _ = Matrix.vecMul b M ⬝ᵥ x := Matrix.dotProduct_mulVec b M x
      _ = M.transpose.mulVec b ⬝ᵥ x := by simp [hvec]
      _ = dotProduct x (M.transpose.mulVec b) := by simp [dotProduct_comm]
  change dotProduct (A x) b ≤ β ↔ dotProduct x (M.transpose.mulVec b) ≤ β
  rw [hdot]

/-- The preimage of a polyhedral convex set under a linear map is polyhedral. -/
lemma IsPolyhedralConvexSet.linear_preimage
    {n m : ℕ} {D : Set (Fin m → ℝ)}
    (hDpoly : IsPolyhedralConvexSet m D) (A : (Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ)) :
    IsPolyhedralConvexSet n (A ⁻¹' D) := by
  let M := A.toMatrix (Pi.basisFun ℝ (Fin n)) (Pi.basisFun ℝ (Fin m))
  obtain ⟨k, b, β, hD⟩ := (isPolyhedralConvexSet_iff_exists_finite_halfspaces m D).1 hDpoly
  refine (isPolyhedralConvexSet_iff_exists_finite_halfspaces n _).2
    ⟨k, fun j => M.transpose.mulVec (b j), β, ?_⟩
  rw [hD, Set.preimage_iInter]
  congr 1
  funext j
  exact A.preimage_dotProduct_le (b j) (β j)

/-- A linear map preserves polyhedrality under both images and preimages. -/
theorem polyhedralSet_linearImage_preimage
    (n m : ℕ) (A : (Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ)) :
    (∀ C : Set (Fin n → ℝ), IsPolyhedralConvexSet n C →
      IsPolyhedralConvexSet m (A '' C)) ∧
      (∀ D : Set (Fin m → ℝ), IsPolyhedralConvexSet m D →
        IsPolyhedralConvexSet n (A ⁻¹' D)) := by
  exact ⟨fun _ hC => hC.linear_image A, fun _ hD => hD.linear_preimage A⟩

open scoped Pointwise

/-- Every real scalar multiple of a polyhedral convex set is polyhedral. -/
theorem IsPolyhedralConvexSet.smul {n : ℕ} {C : Set (Fin n → ℝ)}
    (hC : IsPolyhedralConvexSet n C) (a : ℝ) : IsPolyhedralConvexSet n (a • C) := by
  let A := a • (LinearMap.id : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))
  change IsPolyhedralConvexSet n (A '' C)
  exact hC.linear_image A

/-- Adding the two coordinate blocks maps the intersection of the split preimages
onto the Minkowski sum of the two sets. -/
private theorem image_blockSum_preimage_inter_eq_add
    {n : ℕ} (C D : Set (Fin n → ℝ)) :
    let A : (Fin (n + n) → ℝ) →ₗ[ℝ] (Fin n → ℝ) := projXLinearMap
    let B : (Fin (n + n) → ℝ) →ₗ[ℝ] (Fin n → ℝ) := projLamLinearMap
    (A + B) '' ((A ⁻¹' C) ∩ (B ⁻¹' D)) = C + D := by
  dsimp only
  ext y
  constructor
  · rintro ⟨z, ⟨hzC, hzD⟩, rfl⟩
    exact ⟨projXLinearMap z, hzC, projLamLinearMap z, hzD, rfl⟩
  · rintro ⟨u, hu, v, hv, rfl⟩
    refine ⟨Fin.append u v, ⟨?_, ?_⟩, ?_⟩
    · change projXLinearMap (Fin.append u v) ∈ C
      rwa [projXLinearMap_append]
    · change projLamLinearMap (Fin.append u v) ∈ D
      rwa [projLamLinearMap_append]
    · rw [LinearMap.add_apply, projXLinearMap_append, projLamLinearMap_append]

/-- The Minkowski sum of two polyhedral convex sets is polyhedral. -/
theorem IsPolyhedralConvexSet.add {n : ℕ} {C D : Set (Fin n → ℝ)}
    (hC : IsPolyhedralConvexSet n C) (hD : IsPolyhedralConvexSet n D) :
    IsPolyhedralConvexSet n (C + D) := by
  rw [← image_blockSum_preimage_inter_eq_add C D]
  exact ((hC.linear_preimage projXLinearMap).inter
    (hD.linear_preimage projLamLinearMap)).linear_image (projXLinearMap + projLamLinearMap)

/-- Pointwise negation preserves polyhedral convexity. -/
theorem IsPolyhedralConvexSet.neg {n : ℕ} {C : Set (Fin n → ℝ)}
    (hC : IsPolyhedralConvexSet n C) : IsPolyhedralConvexSet n (-C) :=
  hC.linear_preimage (-LinearMap.id : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))

/-- The Minkowski difference of two polyhedral convex sets is polyhedral. -/
theorem IsPolyhedralConvexSet.sub {n : ℕ} {C D : Set (Fin n → ℝ)}
    (hC : IsPolyhedralConvexSet n C) (hD : IsPolyhedralConvexSet n D) :
    IsPolyhedralConvexSet n (C - D) := by
  rw [sub_eq_add_neg]
  exact hC.add hD.neg

open scoped BigOperators

/-- A finite Minkowski sum is polyhedral if each summand indexed by the finite set
is polyhedral. The empty sum is the singleton at the origin. -/
theorem IsPolyhedralConvexSet.finset_sum {ι : Type*} {n : ℕ} (s : Finset ι)
    {S : ι → Set (Fin n → ℝ)} (hS : ∀ i ∈ s, IsPolyhedralConvexSet n (S i)) :
    IsPolyhedralConvexSet n (∑ i ∈ s, S i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact isPolyhedralConvexSet_singleton_zero
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hS a (Finset.mem_insert_self a s)).add
      (ih (fun i hi => hS i (Finset.mem_insert_of_mem hi)))

/-- The closure of a finite Minkowski sum equals the sum of the closures when
the closure of each indexed summand is polyhedral. -/
theorem closure_finset_sum_eq_of_polyhedral_closures {ι : Type*} {n : ℕ}
    (s : Finset ι) {K : ι → Set (Fin n → ℝ)}
    (hK : ∀ i ∈ s, IsPolyhedralConvexSet n (closure (K i))) :
    closure (∑ i ∈ s, K i) = ∑ i ∈ s, closure (K i) := by
  classical
  have hclosed : IsClosed (∑ i ∈ s, closure (K i)) :=
    (IsPolyhedralConvexSet.finset_sum s hK).closed_finite_faces.1
  apply Set.Subset.antisymm
  · refine closure_minimal ?_ hclosed
    intro x hx
    rw [Set.mem_finsetSum] at hx ⊢
    rcases hx with ⟨y, hy, hsum⟩
    exact ⟨y, fun {_} hi => subset_closure (hy hi), hsum⟩
  · clear hclosed hK
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty, Finset.sum_empty]
      exact subset_closure
    | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      rintro _ ⟨x, hx, y, hy, rfl⟩
      let add : (Fin n → ℝ) × (Fin n → ℝ) → (Fin n → ℝ) := fun p => p.1 + p.2
      have hadd : Continuous add := continuous_fst.add continuous_snd
      have hp : (x, y) ∈ closure (K a ×ˢ (∑ i ∈ s, K i)) := by
        rw [closure_prod_eq]
        exact ⟨hx, ih hy⟩
      have himage : add '' (K a ×ˢ (∑ i ∈ s, K i)) = K a + ∑ i ∈ s, K i := by
        ext z
        constructor
        · rintro ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
          exact Set.mem_add.mpr ⟨u, hu, v, hv, rfl⟩
        · rintro ⟨u, hu, v, hv, rfl⟩
          exact ⟨(u, v), ⟨hu, hv⟩, rfl⟩
      rw [← himage]
      exact image_closure_subset_closure_image hadd ⟨(x, y), hp, rfl⟩

/-- Translating a polyhedral convex set by `v` preserves polyhedrality, shifting each
half-space threshold by the dot product of `v` with its normal. -/
lemma IsPolyhedralConvexSet.translate {n : ℕ}
    {C : Set (Fin n → ℝ)} (hC : IsPolyhedralConvexSet n C) (v : Fin n → ℝ) :
    IsPolyhedralConvexSet n ((fun x : Fin n → ℝ => v + x) '' C) := by
  obtain ⟨ι, hι, b, β, hCeq⟩ := hC
  refine ⟨ι, hι, b, fun i => β i + v ⬝ᵥ b i, ?_⟩
  rw [hCeq]
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    simp only [Set.mem_iInter, Set.mem_ofPred_eq] at hx ⊢
    intro i
    simpa only [add_dotProduct, add_comm (v ⬝ᵥ b i)] using
      add_le_add_right (hx i) (v ⬝ᵥ b i)
  · intro hy
    refine ⟨y - v, ?_, by simp⟩
    simp only [Set.mem_iInter, Set.mem_ofPred_eq] at hy ⊢
    intro i
    rw [sub_dotProduct, sub_le_iff_le_add]
    exact hy i
