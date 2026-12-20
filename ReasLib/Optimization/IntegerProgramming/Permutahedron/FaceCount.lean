/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.IntegerProgramming.Permutahedron
public import ReasLib.Analysis.Convex.PolytopeFaceCount
import ReasLib.Analysis.SpecialFunctions.FactorialBounds
import ReasLib.Analysis.Normed.CoordinateDual
import Mathlib.Algebra.Order.Rearrangement
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fintype.Perm

/-!
# Face counts for the permutahedron

Each permutation of the ascending vector `(1, …, n)` exposes its own singleton
face of the permutahedron. This yields at least `n!` nonempty exposed faces and
a lower bound of `(n / 2) log₂(n / 2)` on the number of facets of any polytope
that projects onto the permutahedron in its first coordinates.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Section 4.12.
-/

open Set
open scoped BigOperators Matrix

public section

/-- Reindexing the dot product of two permutation vertices by `σ`
rewrites it as a rearrangement sum for `τ * σ.symm`. -/
private lemma dotProduct_permutedAscendingVector_eq_sum_mul_comp_perm
    (n : ℕ) (σ τ : Equiv.Perm (Fin n)) :
    dotProduct (ascending_vector n ∘ σ) (ascending_vector n ∘ τ) =
      ∑ i : Fin n, ascending_vector n i * ascending_vector n ((τ * σ.symm) i) := by
  calc
    dotProduct (ascending_vector n ∘ σ) (ascending_vector n ∘ τ)
        = ∑ i : Fin n, ascending_vector n (σ i) * ascending_vector n (τ i) := by
            simp [dotProduct]
    _ = ∑ i : Fin n,
          ascending_vector n (σ (σ.symm i)) * ascending_vector n (τ (σ.symm i)) := by
            symm
            simpa using
              (Equiv.sum_comp (e := σ.symm)
                (g := fun i : Fin n ↦ ascending_vector n (σ i) * ascending_vector n (τ i)))
    _ = ∑ i : Fin n, ascending_vector n i * ascending_vector n ((τ * σ.symm) i) := by
          simp [Equiv.Perm.mul_apply]

/-- Among permutation vertices, the dot product with
`ascending_vector n ∘ σ` is maximized at the same vertex. -/
private lemma permutahedronPermutationVertex_dotProduct_le
    (n : ℕ) (σ τ : Equiv.Perm (Fin n)) :
    dotProduct (ascending_vector n ∘ σ) (ascending_vector n ∘ τ) ≤
      dotProduct (ascending_vector n ∘ σ) (ascending_vector n ∘ σ) := by
  calc
    dotProduct (ascending_vector n ∘ σ) (ascending_vector n ∘ τ)
        = ∑ i : Fin n, ascending_vector n i * ascending_vector n ((τ * σ.symm) i) := by
            exact dotProduct_permutedAscendingVector_eq_sum_mul_comp_perm n σ τ
    _ ≤ ∑ i : Fin n, ascending_vector n i * ascending_vector n i := by
          exact Monovary.sum_mul_comp_perm_le_sum_mul
            (σ := τ * σ.symm)
            (f := ascending_vector n)
            (g := ascending_vector n)
            (monovary_self (ascending_vector n))
    _ = dotProduct (ascending_vector n ∘ σ) (ascending_vector n ∘ σ) := by
          simpa using
            (dotProduct_permutedAscendingVector_eq_sum_mul_comp_perm n σ σ).symm

/-- Equality in the rearrangement bound forces the same permutation
vertex. -/
private lemma permutahedronPermutationVertex_dotProduct_eq_iff
    (n : ℕ) (σ τ : Equiv.Perm (Fin n)) :
    dotProduct (ascending_vector n ∘ σ) (ascending_vector n ∘ τ) =
      dotProduct (ascending_vector n ∘ σ) (ascending_vector n ∘ σ) ↔
        τ = σ := by
  constructor
  · intro hEq
    have hsumEq :
        ∑ i : Fin n, ascending_vector n i * ascending_vector n ((τ * σ.symm) i) =
          ∑ i : Fin n, ascending_vector n i * ascending_vector n i := by
      calc
        ∑ i : Fin n, ascending_vector n i * ascending_vector n ((τ * σ.symm) i)
            = dotProduct (ascending_vector n ∘ σ) (ascending_vector n ∘ τ) := by
                simpa using
                  (dotProduct_permutedAscendingVector_eq_sum_mul_comp_perm n σ τ).symm
        _ = dotProduct (ascending_vector n ∘ σ) (ascending_vector n ∘ σ) := hEq
        _ = ∑ i : Fin n, ascending_vector n i * ascending_vector n i := by
              simpa using dotProduct_permutedAscendingVector_eq_sum_mul_comp_perm n σ σ
    let ρ : Equiv.Perm (Fin n) := τ * σ.symm
    have hmonovary :
        Monovary (ascending_vector n) (ascending_vector n ∘ ρ) := by
      exact
        (Monovary.sum_mul_comp_perm_eq_sum_mul_iff
          (σ := ρ)
          (f := ascending_vector n)
          (g := ascending_vector n)
          (monovary_self (ascending_vector n))).1 hsumEq
    have hmonovary' :
        Monovary (ascending_vector n ∘ ρ) (ascending_vector n) := by
      exact (monovary_comm).1 hmonovary
    have hmonoComp : Monotone (ascending_vector n ∘ ρ) :=
      (ascending_vector_strictMono n).trans_monovary hmonovary'
    have hmonoPerm : Monotone ρ := by
      intro i j hij
      exact (ascending_vector_strictMono n).le_iff_le.mp (hmonoComp hij)
    have hmul_eq_one : τ * σ.symm = 1 :=
      (Equiv.Perm.monotone_iff (τ * σ.symm)).1 hmonoPerm
    apply Equiv.ext
    intro i
    have happly :
        (τ * σ.symm) (σ i) = (1 : Equiv.Perm (Fin n)) (σ i) := by
      simpa using congrArg (fun e : Equiv.Perm (Fin n) ↦ e (σ i)) hmul_eq_one
    simpa [Equiv.Perm.mul_apply] using happly
  · intro hEq
    subst hEq
    rfl

/-- The support functional `dotProductStrongDual (ascending_vector n ∘ σ)`
is maximized on `permutahedron n` at the permutation vertex `ascending_vector n ∘ σ`. -/
private lemma permutahedronPermutationVertex_mem_toExposed
    (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    ascending_vector n ∘ σ ∈
      (dotProductStrongDual (ascending_vector n ∘ σ)).toExposed (permutahedron n) := by
  let x : Fin n → ℝ := ascending_vector n ∘ σ
  let l : StrongDual ℝ (Fin n → ℝ) := dotProductStrongDual x
  have hx_perm : x ∈ permutahedron n := by
    rw [permutahedron_eq_convexHull]
    exact subset_convexHull ℝ (permutahedron_vertices n)
      (mem_permutahedron_vertices_iff.mpr ⟨σ, rfl⟩)
  refine ⟨hx_perm, ?_⟩
  intro y hy_perm
  have hy_hull : y ∈ convexHull ℝ (permutahedron_vertices n) := by
    simpa [permutahedron_eq_convexHull] using hy_perm
  obtain ⟨z, hz_vertex, hy_le⟩ :=
    ConvexOn.exists_ge_of_mem_convexHull
      (LinearMap.convexOn l.toLinearMap convex_univ)
      (by intro z hz; simp)
      hy_hull
  rcases mem_permutahedron_vertices_iff.mp hz_vertex with ⟨τ, rfl⟩
  have hz_le : l (ascending_vector n ∘ τ) ≤ l x := by
    simpa [l, x, dotProductStrongDual_apply] using
      permutahedronPermutationVertex_dotProduct_le n σ τ
  exact le_trans hy_le hz_le

/-- The support face cut out by
`dotProductStrongDual (ascending_vector n ∘ σ)` has no extreme points other than
`ascending_vector n ∘ σ`. -/
private lemma permutahedronSupportFace_extremePoints_subset_singleton
    (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    ((dotProductStrongDual (ascending_vector n ∘ σ)).toExposed (permutahedron n)).extremePoints ℝ ⊆
      {ascending_vector n ∘ σ} := by
  let x : Fin n → ℝ := ascending_vector n ∘ σ
  let l : StrongDual ℝ (Fin n → ℝ) := dotProductStrongDual x
  let F : Set (Fin n → ℝ) := l.toExposed (permutahedron n)
  have hF_exposed : IsExposed ℝ (permutahedron n) F :=
    ContinuousLinearMap.toExposed.isExposed
  have hx_perm : x ∈ permutahedron n := by
    rw [permutahedron_eq_convexHull]
    exact subset_convexHull ℝ (permutahedron_vertices n)
      (mem_permutahedron_vertices_iff.mpr ⟨σ, rfl⟩)
  have hxF : x ∈ F := by
    simpa [F, l, x] using permutahedronPermutationVertex_mem_toExposed n σ
  intro z hz_extreme
  have hzF : z ∈ F := extremePoints_subset hz_extreme
  have hz_perm_extreme : z ∈ (permutahedron n).extremePoints ℝ :=
    hF_exposed.isExtreme.extremePoints_subset_extremePoints hz_extreme
  rcases extreme_point_eq_permuted_ascending_vector hz_perm_extreme with ⟨τ, rfl⟩
  have hz_le : l (ascending_vector n ∘ τ) ≤ l x := by
    exact hxF.2 _ hzF.1
  have hx_le : l x ≤ l (ascending_vector n ∘ τ) := by
    exact hzF.2 _ hx_perm
  have hEq :
      dotProduct (ascending_vector n ∘ σ) (ascending_vector n ∘ τ) =
        dotProduct (ascending_vector n ∘ σ) (ascending_vector n ∘ σ) := by
    simpa [l, x, dotProductStrongDual_apply] using le_antisymm hz_le hx_le
  have hτσ : τ = σ := (permutahedronPermutationVertex_dotProduct_eq_iff n σ τ).1 hEq
  simp [hτσ]

/-- Each permutation vertex of the permutahedron is an exposed point,
because its supporting face has no other extreme points. -/
lemma permutahedron_permutation_singleton_isExposed
    (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    IsExposed ℝ (permutahedron n) {ascending_vector n ∘ σ} := by
  let x : Fin n → ℝ := ascending_vector n ∘ σ
  let l : StrongDual ℝ (Fin n → ℝ) := dotProductStrongDual x
  let F : Set (Fin n → ℝ) := l.toExposed (permutahedron n)
  have hperm_polytope : (permutahedron n).IsPolytope ℝ := by
    refine ⟨permutahedron_vertices n, ?_, permutahedron_eq_convexHull n⟩
    refine (Set.finite_range (fun σ : Equiv.Perm (Fin n) ↦ ascending_vector n ∘ σ)).subset ?_
    intro y hy
    obtain ⟨σ, rfl⟩ := mem_permutahedron_vertices_iff.mp hy
    exact ⟨σ, rfl⟩
  have hF_exposed : IsExposed ℝ (permutahedron n) F :=
    ContinuousLinearMap.toExposed.isExposed
  have hxF : x ∈ F := by
    simpa [F, l, x] using permutahedronPermutationVertex_mem_toExposed n σ
  have hF_subset : F ⊆ {x} := by
    have hExtreme_subset : F.extremePoints ℝ ⊆ {x} := by
      simpa [F, l, x] using permutahedronSupportFace_extremePoints_subset_singleton n σ
    have hHull_subset : convexHull ℝ (F.extremePoints ℝ) ⊆ {x} :=
      convexHull_min hExtreme_subset (convex_singleton x)
    intro z hzF
    have hzHull : z ∈ convexHull ℝ (F.extremePoints ℝ) := by
      rw [exposed_face_eq_convexHull_extremePoints hperm_polytope hF_exposed] at hzF
      exact hzF
    exact hHull_subset hzHull
  have hF_eq_singleton : F = {x} := by
    ext z
    constructor
    · intro hz
      exact hF_subset hz
    · intro hz
      rcases Set.mem_singleton_iff.mp hz with rfl
      exact hxF
  simpa [F, x, hF_eq_singleton] using hF_exposed

/-- The permutahedron has at least `n!` nonempty exposed faces. -/
lemma permutahedron_face_count_ge_factorial (n : ℕ) :
    Nat.factorial n ≤ faceCount (permutahedron n) := by
  classical
  have hperm_polytope : (permutahedron n).IsPolytope ℝ := by
    refine ⟨permutahedron_vertices n, ?_, permutahedron_eq_convexHull n⟩
    -- The permutahedron is the convex hull of finitely many permutation vertices.
    refine (Set.finite_range (fun σ : Equiv.Perm (Fin n) ↦ ascending_vector n ∘ σ)).subset ?_
    intro y hy
    obtain ⟨σ, rfl⟩ := mem_permutahedron_vertices_iff.mp hy
    exact ⟨σ, rfl⟩
  let countedFaces : Set (Set (Fin n → ℝ)) :=
    {F : Set (Fin n → ℝ) | IsExposed ℝ (permutahedron n) F ∧ F.Nonempty}
  let permutationFace : Equiv.Perm (Fin n) → Set (Fin n → ℝ) :=
    fun σ ↦ {ascending_vector n ∘ σ}
  have hcounted_finite : countedFaces.Finite := by
    refine (polytope_finite_exposed_faces hperm_polytope).subset ?_
    intro F hF
    exact hF.1
  have hmaps :
      Set.range permutationFace ⊆ countedFaces := by
    intro F hF
    rcases hF with ⟨σ, rfl⟩
    constructor
    · exact permutahedron_permutation_singleton_isExposed n σ
    · exact Set.singleton_nonempty (ascending_vector n ∘ σ)
  have hinj : Function.Injective permutationFace := by
    intro σ τ hστ
    ext i
    have hpoint :
        ascending_vector n (σ i) = ascending_vector n (τ i) := by
      have hfun :
          ascending_vector n ∘ σ = ascending_vector n ∘ τ := by
        simpa using Set.singleton_injective hστ
      simpa [Function.comp_apply] using congrArg (fun f : Fin n → ℝ ↦ f i) hfun
    simpa using congrArg Fin.val (ascending_vector_injective n hpoint)
  have hrange :
      (Set.range permutationFace).ncard = Nat.factorial n := by
    calc
      (Set.range permutationFace).ncard = Fintype.card (Equiv.Perm (Fin n)) := by
        simpa [permutationFace, Nat.card_eq_fintype_card] using
          Set.ncard_range_of_injective hinj
      _ = Nat.factorial n := by
        simpa using
          (show Fintype.card (Equiv.Perm (Fin n)) = Nat.factorial (Fintype.card (Fin n)) from
            Fintype.card_perm)
  -- Count the injective family of exposed singleton faces inside the ambient face family.
  calc
    Nat.factorial n = (Set.range permutationFace).ncard := hrange.symm
    _ ≤ countedFaces.ncard := by
      exact Set.ncard_le_ncard hmaps hcounted_finite
    _ = faceCount (permutahedron n) := by
      simp [countedFaces, faceCount_eq]

/-- If a polytope projects onto the permutahedron `Π_n` in its first coordinates, it has at
least `((n : ℝ) / 2) * Real.logb 2 ((n : ℝ) / 2)` facets. -/
theorem permutahedron_projection_facet_lower_bound
    {n p : ℕ}
    (Q : Set (MixedRealPoint n p))
    (hQ : Q.IsPolytope ℝ)
    (hproj : Prod.fst '' Q = permutahedron n) :
    ((n : ℝ) / 2) * Real.logb 2 ((n : ℝ) / 2) ≤
      ({F : Set (MixedRealPoint n p) | IsFacetOf Q F}.ncard : ℝ) := by
  have hperm_polytope : (permutahedron n).IsPolytope ℝ := by
    refine ⟨permutahedron_vertices n, ?_, permutahedron_eq_convexHull n⟩
    -- The permutahedron is the convex hull of the finitely many permutation vertices.
    refine (Set.finite_range (fun σ : Equiv.Perm (Fin n) ↦ ascending_vector n ∘ σ)).subset ?_
    intro y hy
    obtain ⟨σ, rfl⟩ := mem_permutahedron_vertices_iff.mp hy
    exact ⟨σ, rfl⟩
  have hfactorial_log :
      Real.logb 2 (Nat.factorial n) ≤
        ({F : Set (MixedRealPoint n p) | IsFacetOf Q F}.ncard : ℝ) := by
    calc
      Real.logb 2 (Nat.factorial n) ≤ Real.logb 2 (faceCount (permutahedron n)) := by
        have hfactorial_pos : 0 < Nat.factorial n := Nat.factorial_pos n
        exact Real.logb_le_logb_of_le (by norm_num)
          (Nat.cast_pos.mpr hfactorial_pos)
          (by exact_mod_cast permutahedron_face_count_ge_factorial n)
      _ ≤ ({F : Set (MixedRealPoint n p) | IsFacetOf Q F}.ncard : ℝ) := by
        exact log_face_count_le_facet_count (permutahedron n) Q hperm_polytope hQ hproj.symm
  -- Combine the factorial-size face family with the logarithmic factorial estimate.
  exact le_trans (Real.half_mul_log2_half_le_log2_factorial n) hfactorial_log
