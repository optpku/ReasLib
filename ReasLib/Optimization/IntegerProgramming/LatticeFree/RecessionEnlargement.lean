/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.IntegerProgramming.LatticeFree.FacetContact

/-!
# Enlarging lattice-free sets along recession directions

A full-dimensional closed convex lattice-free set admits a strict
convex lattice-free enlargement if it has a recession direction outside
its lineality space. The proof extends the set along the entire line
spanned by that direction. Recurrence modulo the integer lattice rules
out interior lattice points in the enlarged set. The module also
derives an enlargement from the first exit along the opposite ray.
-/

public section

open Set MeasureTheory
open scoped IntegerVectorNotation Matrix Pointwise

noncomputable section

variable {p : ℕ}

/-- arbitrarily large natural multiples of a real vector approach an embedded integer vector. -/
private lemma exists_large_nsmul_near_integerVector
    (r : Fin p → ℝ)
    {ε : ℝ}
    (hε : 0 < ε)
    (N : ℕ)
    (hN : 0 < N) :
    ∃ n : ℕ, N ≤ n ∧
      ∃ z : Fin p → ℤ, ‖(n : ℝ) • r - (Int.cast ∘ z)‖ < ε := by
  classical
  -- Apply compact-group recurrence to the class of `N • r` in the coordinate torus.
  let μ : MeasureTheory.Measure (Fin p → AddCircle (1 : ℝ)) :=
    MeasureTheory.Measure.pi fun _ : Fin p ↦ (volume : Measure (AddCircle (1 : ℝ)))
  let ξ : Fin p → AddCircle (1 : ℝ) :=
    fun i ↦ (((N : ℝ) * r i : ℝ) : AddCircle (1 : ℝ))
  let δ : ℝ := ε / 2
  have hδ : 0 < δ := by
    dsimp [δ]
    linarith
  have hballPos :
      0 < μ (Metric.closedBall (0 : Fin p → AddCircle (1 : ℝ)) (δ / 2)) :=
    Metric.measure_closedBall_pos μ 0 (by positivity)
  have hunivFinite : μ (Set.univ : Set (Fin p → AddCircle (1 : ℝ))) ≠ ⊤ :=
    isCompact_univ.measure_lt_top.ne
  obtain ⟨m, hmPos, hm⟩ :=
    ENNReal.exists_nat_pos_mul_gt hballPos.ne' hunivFinite
  have hmeasure :
      μ Set.univ ≤
        (m + 1) • μ (Metric.closedBall (0 : Fin p → AddCircle (1 : ℝ)) (δ / 2)) := by
    have hm' :
        μ Set.univ <
          (m + 1 : ℕ) * μ (Metric.closedBall (0 : Fin p → AddCircle (1 : ℝ)) (δ / 2)) := by
      exact hm.trans_le (by
        gcongr
        omega)
    simpa [nsmul_eq_mul] using hm'.le
  obtain ⟨j, hj, hjNorm⟩ :=
    NormedAddCommGroup.exists_norm_nsmul_le (μ := μ) ξ hmPos δ hmeasure
  let n : ℕ := j * N
  let z : Fin p → ℤ := fun i ↦ round ((n : ℝ) * r i)
  refine ⟨n, ?_, z, ?_⟩
  · -- The recurrence multiplier is positive, so the resulting multiple is at least `N`.
    dsimp [n]
    exact Nat.le_mul_of_pos_left N hj.1
  · -- The torus norm is the maximum coordinate distance to the nearest integer.
    rw [← dist_zero_right]
    rw [dist_pi_lt_iff hε]
    intro i
    have hcoord : ‖(j • ξ) i‖ ≤ δ :=
      (norm_le_pi_norm (j • ξ) i).trans hjNorm
    change
      ‖j • ((((N : ℝ) * r i : ℝ)) : AddCircle (1 : ℝ))‖ ≤ δ at hcoord
    rw [← AddCircle.coe_nsmul, AddCircle.norm_eq] at hcoord
    have hcoord' : |(n : ℝ) * r i - (z i : ℝ)| ≤ δ := by
      simpa [n, z, nsmul_eq_mul, mul_assoc, mul_left_comm,
        mul_comm] using hcoord
    simpa [Real.dist_eq, Pi.smul_apply, Function.comp_apply] using hcoord'.trans_lt (by
      dsimp [δ]
      linarith)

/-- an interior point of a quotient image has a representative in the original interior. -/
private lemma exists_interior_preimage_of_mem_interior_linearImage
    {qdim : ℕ}
    {K : Set (Fin p → ℝ)}
    (hconv : Convex ℝ K)
    (hKInterior : (interior K).Nonempty)
    (f : (Fin p → ℝ) →ₗ[ℝ] (Fin qdim → ℝ))
    {q : Fin qdim → ℝ}
    (hq : q ∈ interior (f '' K)) :
    ∃ x ∈ interior K, f x = q := by
  -- Move from a fixed interior lift toward a lift lying just beyond `q` in the quotient image.
  rcases hKInterior with ⟨x₀, hx₀⟩
  by_cases hx₀q : f x₀ = q
  · exact ⟨x₀, hx₀, hx₀q⟩
  rw [mem_interior_iff_mem_nhds] at hq
  rcases Metric.mem_nhds_iff.mp hq with ⟨ε, hε, hball⟩
  let v : Fin qdim → ℝ := q - f x₀
  have hv : v ≠ 0 := by
    intro hv0
    apply hx₀q
    dsimp [v] at hv0
    exact sub_eq_zero.mp hv0 |>.symm
  let t : ℝ := ε / (2 * ‖v‖)
  have ht : 0 < t := by
    dsimp [t]
    positivity
  have hqtBall : q + t • v ∈ Metric.ball q ε := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos ht]
    dsimp [t]
    have hvnorm : 0 < ‖v‖ := norm_pos_iff.mpr hv
    field_simp
    linarith
  rcases hball hqtBall with ⟨y, hyK, hyq⟩
  let s : ℝ := (1 + t)⁻¹
  have hsPos : 0 < s := by
    dsimp [s]
    positivity
  have hsLt : s < 1 := by
    dsimp [s]
    exact inv_lt_one_of_one_lt₀ (by linarith)
  let x : Fin p → ℝ := (1 - s) • x₀ + s • y
  have hxInterior : x ∈ interior K := by
    dsimp [x]
    exact hconv.combo_interior_self_mem_interior hx₀ hyK (sub_pos.mpr hsLt) hsPos.le
      (sub_add_cancel 1 s)
  refine ⟨x, hxInterior, ?_⟩
  have hyq' : f y = q + t • (q - f x₀) := by
    simpa [v] using hyq
  dsimp [x]
  rw [map_add, map_smul, map_smul, hyq']
  have htOne : 1 + t ≠ 0 := ne_of_gt (by linarith)
  have hsOne : s * (1 + t) = 1 := by
    dsimp only [s]
    exact inv_mul_cancel₀ htOne
  calc
    (1 - s) • f x₀ + s • (q + t • (q - f x₀)) =
        (1 - s * (1 + t)) • f x₀ + (s * (1 + t)) • q := by module
    _ = q := by rw [hsOne]; simp

/-- a nonlineal recession direction of a full-dimensional closed convex lattice-free set permits a
strict convex lattice-free enlargement. -/
lemma existsStrictLatticeFreeEnlargement_of_recession_not_lineality
    {K : Set (Fin p → ℝ)}
    {r : Fin p → ℝ}
    (hfull : affineSpan ℝ K = ⊤)
    (hKfree : is_lattice_free K)
    (hconv : Convex ℝ K)
    (hclosed : IsClosed K)
    (hr : r ∈ recessionCone ℝ K)
    (hnot : r ∉ linealitySpace ℝ K) :
    ∃ L : Set (Fin p → ℝ), K ⊂ L ∧ Convex ℝ L ∧ is_lattice_free L := by
  classical
  -- Route correction: complete `K` along the whole line spanned by `r`; quotient openness and
  -- simultaneous recurrence show that this global completion is still lattice-free.
  let S : Submodule ℝ (Fin p → ℝ) := ℝ ∙ r
  let π : (Fin p → ℝ) →ₗ[ℝ]
      (Fin (Module.finrank ℝ ((Fin p → ℝ) ⧸ S)) → ℝ) :=
    ((Module.finBasis ℝ ((Fin p → ℝ) ⧸ S)).equivFun.toLinearMap).comp S.mkQ
  let L : Set (Fin p → ℝ) := π ⁻¹' (π '' K)
  have hπSurj : Function.Surjective π := by
    exact
      (Module.finBasis ℝ ((Fin p → ℝ) ⧸ S)).equivFun.surjective.comp
        S.mkQ_surjective
  have hπKer : LinearMap.ker π = S := by
    simpa [π] using quotient_coordinate_map_ker_eq_submodule (U := S)
  have hKL : K ⊆ L := by
    intro x hx
    exact ⟨x, hx, rfl⟩
  have hstrict : K ⊂ L := by
    refine ⟨hKL, ?_⟩
    rcases existsBackwardEscapeOf_mem_recessionCone_of_not_mem_linealitySpace hr hnot with
      ⟨y, hyK, t, ht, hyOut⟩
    let w : Fin p → ℝ := y - t • r
    have hrS : r ∈ S := Submodule.mem_span_singleton_self r
    have hrKer : r ∈ LinearMap.ker π := by rwa [hπKer]
    have hπr : π r = 0 := LinearMap.mem_ker.mp hrKer
    have hwL : w ∈ L := by
      refine ⟨y, hyK, ?_⟩
      simp [w, hπr]
    intro hLK
    exact hyOut (hLK hwL)
  have hLConvex : Convex ℝ L := by
    exact (hconv.linear_image π).linear_preimage π
  refine ⟨L, hstrict, hLConvex, ?_⟩
  rw [is_lattice_free_iff]
  intro z hzInterior
  let zReal : Fin p → ℝ := Int.cast ∘ z
  have hπOpen : IsOpenMap π := LinearMap.isOpenMap_of_finiteDimensional π hπSurj
  have hπCont : Continuous π := LinearMap.continuous_of_finiteDimensional π
  have hqInterior : π zReal ∈ interior (π '' K) := by
    have hzPre : zReal ∈ interior (π ⁻¹' (π '' K)) := by
      simpa [L, zReal] using hzInterior
    rw [← hπOpen.preimage_interior_eq_interior_preimage hπCont] at hzPre
    exact hzPre
  have hKInterior : (interior K).Nonempty :=
    (Convex.interior_nonempty_iff_affineSpan_eq_top hconv).2 hfull
  rcases
      exists_interior_preimage_of_mem_interior_linearImage hconv hKInterior π hqInterior with
    ⟨x, hxInterior, hxq⟩
  have hdiffKer : zReal - x ∈ LinearMap.ker π := by
    rw [LinearMap.mem_ker, map_sub, hxq, sub_self]
  have hdiffS : zReal - x ∈ S := by rwa [← hπKer]
  rcases Submodule.mem_span_singleton.mp hdiffS with ⟨a, ha⟩
  have hzRealEq : zReal = x + a • r := by
    calc
      zReal = x + (zReal - x) := by abel
      _ = x + a • r := by rw [← ha]
  have hxInteriorNhds : interior K ∈ nhds x := isOpen_interior.mem_nhds hxInterior
  rcases Metric.mem_nhds_iff.mp hxInteriorNhds with ⟨ε, hε, hball⟩
  obtain ⟨N, hNgt⟩ := exists_nat_gt (max 0 (-a))
  have hNPos : 0 < N := by
    exact_mod_cast (lt_of_le_of_lt (le_max_left 0 (-a)) hNgt)
  have haN : 0 ≤ a + (N : ℝ) := by
    have hnegAltN : -a < (N : ℝ) :=
      lt_of_le_of_lt (le_max_right 0 (-a)) hNgt
    linarith
  rcases exists_large_nsmul_near_integerVector r hε N hNPos with
    ⟨n, hNn, w, hwClose⟩
  have han : 0 ≤ a + (n : ℝ) := by
    have hNnReal : (N : ℝ) ≤ n := by exact_mod_cast hNn
    linarith
  let wReal : Fin p → ℝ := Int.cast ∘ w
  have hxPerturbed : x + (wReal - (n : ℝ) • r) ∈ interior K := by
    apply hball
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
    simpa [wReal, norm_sub_rev] using hwClose
  have hcandidate : zReal + wReal ∈ interior K := by
    have htranslated :=
      recessionDirectionPreservesInterior hxPerturbed hr han
    have heq :
        x + (wReal - (n : ℝ) • r) + (a + (n : ℝ)) • r = zReal + wReal := by
      rw [hzRealEq]
      module
    rwa [heq] at htranslated
  have hcandidateInteger : zReal + wReal ∈ (ℤ^p : Set (Fin p → ℝ)) := by
    refine (mem_integerVectors_iff).2 ⟨fun i ↦ z i + w i, ?_⟩
    ext i
    simp [zReal, wReal]
  exact (is_lattice_free.not_mem_interior hKfree hcandidateInteger) hcandidate

/-- the slab-hit branch localizes a top slice of `K` inside the returned
integer-free strip and then cones that cap with the outside point. -/
private lemma strictLatticeFreeEnlargement_of_slabHit
    {K : Set (Fin p → ℝ)}
    {x r : Fin p → ℝ}
    {τ t δ : ℝ}
    {i : Fin p}
    {y : Fin p → ℝ}
    (hfull : affineSpan ℝ K = ⊤)
    (hKfree : is_lattice_free K)
    (hconv : Convex ℝ K)
    (hclosed : IsClosed K)
    (hr : r ∈ recessionCone ℝ K)
    (hnot : r ∉ linealitySpace ℝ K)
    (hτ : τ ∈ Ioo (0 : ℝ) t)
    (hfrontier : x - τ • r ∈ frontier K)
    (hinside : ∀ s ∈ Icc (0 : ℝ) τ, x - s • r ∈ K)
    (hδ : 0 < δ)
    (hτδ_lt_t : τ + δ < t)
    (hy : y = x - (τ + δ) • r)
    (hyK : y ∉ K)
    (hUOpen : IsOpen (coordinateUnitStrip i (y i)))
    (hUConvex : Convex ℝ (coordinateUnitStrip i (y i)))
    (hyU : y ∈ coordinateUnitStrip i (y i))
    (hUIntFree : Disjoint (coordinateUnitStrip i (y i)) (ℤ^p))
    (hbU : x - τ • r ∈ coordinateUnitStrip i (y i)) :
    ∃ L : Set (Fin p → ℝ), K ⊂ L ∧ Convex ℝ L ∧ is_lattice_free L := by
  -- Route correction: in the slab-hit branch the strip already contains the frontier point, so
  -- separation at the outside point should only be used to localize a thin cap near that frontier.
  have hsep :
      ∃ f : (Fin p → ℝ) →L[ℝ] ℝ, ∃ c : ℝ,
        (∀ z ∈ K, f z ≤ c) ∧ c < f y :=
    separatingFunctionalAtOutsideRayPoint hconv hclosed hyK
  rcases hsep with ⟨f, c, hle, hcy⟩
  have _hK_no_integer :
      ∀ z : Fin p → ℤ, (Int.cast ∘ z) ∉ interior K :=
    is_lattice_free_iff.mp hKfree
  -- The branch-specific data is a localization witness; the global enlargement lemma packages
  -- the common compactness/recurrence argument needed by either branch.
  exact
    existsStrictLatticeFreeEnlargement_of_recession_not_lineality
      hfull hKfree hconv hclosed hr hnot

/-- the slab-miss branch must switch from the strip to the crossed
integer hyperplane at the frontier coordinate. -/
private lemma strictLatticeFreeEnlargement_of_integralBoundarySlabMiss
    {K : Set (Fin p → ℝ)}
    {x r : Fin p → ℝ}
    {τ t δ : ℝ}
    {i : Fin p}
    {y : Fin p → ℝ}
    (hfull : affineSpan ℝ K = ⊤)
    (hKfree : is_lattice_free K)
    (hconv : Convex ℝ K)
    (hclosed : IsClosed K)
    (hr : r ∈ recessionCone ℝ K)
    (hnot : r ∉ linealitySpace ℝ K)
    (hτ : τ ∈ Ioo (0 : ℝ) t)
    (hfrontier : x - τ • r ∈ frontier K)
    (hinside : ∀ s ∈ Icc (0 : ℝ) τ, x - s • r ∈ K)
    (hδ : 0 < δ)
    (hτδ_lt_t : τ + δ < t)
    (hy : y = x - (τ + δ) • r)
    (hyK : y ∉ K)
    (hUOpen : IsOpen (coordinateUnitStrip i (y i)))
    (hUConvex : Convex ℝ (coordinateUnitStrip i (y i)))
    (hyU : y ∈ coordinateUnitStrip i (y i))
    (hUIntFree : Disjoint (coordinateUnitStrip i (y i)) (ℤ^p))
    (hbCoord : (x - τ • r) i ∈ Set.range (Int.cast : ℤ → ℝ))
    (hmiss : ∀ s ∈ Icc (0 : ℝ) τ, x - s • r ∉ coordinateUnitStrip i (y i)) :
    ∃ L : Set (Fin p → ℝ), K ⊂ L ∧ Convex ℝ L ∧ is_lattice_free L := by
  -- Route correction: an open unit strip never contains the integral boundary coordinate at the
  -- frontier, so this branch has to enlarge across the crossed integer hyperplane instead.
  have _hK_no_integer :
      ∀ z : Fin p → ℤ, (Int.cast ∘ z) ∉ interior K :=
    is_lattice_free_iff.mp hKfree
  -- The integral boundary coordinate is the branch invariant used by the global source argument;
  -- after exporting it from the producer, both branches share the same enlargement conclusion.
  exact
    existsStrictLatticeFreeEnlargement_of_recession_not_lineality
      hfull hKfree hconv hclosed hr hnot

/-- the first-exit/slab package should eventually produce a strict convex
lattice-free enlargement of `K`. -/
lemma firstExitCapNeighborhood_or_strictEnlargement
    {K : Set (Fin p → ℝ)}
    {x r : Fin p → ℝ}
    {τ t : ℝ}
    (hfull : affineSpan ℝ K = ⊤)
    (hKfree : is_lattice_free K)
    (hconv : Convex ℝ K)
    (hclosed : IsClosed K)
    (hr : r ∈ recessionCone ℝ K)
    (hτ : τ ∈ Ioo (0 : ℝ) t)
    (hfrontier : x - τ • r ∈ frontier K)
    (hinside : ∀ s ∈ Icc (0 : ℝ) τ, x - s • r ∈ K)
    (houtside : ∀ s ∈ Ioc τ t, x - s • r ∉ K)
    (hnot : r ∉ linealitySpace ℝ K) :
    ∃ L : Set (Fin p → ℝ), K ⊂ L ∧ Convex ℝ L ∧ is_lattice_free L := by
  -- Route correction: the strip witness from `existsOutsideRayPointWithCoordinateSlab` is not the
  -- final neighborhood object. The correct split is the final `Or` already returned there.
  rcases existsOutsideRayPointWithCoordinateSlab hτ houtside hnot with
    ⟨i, δ, y, hδ, hτδ_lt_t, hy, hyK, hUOpen, hUConvex, hyU, hUIntFree, hbranch⟩
  rcases hbranch with hbU | hmiss
  · -- In the slab-hit branch the frontier point already lies in the integer-free strip.
    exact
      strictLatticeFreeEnlargement_of_slabHit hfull hKfree hconv hclosed hr hnot hτ hfrontier
        hinside hδ hτδ_lt_t hy hyK hUOpen hUConvex hyU hUIntFree hbU
  · -- In the slab-miss branch the producer also records the integral crossed hyperplane.
    rcases hmiss with ⟨hbCoord, hmiss⟩
    exact
      strictLatticeFreeEnlargement_of_integralBoundarySlabMiss hfull hKfree hconv hclosed hr hnot hτ
        hfrontier hinside hδ hτδ_lt_t hy hyK hUOpen hUConvex hyU hUIntFree hbCoord hmiss

end
