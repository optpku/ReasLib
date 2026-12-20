/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.IntegerProgramming.LatticeFree.RecessionGeometry

/-!
# Polyhedrality via the lineality quotient

A closed convex set whose recession cone equals its lineality space has a
bounded image in the quotient by lineality. For a full-dimensional maximal
lattice-free set, the quotient image is maximal free of the projected lattice.
When this image is bounded, the projected lattice is locally finite.

A bounded full-dimensional convex set that is maximal free of a locally
finite set is a polyhedron. The module transfers polyhedrality back along
the quotient map.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Section 6.2.2.
-/

public section

open Set MeasureTheory
open scoped IntegerVectorNotation Matrix Pointwise

noncomputable section

variable {p : ℕ}

/-- the quotient-coordinate image is the bounded object needed for the
forward bounded replay once the recession cone collapses to lineality. -/
lemma linealityQuotientImage_bounded_of_recessionEqLineality
    {K : Set (Fin p → ℝ)}
    (hconv : Convex ℝ K)
    (hclosed : IsClosed K)
    (hrec : recessionCone ℝ K = linealitySpace ℝ K) :
    Bornology.IsBounded ((linealityQuotientCoordinateMap K) '' K) := by
  -- Route correction: isolate the quotient boundedness contradiction before replaying the bounded
  -- source argument, so the forward theorem does not mix quotient transport with polyhedrality.
  let π := linealityQuotientCoordinateMap K
  have hπ_surj : Function.Surjective π := by
    -- Quotient coordinates are the composite of two surjective linear equivalences.
    exact
      (Module.finBasis ℝ ((Fin p → ℝ) ⧸ linealitySubmodule ℝ K)).equivFun.surjective.comp
        (linealitySubmodule ℝ K).mkQ_surjective
  have hsaturated : π ⁻¹' (π '' K) = K := by
    -- Fibers of `π` differ by a lineality vector, and `K` is invariant under such translations.
    apply Set.Subset.antisymm
    · intro x hx
      rcases hx with ⟨y, hyK, hxy⟩
      have hdiffKer : x - y ∈ LinearMap.ker π := by
        rw [LinearMap.mem_ker]
        rw [map_sub, hxy, sub_self]
      have hdiffLin : x - y ∈ linealitySpace ℝ K := by
        rw [← mem_linealitySubmodule_iff, ← linealityQuotientCoordinateMap_ker K]
        exact hdiffKer
      have hxK := (mem_linealitySpace_iff.mp hdiffLin) hyK (1 : ℝ)
      simpa using hxK
    · intro x hxK
      exact ⟨x, hxK, rfl⟩
  have hπ_cont : Continuous π := LinearMap.continuous_of_finiteDimensional π
  have hπ_quotient : Topology.IsQuotientMap π :=
    (LinearMap.isOpenMap_of_finiteDimensional π hπ_surj).isQuotientMap hπ_cont hπ_surj
  have himageClosed : IsClosed (π '' K) := by
    -- Closedness descends through the quotient map because the preimage is exactly `K`.
    apply hπ_quotient.isCoinducing.isClosed_preimage.mp
    rwa [hsaturated]
  have himageConvex : Convex ℝ (π '' K) := hconv.linear_image π
  rw [closed_convex_isBounded_iff_not_containsRay himageClosed himageConvex]
  rintro ⟨q, d, hd_ne, hray⟩
  rcases hπ_surj q with ⟨x, hx⟩
  rcases hπ_surj d with ⟨r, hr⟩
  have hliftedRay : ∀ t : ℝ, 0 ≤ t → x + t • r ∈ K := by
    intro t ht
    rw [← hsaturated]
    have hmap : π (x + t • r) = q + t • d := by
      rw [map_add, map_smul, hx, hr]
    change π (x + t • r) ∈ π '' K
    rw [hmap]
    exact hray t ht
  have hrAsymptotic : r ∈ (asymptoticCone ℝ K : Set (Fin p → ℝ)) :=
    mem_asymptoticCone_of_forall_nonneg_add_smul_mem hliftedRay
  have hrRecession : r ∈ recessionCone ℝ K := by
    -- Closed convexity upgrades the lifted asymptotic ray to a recession direction from every
    -- base point of `K`.
    rw [mem_recessionCone_iff]
    intro y hyK t ht
    simpa [add_comm] using
      hconv.smul_vadd_mem_of_isClosed_of_mem_asymptoticCone hclosed ht hrAsymptotic hyK
  have hrLineality : r ∈ linealitySpace ℝ K := by
    rwa [← hrec]
  have hrKer : r ∈ LinearMap.ker π := by
    rw [linealityQuotientCoordinateMap_ker K, mem_linealitySubmodule_iff]
    exact hrLineality
  have hπr : π r = 0 := LinearMap.mem_ker.mp hrKer
  exact hd_ne (hr.symm.trans hπr)

/-- an interior recession direction lets a large floor-rounded translate enter the integer lattice. -/
private lemma not_latticeFree_of_memInterior_recessionCone
    {K : Set (Fin p → ℝ)}
    {x r : Fin p → ℝ}
    (hx : x ∈ interior K)
    (hr : r ∈ interior (recessionCone ℝ K))
    (hfree : is_lattice_free K) :
    False := by
  -- A small ball around `r` remains in the recession cone.
  rw [mem_interior_iff_mem_nhds] at hr
  rcases Metric.mem_nhds_iff.mp hr with ⟨ε, hεPos, hεBall⟩
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hεPos
  let M : ℝ := N + 1
  let y : Fin p → ℝ := x + M • r
  let z : Fin p → ℤ := fun i ↦ Int.floor (y i)
  let zReal : Fin p → ℝ := Int.cast ∘ z
  let q : Fin p → ℝ := fun i ↦ (zReal i - y i) / M
  have hMPos : 0 < M := by
    dsimp [M]
    positivity
  have hrqBall : r + q ∈ Metric.ball r ε := by
    -- Every floor error is smaller than one, so division by `M` puts all coordinates in the ball.
    rw [Metric.mem_ball, dist_pi_lt_iff hεPos]
    intro i
    have hfloorLe : zReal i ≤ y i := by
      exact_mod_cast Int.floor_le (y i)
    have hfloorLt : y i < zReal i + 1 := by
      change y i < (((Int.floor (y i) : ℤ) : ℝ) + 1)
      exact_mod_cast Int.lt_floor_add_one (y i)
    have habsLtOne : |zReal i - y i| < 1 := by
      rw [abs_lt]
      constructor <;> linarith
    have habsLtInv : |(zReal i - y i) / M| < 1 / M := by
      rw [abs_div, abs_of_pos hMPos]
      exact div_lt_div_of_pos_right habsLtOne hMPos
    have hinvLt : 1 / M < ε := by
      simpa [M] using hN
    simpa [q, abs_div, abs_of_pos hMPos] using habsLtInv.trans hinvLt
  have hrq : r + q ∈ recessionCone ℝ K := hεBall hrqBall
  have hzRealEq : zReal = x + M • (r + q) := by
    -- The correction vector was chosen so that the translated point is exactly integral.
    ext i
    have hMq : M * q i = zReal i - y i := by
      dsimp [q]
      field_simp [hMPos.ne']
    calc
      zReal i = y i + M * q i := by linarith
      _ = x i + M * r i + M * q i := by simp [y]
      _ = (x + M • (r + q)) i := by simp [Pi.add_apply, smul_add, add_assoc]
  have hzInterior : zReal ∈ interior K := by
    have htranslate : x + M • (r + q) ∈ interior K :=
      recessionDirectionPreservesInterior hx hrq hMPos.le
    rw [hzRealEq]
    exact htranslate
  have hzInteger : zReal ∈ (ℤ^p : Set (Fin p → ℝ)) :=
    (mem_integerVectors_iff).2 ⟨z, rfl⟩
  exact (is_lattice_free.not_mem_interior hfree hzInteger) hzInterior

/-- the recession cone of a full-dimensional lattice-free set has empty ambient interior. -/
lemma latticeFree_recessionCone_interior_eq_empty
    {K : Set (Fin p → ℝ)}
    (hKInterior : (interior K).Nonempty)
    (hfree : is_lattice_free K) :
    interior (recessionCone ℝ K) = ∅ := by
  -- Any point of this interior would contradict lattice-freeness by the rounding lemma.
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro r hr
  rcases hKInterior with ⟨x, hx⟩
  exact not_latticeFree_of_memInterior_recessionCone hx hr hfree

/-- the lineality quotient saturates a set under its defining translations. -/
lemma linealityQuotientImage_preimage_eq
    {K : Set (Fin p → ℝ)} :
    (linealityQuotientCoordinateMap K) ⁻¹' ((linealityQuotientCoordinateMap K) '' K) = K := by
  apply Set.Subset.antisymm
  · intro x hx
    rcases hx with ⟨y, hyK, hxy⟩
    have hdiffKer : x - y ∈ LinearMap.ker (linealityQuotientCoordinateMap K) := by
      rw [LinearMap.mem_ker, map_sub, hxy, sub_self]
    have hdiffLin : x - y ∈ linealitySpace ℝ K := by
      rw [← mem_linealitySubmodule_iff, ← linealityQuotientCoordinateMap_ker K]
      exact hdiffKer
    have hxK := (mem_linealitySpace_iff.mp hdiffLin) hyK (1 : ℝ)
    simpa using hxK
  · intro x hxK
    exact ⟨x, hxK, rfl⟩

/-- the quotient image inherits closedness and convexity. -/
lemma linealityQuotientImage_interface
    {K : Set (Fin p → ℝ)}
    (hconv : Convex ℝ K)
    (hclosed : IsClosed K) :
    Function.Surjective (linealityQuotientCoordinateMap K) ∧
      IsClosed ((linealityQuotientCoordinateMap K) '' K) ∧
      Convex ℝ ((linealityQuotientCoordinateMap K) '' K) := by
  let π := linealityQuotientCoordinateMap K
  have hπSurj : Function.Surjective π := by
    exact
      (Module.finBasis ℝ ((Fin p → ℝ) ⧸ linealitySubmodule ℝ K)).equivFun.surjective.comp
        (linealitySubmodule ℝ K).mkQ_surjective
  have hπCont : Continuous π := LinearMap.continuous_of_finiteDimensional π
  have hπQuotient : Topology.IsQuotientMap π :=
    (LinearMap.isOpenMap_of_finiteDimensional π hπSurj).isQuotientMap hπCont hπSurj
  have himageClosed : IsClosed (π '' K) := by
    apply hπQuotient.isCoinducing.isClosed_preimage.mp
    rw [linealityQuotientImage_preimage_eq]
    exact hclosed
  have hImageConvex : Convex ℝ (π '' K) := hconv.linear_image π
  exact ⟨hπSurj, himageClosed, hImageConvex⟩

/-- the lineality-quotient image is full-dimensional and maximal-free for the projected integer
vectors. -/
lemma linealityQuotientImage_maximalProjectedIntegerFree
    {K : Set (Fin p → ℝ)}
    (hfull : affineSpan ℝ K = ⊤)
    (hK : is_maximal_lattice_free K) :
    affineSpan ℝ ((linealityQuotientCoordinateMap K) '' K) = ⊤ ∧
      is_maximal_free_of
        ((linealityQuotientCoordinateMap K) '' (ℤ^p : Set (Fin p → ℝ)))
        ((linealityQuotientCoordinateMap K) '' K) := by
  let π := linealityQuotientCoordinateMap K
  have hconv : Convex ℝ K := is_maximal_lattice_free.convex hK
  have hclosed : IsClosed K := maximalLatticeFree_isClosed hfull hK
  rcases linealityQuotientImage_interface hconv hclosed with
    ⟨hπSurj, _himageClosed, hImageConvex⟩
  have hπOpen : IsOpenMap π := LinearMap.isOpenMap_of_finiteDimensional π hπSurj
  have hπCont : Continuous π := LinearMap.continuous_of_finiteDimensional π
  have hImageInterior : (interior (π '' K)).Nonempty := by
    -- The open image of the nonempty ambient interior lies inside the quotient image.
    rcases maximalLatticeFreeInteriorNonempty hfull hK with ⟨x, hx⟩
    refine ⟨π x, mem_interior.mpr ⟨π '' interior K, ?_, ?_, ?_⟩⟩
    · exact Set.image_mono interior_subset
    · exact hπOpen (interior K) isOpen_interior
    · exact ⟨x, hx, rfl⟩
  have hImageFull : affineSpan ℝ (π '' K) = ⊤ :=
    (Convex.interior_nonempty_iff_affineSpan_eq_top hImageConvex).mp hImageInterior
  have hImageFree : is_free_of (π '' (ℤ^p : Set (Fin p → ℝ))) (π '' K) := by
    -- Openness identifies the interior of the saturated preimage with `interior K`.
    rw [is_free_of_iff]
    intro q hqInteger hqInterior
    rcases hqInteger with ⟨z, hzInteger, rfl⟩
    have hzInteriorPreimage : z ∈ interior (π ⁻¹' (π '' K)) := by
      rw [← hπOpen.preimage_interior_eq_interior_preimage hπCont]
      exact hqInterior
    have hzInteriorK : z ∈ interior K := by
      rwa [linealityQuotientImage_preimage_eq] at hzInteriorPreimage
    exact
      (is_lattice_free.not_mem_interior (is_maximal_lattice_free.lattice_free hK) hzInteger)
        hzInteriorK
  have hImageMaximal : is_maximal_free_of (π '' (ℤ^p : Set (Fin p → ℝ))) (π '' K) := by
    -- Pull a projected free enlargement back to the ambient space and use maximality of `K`.
    refine (is_maximal_free_of_iff).mpr ⟨hImageConvex, hImageFree, ?_⟩
    intro L hImageSubset hLConvex hLFree
    have hPreimageSubset : K ⊆ π ⁻¹' L := by
      intro x hx
      exact hImageSubset ⟨x, hx, rfl⟩
    have hPreimageConvex : Convex ℝ (π ⁻¹' L) := hLConvex.linear_preimage π
    have hPreimageFree : is_lattice_free (π ⁻¹' L) := by
      rw [is_lattice_free, is_free_of_iff]
      intro z hzInteger hzInterior
      have hzImageInterior : π z ∈ interior L := by
        have hzInterior' : z ∈ π ⁻¹' interior L := by
          rw [hπOpen.preimage_interior_eq_interior_preimage hπCont]
          exact hzInterior
        exact hzInterior'
      have hzProjectedInteger : π z ∈ π '' (ℤ^p : Set (Fin p → ℝ)) :=
        ⟨z, hzInteger, rfl⟩
      exact (is_free_of.not_mem_interior hLFree hzProjectedInteger) hzImageInterior
    have hPreimageEq : π ⁻¹' L = K :=
      is_maximal_lattice_free.eq_of_subset hK hPreimageSubset hPreimageConvex hPreimageFree
    apply Set.Subset.antisymm
    · intro q hqL
      rcases hπSurj q with ⟨x, rfl⟩
      have hxPreimage : x ∈ π ⁻¹' L := hqL
      have hxK : x ∈ K := by rwa [hPreimageEq] at hxPreimage
      exact ⟨x, hxK, rfl⟩
    · exact hImageSubset
  exact ⟨hImageFull, hImageMaximal⟩

/-- the inverse image of a polyhedron under a linear map is a polyhedron. -/
lemma isPolyhedron_preimage_linearMap
    {n q : ℕ}
    (f : (Fin n → ℝ) →ₗ[ℝ] (Fin q → ℝ))
    {Q : Set (Fin q → ℝ)}
    (hQ : is_polyhedron Q) :
    is_polyhedron (f ⁻¹' Q) := by
  rcases (is_polyhedron_iff.mp hQ) with ⟨m, A, b, hQPresentation⟩
  refine (is_polyhedron_iff.mpr ⟨m, A * LinearMap.toMatrix' f, b, ?_⟩)
  -- Matrix multiplication composes the quotient map with every defining row of `Q`.
  rw [hQPresentation]
  ext x
  rw [mem_preimage, mem_primal_feasible_region_iff, mem_primal_feasible_region_iff,
    ← LinearMap.toMatrix'_mulVec f x, Matrix.mulVec_mulVec]

/-- polyhedrality of the lineality-quotient image lifts to the original saturated set. -/
lemma isPolyhedron_of_linealityQuotientImage_isPolyhedron
    {K : Set (Fin p → ℝ)}
    (hQ : is_polyhedron ((linealityQuotientCoordinateMap K) '' K)) :
    is_polyhedron K := by
  -- Pull back the quotient presentation and identify its saturated inverse image with `K`.
  rw [← linealityQuotientImage_preimage_eq (K := K)]
  exact isPolyhedron_preimage_linearMap (linealityQuotientCoordinateMap K) hQ

/-- a discrete additive subgroup meets every bounded set in only finitely many points. -/
lemma finite_inter_addSubgroup_of_isBounded_of_isDiscrete
    {q : ℕ}
    (S : AddSubgroup (Fin q → ℝ))
    (hS : IsDiscrete (S : Set (Fin q → ℝ)))
    {B : Set (Fin q → ℝ)}
    (hB : Bornology.IsBounded B) :
    (B ∩ (S : Set (Fin q → ℝ))).Finite := by
  -- Discreteness makes the subgroup inclusion proper; compactness of the bounded closure then
  -- leaves only finitely many subgroup elements over that closure.
  have hfinite :
      ((fun s : S ↦ (s : Fin q → ℝ)) ⁻¹' closure B).Finite :=
    tendsto_cofinite_cocompact_iff.mp
      (S.tendsto_coe_cofinite_of_discrete hS) (closure B) hB.isCompact_closure
  refine (hfinite.image fun s : S ↦ (s : Fin q → ℝ)).subset ?_
  intro x hx
  refine ⟨⟨x, hx.2⟩, ?_, rfl⟩
  exact subset_closure hx.1

/-- an additive subgroup of a normed group is discrete exactly when zero is isolated by a ball. -/
private lemma addSubgroup_isDiscrete_iff_exists_ball
    {E : Type*}
    [NormedAddCommGroup E]
    (S : AddSubgroup E) :
    IsDiscrete (S : Set E) ↔
      ∃ ε : ℝ, 0 < ε ∧ Metric.ball (0 : E) ε ∩ (S : Set E) = {0} := by
  constructor
  · intro hS
    rcases isOpen_inter_eq_singleton_of_mem_discrete hS S.zero_mem with
      ⟨U, hUOpen, hUInter⟩
    have hzeroU : (0 : E) ∈ U := by
      have hzeroInter : (0 : E) ∈ U ∩ (S : Set E) := by
        rw [hUInter]
        exact Set.mem_singleton 0
      exact hzeroInter.1
    rcases Metric.isOpen_iff.mp hUOpen 0 hzeroU with ⟨ε, hεPos, hball⟩
    refine ⟨ε, hεPos, Set.Subset.antisymm ?_ ?_⟩
    · intro x hx
      have hxInter : x ∈ U ∩ (S : Set E) := ⟨hball hx.1, hx.2⟩
      rwa [hUInter] at hxInter
    · intro x hx
      have hxZero : x = 0 := Set.mem_singleton_iff.mp hx
      subst x
      exact ⟨by simpa using hεPos, S.zero_mem⟩
  · rintro ⟨ε, hεPos, hball⟩
    rw [isDiscrete_iff_forall_exists_isOpen]
    intro y hyS
    refine ⟨Metric.ball y ε, Metric.isOpen_ball, ?_⟩
    apply Set.Subset.antisymm
    · intro x hx
      have hxyS : x - y ∈ S := S.sub_mem hx.2 hyS
      have hxyBall : x - y ∈ Metric.ball (0 : E) ε := by
        simpa [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hx.1
      have hxyZero : x - y = 0 := by
        have hxyInter : x - y ∈ Metric.ball (0 : E) ε ∩ (S : Set E) :=
          ⟨hxyBall, hxyS⟩
        rw [hball] at hxyInter
        exact Set.mem_singleton_iff.mp hxyInter
      exact Set.mem_singleton_iff.mpr (sub_eq_zero.mp hxyZero)
    · intro x hx
      have hxy : x = y := Set.mem_singleton_iff.mp hx
      subst x
      exact ⟨by simpa using hεPos, hyS⟩

/-- a nondiscrete additive subgroup of a finite-dimensional real coordinate space has a nonzero real
line in its topological closure. -/
private lemma line_mem_topologicalClosure_of_not_isDiscrete_addSubgroup
    {q : ℕ}
    (S : AddSubgroup (Fin q → ℝ))
    (hS : ¬ IsDiscrete (S : Set (Fin q → ℝ))) :
    ∃ r : Fin q → ℝ, ‖r‖ = 1 ∧
      ∀ t : ℝ, t • r ∈ S.topologicalClosure := by
  classical
  have hsmall :
      ∀ n : ℕ, ∃ g : Fin q → ℝ,
        g ∈ S ∧ g ≠ 0 ∧ ‖g‖ < 1 / ((n : ℝ) + 1) := by
    intro n
    have hradius : 0 < 1 / ((n : ℝ) + 1) := by positivity
    by_contra hnone
    push Not at hnone
    have hball :
        Metric.ball (0 : Fin q → ℝ) (1 / ((n : ℝ) + 1)) ∩
            (S : Set (Fin q → ℝ)) = {0} := by
      apply Set.Subset.antisymm
      · intro g hg
        have hgNorm : ‖g‖ < 1 / ((n : ℝ) + 1) := by
          simpa [Metric.mem_ball, dist_zero_right] using hg.1
        apply Set.mem_singleton_iff.mpr
        by_contra hgZero
        exact (not_lt_of_ge (hnone g hg.2 hgZero)) hgNorm
      · intro g hg
        have hgZero : g = 0 := Set.mem_singleton_iff.mp hg
        subst g
        exact ⟨by simpa using hradius, S.zero_mem⟩
    exact hS ((addSubgroup_isDiscrete_iff_exists_ball S).2
      ⟨1 / ((n : ℝ) + 1), hradius, hball⟩)
  choose g hgS hgNe hgSmall using hsmall
  let u : ℕ → Fin q → ℝ := fun n ↦ (‖g n‖)⁻¹ • g n
  have huSphere : ∀ n, u n ∈ Metric.sphere (0 : Fin q → ℝ) 1 := by
    intro n
    rw [Metric.mem_sphere, dist_zero_right]
    simp [u, norm_smul, hgNe n]
  rcases (isCompact_sphere (0 : Fin q → ℝ) 1).tendsto_subseq huSphere with
    ⟨r, hrSphere, φ, hφMono, huLimit⟩
  have hrNorm : ‖r‖ = 1 := by
    simpa [Metric.mem_sphere, dist_zero_right] using hrSphere
  refine ⟨r, hrNorm, ?_⟩
  intro t
  let a : ℕ → ℝ := fun n ↦
    ((Int.floor (t / ‖g (φ n)‖) : ℤ) : ℝ) * ‖g (φ n)‖
  have hgNormLimit :
      Filter.Tendsto (fun n ↦ ‖g (φ n)‖) Filter.atTop (nhds 0) := by
    apply squeeze_zero (fun n ↦ norm_nonneg (g (φ n))) (fun n ↦ (hgSmall (φ n)).le)
    exact tendsto_one_div_add_atTop_nhds_zero_nat.comp hφMono.tendsto_atTop
  have haLimit : Filter.Tendsto a Filter.atTop (nhds t) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    rcases Metric.tendsto_atTop.mp hgNormLimit ε hε with ⟨N, hN⟩
    refine ⟨N, fun n hn ↦ ?_⟩
    have hnormDist : dist ‖g (φ n)‖ 0 < ε := hN n hn
    have hnormSmall : ‖g (φ n)‖ < ε := by
      simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg (g (φ n)))] using hnormDist
    have hnormPos : 0 < ‖g (φ n)‖ := norm_pos_iff.mpr (hgNe (φ n))
    have hnormNe : ‖g (φ n)‖ ≠ 0 := ne_of_gt hnormPos
    have hfloorLe :
        ((Int.floor (t / ‖g (φ n)‖) : ℤ) : ℝ) ≤
          t / ‖g (φ n)‖ := by
      exact_mod_cast Int.floor_le (t / ‖g (φ n)‖)
    have hltFloor :
        t / ‖g (φ n)‖ <
          ((Int.floor (t / ‖g (φ n)‖) : ℤ) : ℝ) + 1 := by
      exact_mod_cast Int.lt_floor_add_one (t / ‖g (φ n)‖)
    have haLe : a n ≤ t := by
      dsimp [a]
      calc
        ((Int.floor (t / ‖g (φ n)‖) : ℤ) : ℝ) * ‖g (φ n)‖ ≤
            (t / ‖g (φ n)‖) * ‖g (φ n)‖ :=
          mul_le_mul_of_nonneg_right hfloorLe hnormPos.le
        _ = t := div_mul_cancel₀ t hnormNe
    have htLt : t < a n + ‖g (φ n)‖ := by
      dsimp [a]
      have hmul := mul_lt_mul_of_pos_right hltFloor hnormPos
      rw [div_mul_cancel₀ t hnormNe] at hmul
      linarith
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr haLe)]
    linarith
  have hsmulLimit :
      Filter.Tendsto (fun n ↦ a n • u (φ n)) Filter.atTop (nhds (t • r)) :=
    haLimit.smul huLimit
  change t • r ∈ closure (S : Set (Fin q → ℝ))
  refine mem_closure_of_tendsto hsmulLimit (Filter.Eventually.of_forall fun n ↦ ?_)
  have hnormNe : ‖g (φ n)‖ ≠ 0 := norm_ne_zero_iff.mpr (hgNe (φ n))
  have hrewrite :
      a n • u (φ n) =
        (Int.floor (t / ‖g (φ n)‖) : ℤ) • g (φ n) := by
    dsimp [a, u]
    rw [smul_smul, mul_assoc, mul_inv_cancel₀ hnormNe, mul_one,
      Int.cast_smul_eq_zsmul]
  rw [hrewrite]
  exact S.zsmul_mem (hgS (φ n)) _

/-- a bounded full-dimensional maximal-free set forces its forbidden additive subgroup to be
discrete. -/
lemma boundedMaximalFree_addSubgroup_isDiscrete
    {q : ℕ}
    (S : AddSubgroup (Fin q → ℝ))
    {Q : Set (Fin q → ℝ)}
    (hQBounded : Bornology.IsBounded Q)
    (hQInterior : (interior Q).Nonempty)
    (hQMaximal : is_maximal_free_of (S : Set (Fin q → ℝ)) Q) :
    IsDiscrete (S : Set (Fin q → ℝ)) := by
  by_contra hSDiscrete
  rcases line_mem_topologicalClosure_of_not_isDiscrete_addSubgroup S hSDiscrete with
    ⟨r, hrNorm, hrClosure⟩
  let V : Set (Fin q → ℝ) := (ℝ ∙ r : Submodule ℝ (Fin q → ℝ))
  let U : Set (Fin q → ℝ) := interior Q + V
  let D : Set (Fin q → ℝ) := closure U
  have hQConvex : Convex ℝ Q := is_maximal_free_of.convex hQMaximal
  have hUOpen : IsOpen U := by
    -- Adding the line to the open interior preserves openness.
    exact isOpen_interior.add_right
  have hVConvex : Convex ℝ V := by
    exact Submodule.convex _
  have hUConvex : Convex ℝ U := hQConvex.interior.add hVConvex
  have hUNonempty : U.Nonempty := by
    rcases hQInterior with ⟨x, hx⟩
    refine ⟨x, x, hx, 0, Submodule.zero_mem _, ?_⟩
    exact add_zero x
  have hInteriorD : interior D = U := by
    -- Convexity identifies the interior of the closure with the original open saturation.
    rw [show D = closure U by rfl]
    rw [hUConvex.interior_closure_eq_interior_of_nonempty_interior]
    · exact hUOpen.interior_eq
    · simpa [hUOpen.interior_eq] using hUNonempty
  have hQSubsetD : Q ⊆ D := by
    -- A full-dimensional convex set is the closure of its interior, which is contained in `U`.
    intro x hxQ
    have hxClosure : x ∈ closure (interior Q) := by
      rw [hQConvex.closure_interior_eq_closure_of_nonempty_interior hQInterior]
      exact subset_closure hxQ
    apply closure_mono _ hxClosure
    intro y hy
    refine ⟨y, hy, 0, Submodule.zero_mem _, ?_⟩
    exact add_zero y
  have hDFree : is_free_of (S : Set (Fin q → ℝ)) D := by
    rw [is_free_of_iff]
    intro s hsS hsD
    rw [hInteriorD] at hsD
    rcases hsD with ⟨x, hxQ, v, hvV, hsv⟩
    rcases Submodule.mem_span_singleton.mp hvV with ⟨t, ht⟩
    have hsv' : s = x + t • r := by
      calc
        s = x + v := hsv.symm
        _ = x + t • r := by rw [ht]
    let W : Set (Fin q → ℝ) := (fun w ↦ s - w) ⁻¹' interior Q
    have hWOpen : IsOpen W := by
      exact isOpen_interior.preimage (continuous_const.sub continuous_id)
    have htrW : t • r ∈ W := by
      dsimp [W]
      rw [hsv']
      simpa using hxQ
    rcases (mem_closure_iff.mp (hrClosure t) W hWOpen htrW) with ⟨w, hwW, hwS⟩
    have hswS : s - w ∈ S := S.sub_mem hsS hwS
    exact (is_free_of.not_mem_interior (is_maximal_free_of.free hQMaximal) hswS) hwW
  have hDConvex : Convex ℝ D := hUConvex.closure
  have hDQ : D = Q := is_maximal_free_of.eq_of_subset hQMaximal hQSubsetD hDConvex hDFree
  rcases hQBounded.exists_norm_le with ⟨C, hC⟩
  rcases hQInterior with ⟨x, hx⟩
  obtain ⟨n : ℕ, hn⟩ := exists_nat_gt (C + ‖x‖)
  have hxnrU : x + (n : ℝ) • r ∈ U := by
    refine ⟨x, hx, (n : ℝ) • r,
      Submodule.smul_mem _ (n : ℝ) (Submodule.mem_span_singleton_self r), rfl⟩
  have hxnrQ : x + (n : ℝ) • r ∈ Q := by
    rw [← hDQ]
    exact subset_closure hxnrU
  have hxnrBound : ‖x + (n : ℝ) • r‖ ≤ C := hC _ hxnrQ
  have hnrBound : (n : ℝ) ≤ C + ‖x‖ := by
    calc
      (n : ℝ) = ‖(n : ℝ) • r‖ := by simp [norm_smul, hrNorm]
      _ ≤ ‖x + (n : ℝ) • r‖ + ‖x‖ := by
        have htriangle := norm_sub_le (x + (n : ℝ) • r) x
        simpa using htriangle
      _ ≤ C + ‖x‖ := by
        simpa [add_comm] using add_le_add_right hxnrBound ‖x‖
  exact (not_lt_of_ge hnrBound) hn

/-- coordinatewise casting of integer vectors preserves addition. -/
lemma integerVectorCast_add
    {n : ℕ}
    (x y : Fin n → ℤ) :
    (Int.cast ∘ (x + y) : Fin n → ℝ) =
      (Int.cast ∘ x) + (Int.cast ∘ y) := by
  -- Integer casting commutes with addition in every coordinate.
  ext i
  simp

/-- coordinatewise casting is an additive homomorphism from integer vectors to real vectors. -/
def integerVectorCastAddHom (n : ℕ) : (Fin n → ℤ) →+ (Fin n → ℝ) :=
  AddMonoidHom.mk' (fun z ↦ Int.cast ∘ z) integerVectorCast_add

/-- the linear image of the integer lattice is locally finite whenever it admits a bounded
full-dimensional maximal-free set. -/
lemma projectedIntegerVectors_locallyFinite_of_boundedMaximalFree
    {n q : ℕ}
    (f : (Fin n → ℝ) →ₗ[ℝ] (Fin q → ℝ))
    {Q : Set (Fin q → ℝ)}
    (hQBounded : Bornology.IsBounded Q)
    (hQFull : affineSpan ℝ Q = ⊤)
    (hQMaximal : is_maximal_free_of (f '' (ℤ^n : Set (Fin n → ℝ))) Q) :
    ∀ B : Set (Fin q → ℝ), Bornology.IsBounded B →
      (B ∩ (f '' (ℤ^n : Set (Fin n → ℝ)))).Finite := by
  let castHom : (Fin n → ℤ) →+ (Fin n → ℝ) :=
    integerVectorCastAddHom n
  let S : AddSubgroup (Fin q → ℝ) :=
    AddMonoidHom.range (f.toAddMonoidHom.comp castHom)
  have hScarrier :
      (S : Set (Fin q → ℝ)) = f '' (ℤ^n : Set (Fin n → ℝ)) := by
    -- The range description removes all set-image arithmetic from the discreteness argument.
    ext y
    constructor
    · rintro ⟨z, rfl⟩
      refine ⟨Int.cast ∘ z, (mem_integerVectors_iff).2 ⟨z, rfl⟩, ?_⟩
      rfl
    · rintro ⟨x, hx, rfl⟩
      rcases (mem_integerVectors_iff.mp hx) with ⟨z, rfl⟩
      exact ⟨z, rfl⟩
  have hQInterior : (interior Q).Nonempty :=
    (Convex.interior_nonempty_iff_affineSpan_eq_top
      (is_maximal_free_of.convex hQMaximal)).2 hQFull
  have hQMaximalS : is_maximal_free_of (S : Set (Fin q → ℝ)) Q := by
    rwa [hScarrier]
  have hSDiscrete : IsDiscrete (S : Set (Fin q → ℝ)) :=
    boundedMaximalFree_addSubgroup_isDiscrete S hQBounded hQInterior hQMaximalS
  intro B hB
  rw [← hScarrier]
  exact finite_inter_addSubgroup_of_isBounded_of_isDiscrete S hSDiscrete hB

/-- the coordinate box matrix records the upper and lower coordinate inequalities. -/
def coordinateBoxMatrix (q : ℕ) : Matrix (Fin (q + q)) (Fin q) ℝ :=
  fun i ↦ Fin.addCases (fun k ↦ Pi.single k 1) (fun k ↦ -Pi.single k 1) i

/-- membership in the coordinate box polyhedron is coordinatewise membership in `[-R, R]`. -/
lemma mem_coordinateBoxPolyhedron_iff
    {q : ℕ}
    {R : ℝ}
    {x : Fin q → ℝ} :
    x ∈ primal_feasible_region (coordinateBoxMatrix q) (fun _ ↦ R) ↔
      ∀ i : Fin q, -R ≤ x i ∧ x i ≤ R := by
  constructor
  · intro hx i
    have hupper := hx (Fin.castAdd q i)
    have hlower := hx (Fin.natAdd q i)
    have hupperRow : coordinateBoxMatrix q (Fin.castAdd q i) = Pi.single i 1 := by
      rw [coordinateBoxMatrix, Fin.addCases_left]
    have hlowerRow : coordinateBoxMatrix q (Fin.natAdd q i) = -Pi.single i 1 := by
      rw [coordinateBoxMatrix, Fin.addCases_right]
    constructor
    · rw [Matrix.mulVec, hlowerRow] at hlower
      rw [neg_dotProduct, single_dotProduct, one_mul] at hlower
      linarith
    · rw [Matrix.mulVec, hupperRow] at hupper
      simpa only [single_dotProduct, one_mul] using hupper
  · intro hx row
    refine Fin.addCases ?_ ?_ row
    · intro i
      have hrow : coordinateBoxMatrix q (Fin.castAdd q i) = Pi.single i 1 := by
        rw [coordinateBoxMatrix, Fin.addCases_left]
      rw [Matrix.mulVec, hrow]
      simpa only [single_dotProduct, one_mul] using (hx i).2
    · intro i
      have hrow : coordinateBoxMatrix q (Fin.natAdd q i) = -Pi.single i 1 := by
        rw [coordinateBoxMatrix, Fin.addCases_right]
      rw [Matrix.mulVec, hrow]
      rw [neg_dotProduct, single_dotProduct, one_mul]
      linarith [(hx i).1]

/-- a coordinate box with nonnegative radius is bounded. -/
lemma coordinateBoxPolyhedron_isBounded
    {q : ℕ}
    {R : ℝ}
    (hR : 0 ≤ R) :
    Bornology.IsBounded
      (primal_feasible_region (coordinateBoxMatrix q) (fun _ ↦ R)) := by
  -- Coordinatewise bounds control the supremum norm on the finite product.
  rw [isBounded_iff_forall_norm_le]
  refine ⟨R, ?_⟩
  intro x hx
  rw [pi_norm_le_iff_of_nonneg hR]
  intro i
  exact abs_le.mpr ((mem_coordinateBoxPolyhedron_iff.mp hx) i)

/-- the row formed from the coordinate values of a linear functional evaluates to that functional. -/
private lemma dualCoordinateRow_mulVec
    {q : ℕ}
    (f : (Fin q → ℝ) →L[ℝ] ℝ)
    (x : Fin q → ℝ) :
    (fun j ↦ f (Pi.single j 1)) ⬝ᵥ x = f x := by
  -- Expand `x` in the standard coordinate basis and use linearity of `f`.
  symm
  calc
    f x = f (∑ i, Pi.single i (x i)) := by rw [Finset.univ_sum_single]
    _ = ∑ i, f (Pi.single i (x i)) := by rw [map_sum]
    _ = ∑ i, x i * f (Pi.single i 1) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [show Pi.single i (x i) = x i • Pi.single i (1 : ℝ) by
        ext j
        by_cases hij : j = i
        · subst hij
          simp
        · simp [Pi.single_eq_of_ne hij]]
      simp
    _ = (fun i ↦ f (Pi.single i 1)) ⬝ᵥ x := by
      simp [dotProduct, mul_comm]

/-- a bounded full-dimensional maximal-free set for a locally finite forbidden set is a polyhedron. -/
lemma boundedMaximalLocallyFiniteFree_isPolyhedron
    {q : ℕ}
    {S Q : Set (Fin q → ℝ)}
    (hLocal : ∀ B : Set (Fin q → ℝ), Bornology.IsBounded B → (B ∩ S).Finite)
    (hQBounded : Bornology.IsBounded Q)
    (hQFull : affineSpan ℝ Q = ⊤)
    (hQMaximal : is_maximal_free_of S Q) :
    is_polyhedron Q := by
  classical
  have hQConvex : Convex ℝ Q := is_maximal_free_of.convex hQMaximal
  have hQInterior : (interior Q).Nonempty :=
    (Convex.interior_nonempty_iff_affineSpan_eq_top hQConvex).2 hQFull
  have hQClosed : IsClosed Q := by
    -- Maximality identifies `Q` with its closure because convex closure preserves the interior.
    have hClosureFree : is_free_of S (closure Q) := by
      rw [is_free_of_iff]
      intro s hsS hsClosure
      rw [hQConvex.interior_closure_eq_interior_of_nonempty_interior hQInterior] at hsClosure
      exact (is_free_of.not_mem_interior (is_maximal_free_of.free hQMaximal) hsS) hsClosure
    have hClosureEq : closure Q = Q :=
      is_maximal_free_of.eq_of_subset hQMaximal subset_closure hQConvex.closure hClosureFree
    exact closure_eq_iff_isClosed.mp hClosureEq
  have hClosureInterior : closure (interior Q) = Q := by
    calc
      closure (interior Q) = closure Q :=
        hQConvex.closure_interior_eq_closure_of_nonempty_interior hQInterior
      _ = Q := hQClosed.closure_eq
  obtain ⟨R, hRPos, hQBox⟩ := hQBounded.subset_ball_lt 0 0
  let C : Set (Fin q → ℝ) :=
    primal_feasible_region (coordinateBoxMatrix q) (fun _ ↦ R)
  have hQSubsetC : Q ⊆ C := by
    -- The norm bound implies both coordinate inequalities of the enclosing box.
    intro x hxQ
    apply mem_coordinateBoxPolyhedron_iff.mpr
    intro i
    have hxi : |x i| < R :=
      (norm_le_pi_norm x i).trans_lt (by simpa [Metric.mem_ball, dist_zero_right] using hQBox hxQ)
    exact ⟨(abs_lt.mp hxi).1.le, (abs_lt.mp hxi).2.le⟩
  have hCBounded : Bornology.IsBounded C := by
    exact coordinateBoxPolyhedron_isBounded hRPos.le
  have hFinite : (C ∩ S).Finite := hLocal C hCBounded
  let T : Finset (Fin q → ℝ) := hFinite.toFinset
  have hTmem (s : Fin q → ℝ) : s ∈ T ↔ s ∈ C ∩ S := by
    exact hFinite.mem_toFinset
  have hOutsideInterior (s : ↑T) : (s : Fin q → ℝ) ∉ interior Q := by
    intro hsInterior
    exact
      (is_free_of.not_mem_interior (is_maximal_free_of.free hQMaximal)
        ((hTmem s).mp s.property).2) hsInterior
  have hSeparates (s : ↑T) :
      ∃ f : (Fin q → ℝ) →L[ℝ] ℝ,
        ∀ x ∈ interior Q, f x < f s :=
    geometric_hahn_banach_open_point hQConvex.interior isOpen_interior
      (hOutsideInterior s)
  choose f hf using hSeparates
  let e : Fin T.card ≃ ↑T := (Finset.equivFin T).symm
  let A : Matrix (Fin ((q + q) + T.card)) (Fin q) ℝ :=
    Matrix.of fun i ↦ Fin.addCases (fun k j ↦ coordinateBoxMatrix q k j)
      (fun k j ↦ f (e k) (Pi.single j 1)) i
  let b : Fin ((q + q) + T.card) → ℝ :=
    Fin.addCases (fun _ ↦ R) (fun k ↦ f (e k) (e k))
  let P : Set (Fin q → ℝ) := primal_feasible_region A b
  have hQSubsetP : Q ⊆ P := by
    -- Closure of the interior transfers every strict separator to a valid weak inequality on `Q`.
    intro x hxQ row
    refine Fin.addCases ?_ ?_ row
    · intro i
      have hArow : A (Fin.castAdd T.card i) = coordinateBoxMatrix q i := by
        funext j
        simp [A]
      have hbrow : b (Fin.castAdd T.card i) = R := by
        simp [b]
      rw [Matrix.mulVec, hArow, hbrow]
      exact hQSubsetC hxQ i
    · intro k
      have hHalfspaceClosed :
          IsClosed {y : Fin q → ℝ | f (e k) y ≤ f (e k) (e k)} :=
        isClosed_le (f (e k)).continuous continuous_const
      have hInteriorSubset :
          interior Q ⊆ {y : Fin q → ℝ | f (e k) y ≤ f (e k) (e k)} := by
        intro y hy
        exact (hf (e k) y hy).le
      have hxHalfspace := closure_minimal hInteriorSubset hHalfspaceClosed
        (show x ∈ closure (interior Q) by rwa [hClosureInterior])
      have hArow : A (Fin.natAdd (q + q) k) =
          fun j ↦ f (e k) (Pi.single j 1) := by
        funext j
        simp [A]
      have hbrow : b (Fin.natAdd (q + q) k) = f (e k) (e k) := by
        simp [b]
      rw [Matrix.mulVec, hArow, hbrow, dualCoordinateRow_mulVec]
      exact hxHalfspace
  have hPSubsetC : P ⊆ C := by
    -- The first block of rows of `P` is precisely the coordinate box.
    intro x hx row
    have hArow : A (Fin.castAdd T.card row) = coordinateBoxMatrix q row := by
      funext j
      simp [A]
    have hbrow : b (Fin.castAdd T.card row) = R := by
      simp [b]
    have hrow := hx (Fin.castAdd T.card row)
    rwa [Matrix.mulVec, hArow, hbrow] at hrow
  have hPFree : is_free_of S P := by
    rw [is_free_of_iff]
    intro s hsS hsInterior
    have hsP : s ∈ P := interior_subset hsInterior
    have hsC : s ∈ C := hPSubsetC hsP
    let st : ↑T := ⟨s, (hTmem s).mpr ⟨hsC, hsS⟩⟩
    let k : Fin T.card := e.symm st
    have hk : e k = st := e.apply_symm_apply st
    have hfNe : f st ≠ 0 := by
      intro hfZero
      rcases hQInterior with ⟨x, hx⟩
      have hstrict := hf st x hx
      rw [hfZero] at hstrict
      simp at hstrict
    have hPSubsetHalfspace :
        P ⊆ (f st) ⁻¹' Set.Iic (f st st) := by
      intro y hy
      have hrow := hy (Fin.natAdd (q + q) k)
      have hArow : A (Fin.natAdd (q + q) k) =
          fun j ↦ f (e k) (Pi.single j 1) := by
        funext j
        simp [A]
      have hbrow : b (Fin.natAdd (q + q) k) = f (e k) (e k) := by
        simp [b]
      rw [Matrix.mulVec, hArow, hbrow, dualCoordinateRow_mulVec, hk] at hrow
      exact hrow
    have hsHalfspaceInterior :
        s ∈ interior ((f st) ⁻¹' Set.Iic (f st st)) :=
      interior_mono hPSubsetHalfspace hsInterior
    have hsStrict : f st s < f st st := by
      have hOpen : IsOpenMap (f st) := (f st).isOpenMap_of_ne_zero hfNe
      have hsPreimage : s ∈ (f st) ⁻¹' interior (Set.Iic (f st st)) := by
        rw [hOpen.preimage_interior_eq_interior_preimage (f st).continuous]
        exact hsHalfspaceInterior
      simpa using hsPreimage
    have hstEq : (st : Fin q → ℝ) = s := rfl
    rw [hstEq] at hsStrict
    exact (lt_irrefl _ hsStrict)
  have hPConvex : Convex ℝ P := by
    -- Each row inequality is preserved by convex combinations.
    intro x hx y hy a₁ a₂ ha₁ ha₂ haSum row
    have hrow := add_le_add
      (mul_le_mul_of_nonneg_left (hx row) ha₁)
      (mul_le_mul_of_nonneg_left (hy row) ha₂)
    calc
      Matrix.mulVec A (a₁ • x + a₂ • y) row =
          a₁ * Matrix.mulVec A x row + a₂ * Matrix.mulVec A y row := by
            simp [Matrix.mulVec_add, Matrix.mulVec_smul]
      _ ≤ a₁ * b row + a₂ * b row := hrow
      _ = b row := by rw [← add_mul, haSum, one_mul]
  have hPEq : P = Q :=
    is_maximal_free_of.eq_of_subset hQMaximal hQSubsetP hPConvex hPFree
  -- The explicit finite separator system is therefore a presentation of `Q`.
  exact (is_polyhedron_iff.mpr ⟨(q + q) + T.card, A, b, hPEq.symm⟩)

end
