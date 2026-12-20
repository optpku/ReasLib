/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.IntegerProgramming.LatticeFree.RecessionEnlargement

public import ReasLib.Analysis.Convex.MatrixPolyhedron.FacetInterior
public import ReasLib.Optimization.IntegerProgramming.IntegerVectorParity
public import ReasLib.Optimization.LinearProgramming.StrictFeasibility

/-!
# Maximal lattice-free sets

A full-dimensional maximal lattice-free set is a polyhedron, and its
recession cone equals its lineality space. Among full-dimensional
lattice-free sets, maximality is characterized by being a polyhedron
with an integer point in the relative interior of every facet.

The integer points chosen on distinct facets have distinct coordinatewise
parity classes. Otherwise their midpoint would be an interior integer
point. This bounds the number of facets in dimension `p` by `2^p`.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming* (2014), Section 6.2.2.
-/

public section

open Set MeasureTheory
open scoped IntegerVectorNotation Matrix Pointwise

noncomputable section

variable {p : ℕ}

/-- once a facet-defining inequality is crossed by a point of a convex
enlargement, any integer point in the intrinsic interior of that facet becomes an ambient interior
point of the enlargement. -/
private lemma crossedFacetIntegerPoint_mem_interior_of_enlargement
    {K L : Set (Fin p → ℝ)}
    {c : Fin p → ℝ}
    {δ : ℝ}
    {z : Fin p → ℤ}
    (hKconv : Convex ℝ K)
    (hfull : affineSpan ℝ K = ⊤)
    (hKL : K ⊆ L)
    (hLconv : Convex ℝ L)
    (hvalid : is_valid_inequality K c δ)
    (hfacet : IsFacetOf K (face_set K c δ))
    (hzFace : (Int.cast ∘ z) ∈ intrinsicInterior ℝ (face_set K c δ))
    (hyCross : ∃ y ∈ L, δ < c ⬝ᵥ y) :
    (Int.cast ∘ z) ∈ interior L := by
  -- Route correction: codimension one identifies the facet direction with the kernel of its
  -- supporting functional.  This lets us extrapolate within the facet and combine with one
  -- transverse interior point of `L`.
  let zReal : Fin p → ℝ := Int.cast ∘ z
  have hKInterior : (interior K).Nonempty :=
    (Convex.interior_nonempty_iff_affineSpan_eq_top hKconv).2 hfull
  rcases hKInterior with ⟨x₀, hx₀Interior⟩
  rcases hyCross with ⟨y, hyL, hyCross⟩
  have hcNe : c ≠ 0 := by
    intro hc
    have hx₀Le : c ⬝ᵥ x₀ ≤ δ := (is_valid_inequality_iff.mp hvalid) (interior_subset hx₀Interior)
    simp [hc] at hx₀Le hyCross
    linarith
  have hx₀Strict : c ⬝ᵥ x₀ < δ :=
    dotProduct_lt_of_memInterior_of_validInequality hcNe hvalid hx₀Interior
  let t : ℝ := (δ - c ⬝ᵥ x₀) / (c ⬝ᵥ y - c ⬝ᵥ x₀)
  have hdenomPos : 0 < c ⬝ᵥ y - c ⬝ᵥ x₀ := by linarith
  have htPos : 0 < t := by
    dsimp [t]
    exact div_pos (sub_pos.mpr hx₀Strict) hdenomPos
  have htLtOne : t < 1 := by
    rw [div_lt_one hdenomPos]
    linarith
  have htMul : t * (c ⬝ᵥ y - c ⬝ᵥ x₀) = δ - c ⬝ᵥ x₀ := by
    dsimp [t]
    exact div_mul_cancel₀ _ hdenomPos.ne'
  let xH : Fin p → ℝ := (1 - t) • x₀ + t • y
  have hxHEq : c ⬝ᵥ xH = δ := by
    dsimp [xH]
    rw [dotProduct_add, dotProduct_smul, dotProduct_smul]
    simp only [smul_eq_mul]
    nlinarith [htMul]
  have hxHInterior : xH ∈ interior L := by
    -- The hyperplane point lies on the open segment from an interior point of `K` to the
    -- crossing point in `L`.
    exact hLconv.combo_interior_self_mem_interior (interior_mono hKL hx₀Interior) hyL
      (sub_pos.mpr htLtOne) htPos.le (sub_add_cancel 1 t)
  have hzFaceMem : zReal ∈ face_set K c δ := intrinsicInterior_subset hzFace
  have hzEq : c ⬝ᵥ zReal = δ := (mem_face_set_iff.mp hzFaceMem).2
  have hdirLe :
      (affineSpan ℝ (face_set K c δ)).direction ≤
        LinearMap.ker (dotProductStrongDual c).toLinearMap :=
    MatrixPolyhedron.faceSet_direction_le_dotProduct_ker hzFaceMem
  have hfaceCodim :
      Module.finrank ℝ (affineSpan ℝ (face_set K c δ)).direction + 1 = p := by
    have hambient : Module.finrank ℝ (affineSpan ℝ K).direction = p := by
      rw [hfull, AffineSubspace.direction_top, finrank_top,
        Module.finrank_fintype_fun_eq_card]
      simp
    simpa [hambient] using (isFacetOf_iff.mp hfacet).2.2
  have hkernelCodim :
      Module.finrank ℝ (LinearMap.ker (dotProductStrongDual c).toLinearMap) + 1 = p :=
    MatrixPolyhedron.finrank_ker_dotProductStrongDual_add_one_eq hcNe
  have hdirEq :
      (affineSpan ℝ (face_set K c δ)).direction =
        LinearMap.ker (dotProductStrongDual c).toLinearMap := by
    apply Submodule.eq_of_le_of_finrank_eq hdirLe
    omega
  have hzAff : zReal ∈ affineSpan ℝ (face_set K c δ) :=
    subset_affineSpan ℝ _ hzFaceMem
  have hxHAff : xH ∈ affineSpan ℝ (face_set K c δ) := by
    rw [← AffineSubspace.vsub_right_mem_direction_iff_mem hzAff]
    rw [hdirEq, LinearMap.mem_ker]
    simp [dotProductStrongDual_apply, vsub_eq_sub, hxHEq, hzEq]
  rcases mem_intrinsicInterior.mp hzFace with ⟨zAff, hzAffInterior, hzAffEq⟩
  -- Local instance justification (proof-local temporary data): The integer contact point zAff witnesses nonemptiness of the span of this equality face.
  letI : Nonempty ↥(affineSpan ℝ (face_set K c δ)) := ⟨zAff⟩
  let xHAff : affineSpan ℝ (face_set K c δ) := ⟨xH, hxHAff⟩
  have hextrapolate :
      ∀ᶠ a in nhdsWithin (1 : ℝ) (Ioi (1 : ℝ)),
        AffineMap.homothety xHAff a zAff ∈
          ((↑) ⁻¹' face_set K c δ : Set (affineSpan ℝ (face_set K c δ))) := by
    exact
      (eventually_homothety_mem_of_mem_interior ℝ xHAff hzAffInterior).filter_mono
        nhdsWithin_le_nhds
  rcases (hextrapolate.and self_mem_nhdsWithin).exists with ⟨a, haFace, haOne⟩
  have haPos : 0 < a := lt_trans zero_lt_one (by simpa using haOne)
  have haGtOne : 1 < a := by simpa using haOne
  let z' : Fin p → ℝ := AffineMap.homothety xH a zReal
  have hz'Face : z' ∈ face_set K c δ := by
    have hcoe :
        ((AffineMap.homothety xHAff a zAff : affineSpan ℝ (face_set K c δ)) :
            Fin p → ℝ) = z' := by
      ext i
      simp [xHAff, z', zReal, hzAffEq, AffineMap.homothety_eq_lineMap,
        AffineMap.lineMap_apply]
    rw [← hcoe]
    exact haFace
  let α : ℝ := (a - 1) / a
  let β : ℝ := 1 / a
  have hαPos : 0 < α := by
    dsimp [α]
    positivity
  have hβNonneg : 0 ≤ β := by
    dsimp [β]
    positivity
  have hsum : α + β = 1 := by
    dsimp [α, β]
    field_simp [haPos.ne']
    ring
  have hcombo : α • xH + β • z' ∈ interior L :=
    hLconv.combo_interior_self_mem_interior hxHInterior (hKL (mem_face_set_iff.mp hz'Face).1)
      hαPos hβNonneg hsum
  have hcomboEq : α • xH + β • z' = zReal := by
    ext i
    dsimp [α, β, z']
    simp [AffineMap.homothety_eq_lineMap, AffineMap.lineMap_apply]
    field_simp [haPos.ne']
    ring
  rwa [hcomboEq] at hcombo

/-- a polyhedral lattice-free set whose every facet contains an integer
point in its relative interior is already maximal lattice-free. -/
private lemma maximalLatticeFree_of_polyhedralFacetWitnesses
    {K : Set (Fin p → ℝ)}
    (hfull : affineSpan ℝ K = ⊤)
    (hpoly : is_polyhedron K)
    (hfree : is_lattice_free K)
    (hfacets :
      ∀ F : Set (Fin p → ℝ), IsFacetOf K F →
        ∃ z : Fin p → ℤ, (Int.cast ∘ z) ∈ intrinsicInterior ℝ F) :
    is_maximal_lattice_free K := by
  -- Route correction: maximality should come from a crossed-facet contradiction for strict convex
  -- enlargement.  Work in an irredundant presentation so an outside point crosses a genuine
  -- facet row, then move a little inward from its integer contact.
  classical
  have hKconv : Convex ℝ K := by
    -- A matrix presentation realizes `K` as an intersection of convex row halfspaces.
    rcases hpoly with ⟨m, A, b, rfl⟩
    intro x hx y hy a₁ a₂ ha₁ ha₂ ha_sum i
    have hx_i : Matrix.mulVec A x i ≤ b i := hx i
    have hy_i : Matrix.mulVec A y i ≤ b i := hy i
    have hle :
        a₁ * Matrix.mulVec A x i + a₂ * Matrix.mulVec A y i ≤ a₁ * b i + a₂ * b i :=
      add_le_add
        (mul_le_mul_of_nonneg_left hx_i ha₁)
        (mul_le_mul_of_nonneg_left hy_i ha₂)
    calc
      Matrix.mulVec A (a₁ • x + a₂ • y) i
          = a₁ * Matrix.mulVec A x i + a₂ * Matrix.mulVec A y i := by
              simp [Matrix.mulVec_add, Matrix.mulVec_smul]
      _ ≤ a₁ * b i + a₂ * b i := hle
      _ = b i := by rw [← add_mul, ha_sum, one_mul]
  have _hinterior : (interior K).Nonempty := by
    -- Full dimensionality supplies the interior start point for the first-exit argument.
    exact (Convex.interior_nonempty_iff_affineSpan_eq_top hKconv).2 hfull
  refine ⟨?_, ?_, ?_⟩
  · -- The target already assumes polyhedrality, so convexity comes for free.
    exact hKconv
  · -- Lattice-freeness is one of the target hypotheses.
    exact hfree
  · intro L hKL hLconv hLfree
    apply Set.Subset.antisymm
    · intro y hyL
      by_contra hyK
      rcases hpoly with ⟨m, A, b, hKrepr⟩
      obtain ⟨A', b', hsystem, hminimal⟩ :=
        exists_equivalent_row_irredundant_representation A b
      have hrepr : K = primal_feasible_region A' b' := hKrepr.trans hsystem.symm
      have hPconv : Convex ℝ (primal_feasible_region A' b') := by
        -- Convexity is checked row by row in the chosen irredundant presentation.
        intro u hu v hv a₁ a₂ ha₁ ha₂ ha_sum j
        have huj : Matrix.mulVec A' u j ≤ b' j := hu j
        have hvj : Matrix.mulVec A' v j ≤ b' j := hv j
        have hle :
            a₁ * Matrix.mulVec A' u j + a₂ * Matrix.mulVec A' v j ≤
              a₁ * b' j + a₂ * b' j :=
          add_le_add
            (mul_le_mul_of_nonneg_left huj ha₁)
            (mul_le_mul_of_nonneg_left hvj ha₂)
        calc
          Matrix.mulVec A' (a₁ • u + a₂ • v) j =
              a₁ * Matrix.mulVec A' u j + a₂ * Matrix.mulVec A' v j := by
                simp [Matrix.mulVec_add, Matrix.mulVec_smul]
          _ ≤ a₁ * b' j + a₂ * b' j := hle
          _ = b' j := by rw [← add_mul, ha_sum, one_mul]
      have hPfull : affineSpan ℝ (primal_feasible_region A' b') = ⊤ := by
        rwa [← hrepr]
      have hPinterior : (interior (primal_feasible_region A' b')).Nonempty :=
        (Convex.interior_nonempty_iff_affineSpan_eq_top hPconv).2 hPfull
      have hPnonempty : (primal_feasible_region A' b').Nonempty :=
        hPinterior.mono interior_subset
      have himplicit_univ :
          ({u : Fin p → ℝ |
              Matrix.mulVec (implicit_equality_matrix A' b') u =
                implicit_equality_rhs A' b'} : Set (Fin p → ℝ)) = Set.univ := by
        rw [← LinearProgramming.affineSpan_primal_eq_implicit_eq_set A' b']
        simpa [hPfull]
      have hP_eq_remaining :
          primal_feasible_region A' b' =
            {u : Fin p → ℝ |
              Matrix.mulVec (remaining_inequality_matrix A' b') u ≤
                remaining_inequality_rhs A' b'} := by
        ext u
        rw [primal_feasible_region_eq_implicit_eq_and_remaining_subsystems]
        constructor
        · intro hu
          exact hu.2
        · intro hu
          refine ⟨?_, hu⟩
          have huImplicit :
              u ∈ ({v : Fin p → ℝ |
                Matrix.mulVec (implicit_equality_matrix A' b') v =
                  implicit_equality_rhs A' b'} : Set (Fin p → ℝ)) := by
            rw [himplicit_univ]
            exact Set.mem_univ u
          exact huImplicit
      have hy_not_P : y ∉ primal_feasible_region A' b' := by
        rwa [← hrepr]
      have hy_not_remaining :
          ¬ Matrix.mulVec (remaining_inequality_matrix A' b') y ≤
            remaining_inequality_rhs A' b' := by
        intro hyRemaining
        apply hy_not_P
        rw [hP_eq_remaining]
        exact hyRemaining
      have hy_crosses_row :
          ∃ i : {i // i ∈ remaining_inequality_indices A' b'},
            remaining_inequality_rhs A' b' i <
              Matrix.mulVec (remaining_inequality_matrix A' b') y i := by
        simpa only [Pi.le_def, not_forall, not_le] using hy_not_remaining
      rcases hy_crosses_row with ⟨i, hyi_cross⟩
      let Fi : Set (Fin p → ℝ) :=
        active_constraint_face A' b' ({i.1} : Set (Fin m))
      have hFi_facet : is_facet (primal_feasible_region A' b') Fi := by
        -- Minimality identifies every remaining row with a genuine facet.
        change Fi ∈ {F | is_facet (primal_feasible_region A' b') F}
        rw [facets_eq_range_singleton_face_of_minimal_rep
          A' b' hPnonempty hminimal]
        exact ⟨i, rfl⟩
      have hFi_exposed : IsExposed ℝ (primal_feasible_region A' b') Fi := by
        exact active_constraint_face_isExposed A' b' ({i.1} : Set (Fin m))
      have hFi_data :=
        (is_facet_iff_nonempty_finrank_direction_affineSpan_add_one_eq
          A' b' hPnonempty Fi hFi_exposed).1 hFi_facet
      have hFi_isFacetOf_P : IsFacetOf (primal_feasible_region A' b') Fi := by
        exact (isFacetOf_iff).2 ⟨hFi_data.1, hFi_exposed, hFi_data.2⟩
      have hFi_isFacetOf_K : IsFacetOf K Fi := by
        simpa [hrepr] using hFi_isFacetOf_P
      have hvalidK : is_valid_inequality K (A' i.1) (b' i.1) := by
        -- The crossed row is valid on the chosen presentation of `K`.
        rw [is_valid_inequality_iff]
        intro u huK
        have huP : u ∈ primal_feasible_region A' b' := by
          rwa [← hrepr]
        simpa [Matrix.mulVec] using huP i.1
      have hfaceEq : face_set K (A' i.1) (b' i.1) = Fi := by
        -- A singleton active-constraint face is exactly the equality face of its row.
        calc
          face_set K (A' i.1) (b' i.1) =
              face_set (primal_feasible_region A' b') (A' i.1) (b' i.1) := by rw [← hrepr]
          _ = Fi := by
            exact (active_constraint_face_singleton_eq A' b' i.1).symm
      have hfacetK : IsFacetOf K (face_set K (A' i.1) (b' i.1)) := by
        simpa [hfaceEq] using hFi_isFacetOf_K
      rcases hfacets (face_set K (A' i.1) (b' i.1)) hfacetK with ⟨z, hzFaceEq⟩
      have hyCross : b' i.1 < A' i.1 ⬝ᵥ y := by
        simpa [remaining_inequality_rhs_apply, remaining_inequality_mulVec_apply,
          Matrix.mulVec] using hyi_cross
      have hzInteriorL : (Int.cast ∘ z) ∈ interior L :=
        crossedFacetIntegerPoint_mem_interior_of_enlargement hKconv hfull hKL hLconv
          hvalidK hfacetK hzFaceEq ⟨y, hyL, hyCross⟩
      have hzInteger : (Int.cast ∘ z) ∈ (ℤ^p : Set (Fin p → ℝ)) :=
        (mem_integerVectors_iff).2 ⟨z, rfl⟩
      exact (is_lattice_free.not_mem_interior hLfree hzInteger) hzInteriorL
    · exact hKL

/-- a full-dimensional maximal lattice-free set has recession cone equal
to its lineality space. -/
lemma recessionCone_eq_linealitySpace_of_is_maximal_lattice_free
    {K : Set (Fin p → ℝ)}
    (hfull : affineSpan ℝ K = ⊤)
    (hK : is_maximal_lattice_free K) :
    recessionCone ℝ K = linealitySpace ℝ K := by
  -- Route correction: isolate the hard contradiction in one helper so theorem (1) can reuse the
  -- recession-equals-lineality result without duplicating the escape-ray geometry.
  ext r
  constructor
  · intro hr
    -- A non-lineality recession direction would create a strict lattice-free enlargement.
    by_contra hnot
    have hconv : Convex ℝ K := is_maximal_lattice_free.convex hK
    have hclosed : IsClosed K := maximalLatticeFree_isClosed hfull hK
    have hinteriorBack :
        ∃ x ∈ interior K, ∃ t : ℝ, 0 < t ∧ x - t • r ∉ K :=
      existsInteriorBackwardEscape hfull hK hr hnot
    rcases hinteriorBack with ⟨x, hx, t, ht, hout⟩
    have hfirstExit :
        ∃ τ ∈ Ioo (0 : ℝ) t, x - τ • r ∈ frontier K ∧
          (∀ s ∈ Icc (0 : ℝ) τ, x - s • r ∈ K) ∧
          (∀ s ∈ Ioc τ t, x - s • r ∉ K) :=
      backwardRayFirstExit hconv hclosed hx ht hout
    rcases hfirstExit with ⟨τ, hτ, hfrontier, hinside, houtside⟩
    have hstrict :
        ∃ L : Set (Fin p → ℝ), K ⊂ L ∧ Convex ℝ L ∧ is_lattice_free L :=
      firstExitCapNeighborhood_or_strictEnlargement hfull
        (is_maximal_lattice_free.lattice_free hK) hconv hclosed hr hτ hfrontier hinside houtside hnot
    rcases hstrict with ⟨L, hKL, hLconv, hLfree⟩
    have hLK : L ⊆ K := by
      -- Maximality collapses any convex lattice-free strict enlargement back to `K`.
      have hEq : L = K := is_maximal_lattice_free.eq_of_subset hK hKL.1 hLconv hLfree
      simp [hEq]
    exact hKL.2 hLK
  · intro hr
    -- The reverse inclusion is the direct lineality-to-recession implication.
    exact mem_recessionCone_of_mem_linealitySpace hr

/-- A full-dimensional set in `ℝ^p` is maximal lattice-free if and only if it is a polyhedron,
its interior contains no point of the embedded lattice `ℤ^p`, and each facet contains an
integer point in its relative interior. -/
theorem maximal_lattice_free_iff_is_polyhedron_and_facets_meet_integer_lattice
    {K : Set (Fin p → ℝ)}
    (hfull : affineSpan ℝ K = ⊤) :
    is_maximal_lattice_free K ↔
      is_polyhedron K ∧
        is_lattice_free K ∧
          ∀ F : Set (Fin p → ℝ), IsFacetOf K F →
            ∃ z : Fin p → ℤ, (Int.cast ∘ z) ∈ intrinsicInterior ℝ F := by
  constructor
  · intro hK
    -- First collapse the unbounded directions to lineality, then defer the bounded quotient
    -- argument to a dedicated helper.
    have hrec : recessionCone ℝ K = linealitySpace ℝ K :=
      recessionCone_eq_linealitySpace_of_is_maximal_lattice_free hfull hK
    have hforward :
        is_polyhedron K ∧
          ∀ F : Set (Fin p → ℝ), IsFacetOf K F →
            ∃ z : Fin p → ℤ, (Int.cast ∘ z) ∈ intrinsicInterior ℝ F :=
      maximalLatticeFree_polyhedralFacets_of_recessionEqLineality hfull hK hrec
    rcases hforward with ⟨hpoly, hfacets⟩
    exact ⟨hpoly, ⟨is_maximal_lattice_free.lattice_free hK, hfacets⟩⟩
  · rintro ⟨hpoly, hfree, hfacets⟩
    -- Route correction: maximality is delegated to the crossed-facet contradiction helper.
    exact maximalLatticeFree_of_polyhedralFacetWitnesses hfull hpoly hfree hfacets

/-- For a full-dimensional convex lattice-free polyhedron with a specified integer witness
in the intrinsic interior of each facet, the coordinatewise parity of the witness determines
the facet uniquely. -/
lemma facetParityClass_injective
    {K : Set (Fin p → ℝ)}
    (hpoly : is_polyhedron K)
    (hconv : Convex ℝ K)
    (hfull : affineSpan ℝ K = ⊤)
    (hfree : is_lattice_free K)
    (w :
      {F : Set (Fin p → ℝ) // IsFacetOf K F} →
        Fin p → ℤ)
    (hw :
      ∀ F : {F : Set (Fin p → ℝ) // IsFacetOf K F},
        (Int.cast ∘ w F) ∈ intrinsicInterior ℝ F.1) :
    Function.Injective (fun F : {F : Set (Fin p → ℝ) // IsFacetOf K F} ↦
      fun i : Fin p ↦ (w F i : ZMod 2)) := by
  intro F G hFG
  by_contra hne
  have hmidInt :
      midpoint ℝ (Int.cast ∘ w F) (Int.cast ∘ w G) ∈ (ℤ^p : Set (Fin p → ℝ)) := by
    exact sameParity_midpoint_memIntegerLattice (z := w F) (z' := w G) (fun i ↦ congrFun hFG i)
  have hmidInterior :
      midpoint ℝ (Int.cast ∘ w F) (Int.cast ∘ w G) ∈ interior K := by
    -- Distinct facet-relative-interior witnesses have an interior midpoint.
    exact midpoint_memInterior_of_distinctFacetInteriorPoints
      hpoly hconv hfull F.2 G.2 (by
        intro hEq
        apply hne
        exact Subtype.ext hEq)
      (hw F) (hw G)
  exact (is_lattice_free.not_mem_interior hfree hmidInt) hmidInterior

/-- A full-dimensional maximal lattice-free convex set in `ℝ^p` has at most `2^p` facets,
in extended cardinality. -/
theorem maximal_lattice_free_facets_encard_le_two_pow
    {K : Set (Fin p → ℝ)}
    (hfull : affineSpan ℝ K = ⊤)
    (hK : is_maximal_lattice_free K) :
    {F : Set (Fin p → ℝ) | IsFacetOf K F}.encard ≤ (2 ^ p : ℕ∞) := by
  classical
  -- Maximality supplies a polyhedral presentation and an integer relative-interior witness
  -- on every facet.
  rcases
      (maximal_lattice_free_iff_is_polyhedron_and_facets_meet_integer_lattice hfull).mp hK with
    ⟨hpoly, hfree, hfacets⟩
  let w : {F : Set (Fin p → ℝ) // IsFacetOf K F} → Fin p → ℤ :=
    fun F ↦ Classical.choose (hfacets F.1 F.2)
  have hw :
      ∀ F : {F : Set (Fin p → ℝ) // IsFacetOf K F},
        (Int.cast ∘ w F) ∈ intrinsicInterior ℝ F.1 := by
    intro F
    exact Classical.choose_spec (hfacets F.1 F.2)
  have hparityInj :
      Function.Injective (fun F : {F : Set (Fin p → ℝ) // IsFacetOf K F} ↦
        fun i : Fin p ↦ (w F i : ZMod 2)) :=
    facetParityClass_injective hpoly (is_maximal_lattice_free.convex hK) hfull hfree w hw
  let parityEmbeddingBase :
      {F : Set (Fin p → ℝ) // IsFacetOf K F} ↪ (Fin p → ZMod 2) :=
    ⟨fun F ↦ fun i : Fin p ↦ (w F i : ZMod 2), hparityInj⟩
  let parityEmbedding :
      {F : Set (Fin p → ℝ) // IsFacetOf K F} ↪
        (Set.univ : Set (Fin p → ZMod 2)) :=
    parityEmbeddingBase.codRestrict Set.univ (fun _ ↦ by
      simp)
  -- Injecting the facet subtype into `Fin p → ZMod 2` gives the cardinal bound.
  calc
    {F : Set (Fin p → ℝ) | IsFacetOf K F}.encard
        ≤ (Set.univ : Set (Fin p → ZMod 2)).encard := by
          simpa using!
            (Function.Embedding.encard_le parityEmbedding)
    _ = (2 ^ p : ℕ∞) := by
      rw [Set.encard_univ]
      simp [ZMod.card]

/-- A full-dimensional maximal lattice-free convex set has only finitely many facets. -/
theorem maximal_lattice_free_facets_finite
    {K : Set (Fin p → ℝ)}
    (hfull : affineSpan ℝ K = ⊤)
    (hK : is_maximal_lattice_free K) :
    {F : Set (Fin p → ℝ) | IsFacetOf K F}.Finite :=
  Set.finite_of_encard_le_coe (maximal_lattice_free_facets_encard_le_two_pow hfull hK)

/-- The natural cardinality of the facets of a full-dimensional maximal lattice-free convex
set in `ℝ^p` is at most `2^p`. -/
theorem maximal_lattice_free_facets_ncard_le_two_pow
    {K : Set (Fin p → ℝ)}
    (hfull : affineSpan ℝ K = ⊤)
    (hK : is_maximal_lattice_free K) :
    {F : Set (Fin p → ℝ) | IsFacetOf K F}.ncard ≤ 2 ^ p :=
  (Set.encard_le_coe_iff_finite_ncard_le.mp
    (maximal_lattice_free_facets_encard_le_two_pow hfull hK)).2

end
