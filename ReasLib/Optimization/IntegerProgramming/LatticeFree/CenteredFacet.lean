/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.MatrixPolyhedron.CenteredFacet
public import ReasLib.Optimization.IntegerProgramming.LatticeFree
public import ReasLib.Analysis.Convex.SublinearGauge
import ReasLib.Optimization.IntegerProgramming.LatticeFree.QuotientPolyhedrality
import ReasLib.Optimization.LinearProgramming.RowRestriction
import Mathlib.Analysis.Convex.Topology

/-!
# Centered facets of lattice-free polyhedra

A lattice-free polyhedron with a chosen interior point has a normalized
facet presentation with right-hand sides equal to one after translation
to that point. The facet normals are unique up to reindexing. The gauge
of the translated polyhedron is the maximum of the normalized facet
linear forms. Lattice-freeness forces this maximum to be nonnegative
in every direction.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming* (2014), Section 6.3.2.
-/

public section

open scoped BigOperators Matrix

noncomputable section

variable {p q : ℕ}

/-- A lattice-free set with an interior point has no interior recession direction,
since a large floor-rounded translate would give an interior lattice point. -/
private lemma LatticeFree.not_latticeFree_of_memInterior_recessionConeInterior
    {K : Set (Fin p → ℝ)}
    {xbar r : Fin p → ℝ}
    (hxbar : xbar ∈ interior K)
    (hr : r ∈ interior (recessionCone ℝ K))
    (hK_lattice_free : is_lattice_free K) :
    False := by
  rw [latticeFree_recessionCone_interior_eq_empty ⟨xbar, hxbar⟩ hK_lattice_free] at hr
  exact hr

/-- The maximal centered facet slope cannot be negative for a lattice-free
polyhedron with the displayed centered presentation. -/
lemma supFacetSlopeNonnegOfLatticeFree
    {K : Set (Fin p → ℝ)}
    {xbar : Fin p → ℝ}
    {t : ℕ}
    [NeZero t]
    {normals : Fin t → Fin p → ℝ}
    (hK_lattice_free : is_lattice_free K)
    (hpresentation : IsCenteredFacetPresentation K xbar normals)
    (r : Fin p → ℝ) :
    0 ≤ Finset.univ.sup' Finset.univ_nonempty (fun i : Fin t ↦ normals i ⬝ᵥ r) := by
  -- A negative supremum would place `r` in the interior of the recession cone.
  by_contra hs_neg
  have hs_lt : Finset.univ.sup' Finset.univ_nonempty (fun i : Fin t ↦ normals i ⬝ᵥ r) < 0 :=
    lt_of_not_ge hs_neg
  have hneg : ∀ i : Fin t, normals i ⬝ᵥ r < 0 := by
    -- Every indexed slope is bounded above by the strictly negative supremum.
    intro i
    have hi_le :
        normals i ⬝ᵥ r ≤
          Finset.univ.sup' Finset.univ_nonempty (fun j : Fin t ↦ normals j ⬝ᵥ r) := by
      exact Finset.le_sup' (fun j : Fin t ↦ normals j ⬝ᵥ r) (Finset.mem_univ i)
    exact hi_le.trans_lt hs_lt
  have hrInterior :
      r ∈ interior (recessionCone ℝ K) :=
    hpresentation.mem_interior_recessionCone_of_neg hneg
  exact
    LatticeFree.not_latticeFree_of_memInterior_recessionConeInterior
      hpresentation.center_mem_interior
      hrInterior
      hK_lattice_free

/-- The pointwise maximum of a nonempty finite family of linear functionals is sublinear. -/
private lemma facetSupSublinear
    {t : ℕ} [NeZero t]
    (normals : Fin t → (Fin q → ℝ)) :
    (fun r : (Fin q → ℝ) ↦
      Finset.univ.sup' Finset.univ_nonempty (fun i : Fin t ↦ normals i ⬝ᵥ r)).Sublinear := by
  constructor
  · -- Bound every branch at a sum by the sum of the two finite maxima.
    intro x y
    refine Finset.sup'_le Finset.univ_nonempty _ ?_
    intro i _hi
    calc
      normals i ⬝ᵥ (x + y) = normals i ⬝ᵥ x + normals i ⬝ᵥ y := by
        rw [dotProduct_add]
      _ ≤
          Finset.univ.sup' Finset.univ_nonempty (fun j : Fin t ↦ normals j ⬝ᵥ x) +
            Finset.univ.sup' Finset.univ_nonempty (fun j : Fin t ↦ normals j ⬝ᵥ y) :=
        add_le_add
          (Finset.le_sup' (fun j : Fin t ↦ normals j ⬝ᵥ x) (Finset.mem_univ i))
          (Finset.le_sup' (fun j : Fin t ↦ normals j ⬝ᵥ y) (Finset.mem_univ i))
  · -- A positive scalar preserves both the maximizing order and the maximizing branch.
    intro x c hc
    apply le_antisymm
    · refine Finset.sup'_le Finset.univ_nonempty _ ?_
      intro i _hi
      calc
        normals i ⬝ᵥ (c • x) = c * (normals i ⬝ᵥ x) := by
          rw [dotProduct_smul, smul_eq_mul]
        _ ≤ c * Finset.univ.sup' Finset.univ_nonempty
              (fun j : Fin t ↦ normals j ⬝ᵥ x) := by
          exact mul_le_mul_of_nonneg_left
            (Finset.le_sup' (fun j : Fin t ↦ normals j ⬝ᵥ x) (Finset.mem_univ i)) hc.le
    · obtain ⟨i, _hi, hmax⟩ :=
        Finset.exists_mem_eq_sup' Finset.univ_nonempty
          (fun j : Fin t ↦ normals j ⬝ᵥ x)
      calc
        c * Finset.univ.sup' Finset.univ_nonempty
              (fun j : Fin t ↦ normals j ⬝ᵥ x) = c * (normals i ⬝ᵥ x) := by
          rw [hmax]
        _ = normals i ⬝ᵥ (c • x) := by
          rw [dotProduct_smul, smul_eq_mul]
        _ ≤ Finset.univ.sup' Finset.univ_nonempty
              (fun j : Fin t ↦ normals j ⬝ᵥ (c • x)) :=
          Finset.le_sup' (fun j : Fin t ↦ normals j ⬝ᵥ (c • x)) (Finset.mem_univ i)

/-- The gauge of a lattice-free centered polyhedron translated to its center is the maximum of
its normalized facet slopes. -/
lemma gaugeTranslatedCenteredPolyhedron_eq_supFacetNormals
    {B : Set (Fin q → ℝ)} {f : (Fin q → ℝ)} {t : ℕ} [NeZero t]
    {normals : Fin t → (Fin q → ℝ)}
    (hfree : is_lattice_free B)
    (hpresentation : IsCenteredFacetPresentation B f normals)
    (r : (Fin q → ℝ)) :
    gauge {x : (Fin q → ℝ) | f + x ∈ B} r =
      Finset.univ.sup' Finset.univ_nonempty (fun i : Fin t ↦ normals i ⬝ᵥ r) := by
  let g : (Fin q → ℝ) → ℝ := fun x ↦
    Finset.univ.sup' Finset.univ_nonempty (fun i : Fin t ↦ normals i ⬝ᵥ x)
  have hg : g.Sublinear := facetSupSublinear normals
  have hg_nonneg : ∀ x : (Fin q → ℝ), 0 ≤ g x := by
    -- Lattice-freeness rules out a direction on which every normalized facet slope is negative.
    intro x
    exact supFacetSlopeNonnegOfLatticeFree hfree hpresentation x
  have htranslate : {x : (Fin q → ℝ) | f + x ∈ B} = sublinear_unit_sublevel_set g := by
    -- The centered inequalities become homogeneous after translating the center to the origin.
    ext x
    rw [hpresentation.eq_centered_polyhedron_of_normals]
    simp only [centered_polyhedron_of_normals, Set.mem_setOf_eq,
      mem_sublinear_unit_sublevel_set]
    constructor
    · intro hx
      refine Finset.sup'_le Finset.univ_nonempty _ ?_
      intro i _hi
      simpa [g, centered_facet_functional, dotProduct] using hx i
    · intro hx i
      have hi : normals i ⬝ᵥ x ≤ g x :=
        Finset.le_sup' (fun j : Fin t ↦ normals j ⬝ᵥ x) (Finset.mem_univ i)
      have hgx : g x ≤ 1 := hx
      simpa [g, centered_facet_functional, dotProduct] using hi.trans hgx
  -- The gauge of the unit sublevel set recovers the nonnegative sublinear function.
  rw [htranslate]
  exact gauge_sublinear_unit_sublevel_set_eq hg hg_nonneg r

/-- Let `K ⊆ ℝ^p` be a `ℤ^p`-free polyhedron containing `xbar` in its
interior. Then `K` admits a normalized centered facet presentation
`K = {x | ∑ h, d_h^i * (x_h - xbar_h) ≤ 1 for all i}`, and this presentation is unique up to a
reindexing of the facet normals. -/
theorem exists_unique_centered_facet_presentation_up_to_reindexing
    {K : Set (Fin p → ℝ)}
    {xbar : Fin p → ℝ}
    (hK_polyhedron : is_polyhedron K)
    (hK_lattice_free : is_lattice_free K)
    (hxbar_mem : xbar ∈ interior K) :
    ∃ t : ℕ, ∃ _ : NeZero t, ∃ normals : Fin t → Fin p → ℝ,
      IsCenteredFacetPresentation K xbar normals ∧
        ∀ t' : ℕ, ∀ _ : NeZero t', ∀ normals' : Fin t' → Fin p → ℝ,
          IsCenteredFacetPresentation K xbar normals' →
            ∃ e : Fin t ≃ Fin t', ∀ i : Fin t, normals' (e i) = normals i := by
  -- Normalize the remaining irredundant rows before comparing their normals.
  have hfull : affineSpan ℝ K = ⊤ := by
    exact
      (Convex.interior_nonempty_iff_affineSpan_eq_top (hK_polyhedron.convex)).1
        ⟨xbar, hxbar_mem⟩
  rcases hK_polyhedron with ⟨m, A, b, rfl⟩
  have hpoly_nonempty : (primal_feasible_region A b).Nonempty := ⟨xbar, interior_subset hxbar_mem⟩
  rcases
      exists_irredundant_presentation_of_nonempty_polyhedron (A := A) (b := b) hpoly_nonempty with
    ⟨m', A', b', hrepr, hminimal⟩
  have hxbar_repr : xbar ∈ interior (primal_feasible_region A' b') := by
    rw [hrepr]
    exact hxbar_mem
  rcases MatrixPolyhedron.exists_centeredFacetPresentation_of_irredundant hxbar_repr hminimal with
    ⟨t, normals, hpresentation_repr⟩
  have hpresentation : IsCenteredFacetPresentation (primal_feasible_region A b) xbar normals := by
    simpa [hrepr] using hpresentation_repr
  have ht_ne : t ≠ 0 := by
    intro ht
    have hzero_int : (0 : Fin p → ℝ) ∈ integerVectors p := by
      exact (mem_integerVectors_iff).2 ⟨0, by ext i; simp⟩
    have hzero_mem : (0 : Fin p → ℝ) ∈ interior (primal_feasible_region A b) := by
      have hPolyEq :
          primal_feasible_region A b = centered_polyhedron_of_normals xbar normals :=
        hpresentation.eq_centered_polyhedron_of_normals
      have hUniv : centered_polyhedron_of_normals xbar normals = Set.univ := by
        subst ht
        ext x
        simp [centered_polyhedron_of_normals]
      simp [hPolyEq, hUniv]
    exact hK_lattice_free.not_mem_interior hzero_int hzero_mem
  let ht : NeZero t := ⟨ht_ne⟩
  refine ⟨t, ht, normals, hpresentation, ?_⟩
  intro t' ht' normals' hpresentation'
  exact IsCenteredFacetPresentation.exists_equiv_eq (_ht := ht) (_ht' := ht')
    hfull hpresentation hpresentation'
