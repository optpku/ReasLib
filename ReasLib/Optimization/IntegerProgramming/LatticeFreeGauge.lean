/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Convex.Gauge
public import ReasLib.Optimization.IntegerProgramming.LatticeFree
import ReasLib.Optimization.IntegerProgramming.LatticeFree.CenteredFacet
import ReasLib.Optimization.IntegerProgramming.LatticeFree.Maximal
public import ReasLib.Optimization.MaxLinearRepresentation
public import ReasLib.Topology.Algebra.Translation
import Mathlib.Analysis.Convex.Topology

/-!
# Gauges of lattice-free convex sets

Translate a convex lattice-free set by the negative of an interior point
`f`. The resulting gauge has value at least one at every displacement
`z - f` to an integer point `z`. For a maximal lattice-free set in
dimension `q`, the gauge is the pointwise maximum of at most `2 ^ q`
linear functionals obtained from a normalized facet presentation.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Section 6.3.2.
-/

public section

open scoped IntegerVectorNotation

variable {q : ℕ}

/-- If `B` is convex and lattice-free and `f` lies in its interior, then the gauge of
`B - f = {r | f + r ∈ B}` at `z - f` is at least `1` for every embedded integer point `z`. -/
lemma one_le_gauge_sub_of_integerPoint
    {B : Set (Fin q → ℝ)}
    {f z : (Fin q → ℝ)}
    (hB_convex : Convex ℝ B)
    (hB_free : is_lattice_free B)
    (hf : f ∈ interior B)
    (hz : z ∈ ℤ^q) :
    1 ≤ gauge {r : (Fin q → ℝ) | f + r ∈ B} (z - f) := by
  let K : Set (Fin q → ℝ) := {r : (Fin q → ℝ) | f + r ∈ B}
  have hK_zero : (0 : (Fin q → ℝ)) ∈ interior K := by
    -- The translate `B - f` contains the origin in its interior because `f ∈ interior B`.
    rw [memInterior_setOf_add_mem_iff B f (0 : (Fin q → ℝ))]
    simpa using hf
  have hK_convex : Convex ℝ K := by
    simpa only [K, Set.preimage] using hB_convex.translate_preimage_right f
  have hK_nhds : K ∈ nhds (0 : (Fin q → ℝ)) :=
    mem_interior_iff_mem_nhds.1 hK_zero
  have hnot_lt : ¬ gauge K (z - f) < 1 := by
    intro hlt
    have hz_sub_int : z - f ∈ interior K :=
      (gauge_lt_one_iff_mem_interior hK_convex hK_nhds).1 hlt
    have hz_int : z ∈ interior B := by
      simpa using (memInterior_setOf_add_mem_iff B f (z - f)).1 hz_sub_int
    exact (is_lattice_free.not_mem_interior hB_free hz) hz_int
  -- The strict-gauge contradiction yields the desired lower bound.
  exact not_lt.mp hnot_lt

/-- If `f` lies in the interior of a maximal lattice-free set `B` in `ℝ^q`, the gauge of
`B - f = {r | f + r ∈ B}` is the pointwise maximum of at most `2 ^ q` linear functionals. -/
theorem is_maximal_lattice_free.gauge_hasMaxLinearRepresentationOfSizeLE
    {B : Set (Fin q → ℝ)} {f : Fin q → ℝ}
    (hB : is_maximal_lattice_free B)
    (hf : f ∈ interior B) :
    HasMaxLinearRepresentationOfSizeLE (2 ^ q) (gauge {r : Fin q → ℝ | f + r ∈ B}) := by
  -- The interior point makes `B` full-dimensional, so the polyhedral facet API applies.
  have hfull : affineSpan ℝ B = ⊤ :=
    (Convex.interior_nonempty_iff_affineSpan_eq_top hB.convex).1 ⟨f, hf⟩
  obtain ⟨hpoly, _hfree, _hfacets⟩ :=
    (maximal_lattice_free_iff_is_polyhedron_and_facets_meet_integer_lattice hfull).1 hB
  obtain ⟨t, ht, normals, hpresentation, _hunique⟩ :=
    exists_unique_centered_facet_presentation_up_to_reindexing hpoly hB.lattice_free hf
  have htBound : t ≤ 2 ^ q := by
    calc
      t = {F : Set (Fin q → ℝ) | IsFacetOf B F}.ncard := hpresentation.indexCard_eq_facetsNcard
      _ ≤ 2 ^ q := maximal_lattice_free_facets_ncard_le_two_pow hfull hB
  cases t with
  | zero => exact (ht.out rfl).elim
  | succ t =>
    refine HasMaxLinearRepresentationOfSizeLE.of_isMaxLinearRepresentation
      (normals := normals) htBound (isMaxLinearRepresentation_iff.mpr ?_)
    intro r
    exact gaugeTranslatedCenteredPolyhedron_eq_supFacetNormals hB.lattice_free hpresentation r
