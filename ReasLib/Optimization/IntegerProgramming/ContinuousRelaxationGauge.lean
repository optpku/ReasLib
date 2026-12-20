/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Gauge
public import ReasLib.Optimization.IntegerProgramming.ContinuousInfiniteRelaxation
public import ReasLib.Optimization.IntegerProgramming.LatticeFreeGauge
public import ReasLib.Optimization.IntegerProgramming.LatticeFree.CenteredFacet
import ReasLib.Optimization.IntegerProgramming.ContinuousInfiniteRelaxation.Minimality
import ReasLib.Optimization.IntegerProgramming.LatticeFree.Maximal
import Mathlib.Algebra.Group.Action.Pointwise.Set.Basic
import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith

/-!
# Gauges for the continuous infinite relaxation

A closed convex lattice-free set containing the relaxation point `f` in its interior
provides a valid coefficient function via the gauge of its translate by `-f`.
Minimal validity is equivalent to arising this way from a maximal lattice-free set.
In dimension `q`, every minimal valid function is the pointwise maximum of at most
`2 ^ q` linear functionals.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Section 6.3.2.
-/

public section

open Set
open scoped IntegerVectorNotation Matrix Pointwise

variable {q : ℕ}

/-- If `B` is closed, convex and lattice-free and `f` lies in its interior, then the gauge of
`B - f = {r | f + r ∈ B}` is valid for the continuous infinite relaxation at `f`. -/
theorem IsValidFunctionForContinuousInfiniteRelaxation.gauge_translate
    (B : Set (Fin q → ℝ))
    (f : (Fin q → ℝ))
    (hB_closed : IsClosed B)
    (hB_convex : Convex ℝ B)
    (hB_free : is_lattice_free B)
    (hf : f ∈ interior B) :
    IsValidFunctionForContinuousInfiniteRelaxation f (gauge {r | f + r ∈ B}) := by
  let K : Set (Fin q → ℝ) := {r : (Fin q → ℝ) | f + r ∈ B}
  have hK_zero : (0 : (Fin q → ℝ)) ∈ interior K := by
    -- The translated set inherits an interior origin from `f ∈ interior B`.
    rw [memInterior_setOf_add_mem_iff B f (0 : (Fin q → ℝ))]
    simpa [K] using hf
  have hK_convex : Convex ℝ K := by
    simpa only [K, Set.preimage] using hB_convex.translate_preimage_right f
  refine ⟨?_⟩
  intro y hy
  have hz : continuous_infinite_balance f y ∈ ℤ^q :=
    hy.balance_mem_integerVectors
  have hbalance :
      continuous_infinite_balance f y - f =
        y.sum (fun r a ↦ (a : ℝ) • r) := by
    -- Expanding the feasible balance removes the shift by `f`.
    simp [continuous_infinite_balance, sub_eq_add_neg, add_assoc]
  -- Compare the gauge at the lattice balance with the gauge-sum upper bound.
  calc
    1 ≤ gauge K (continuous_infinite_balance f y - f) :=
      one_le_gauge_sub_of_integerPoint hB_convex hB_free hf hz
    _ = gauge K (y.sum (fun r a ↦ (a : ℝ) • r)) := by
      rw [hbalance]
    _ ≤ y.sum (fun r a ↦ gauge K r * (a : ℝ)) :=
      gauge_le_finsupp_sum hK_convex hK_zero y
    _ = y.sum (fun r a ↦ gauge K r * a) := by
      simp

/-- If `ψ` is the gauge of the translated set `B - f = {r | f + r ∈ B}` for a closed convex
`ℤ^q`-free set `B` with `f ∈ interior B`, then `ψ` is valid for `R_f`. -/
theorem IsValidFunctionForContinuousInfiniteRelaxation.of_eq_gauge_translate
    {B : Set (Fin q → ℝ)}
    {f : (Fin q → ℝ)}
    {ψ : (Fin q → ℝ) → ℝ}
    (hψ : ψ = gauge {r | f + r ∈ B})
    (hB_closed : IsClosed B)
    (hB_convex : Convex ℝ B)
    (hB_free : is_lattice_free B)
    (hf : f ∈ interior B) :
    IsValidFunctionForContinuousInfiniteRelaxation f ψ := by
  simpa [hψ] using
    IsValidFunctionForContinuousInfiniteRelaxation.gauge_translate B f hB_closed hB_convex hB_free hf

/-- If a convex set contains the origin in its interior and its gauge is valid for the
continuous infinite relaxation at `f`, then translation by `f` is lattice-free. -/
lemma continuousInfiniteGaugeTranslateLatticeFree
    {K : Set (Fin q → ℝ)} {f : (Fin q → ℝ)}
    (hK_convex : Convex ℝ K)
    (hK_zero : (0 : (Fin q → ℝ)) ∈ interior K)
    (hvalid : IsValidFunctionForContinuousInfiniteRelaxation f (gauge K)) :
    is_lattice_free {x : (Fin q → ℝ) | x - f ∈ K} := by
  classical
  rw [is_lattice_free_iff]
  intro z hz
  let zReal : (Fin q → ℝ) := Int.cast ∘ z
  have hzTranslated : zReal ∈ interior {x : (Fin q → ℝ) | (-f) + x ∈ K} := by
    simpa [zReal, sub_eq_add_neg, add_comm] using hz
  have hzK : zReal - f ∈ interior K := by
    have hzK' := (memInterior_setOf_add_mem_iff K (-f) zReal).1 hzTranslated
    simpa [sub_eq_add_neg, add_comm] using hzK'
  have hgauge_lt : gauge K (zReal - f) < 1 :=
    (gauge_lt_one_iff_mem_interior_of_convex_of_zero_mem_interior hK_convex hK_zero).2 hzK
  let y : (Fin q → ℝ) →₀ NNReal := Finsupp.single (zReal - f) 1
  have hy : y ∈ continuous_infinite_relaxation_feasible_set f := by
    -- The singleton assignment has shifted balance equal to the chosen integer point.
    rw [mem_continuous_infinite_relaxation_feasible_set_iff, mem_integerVectors_iff]
    refine ⟨z, ?_⟩
    ext i
    simp [continuous_infinite_balance, y, zReal]
  have hone : 1 ≤ gauge K (zReal - f) := by
    have := continuous_infinite_valid_function_one_le hvalid hy
    simpa [y] using this
  exact (not_lt_of_ge hone) hgauge_lt

/-- Translating the unit sublevel set of a minimal valid function by the relaxation center
gives a maximal lattice-free set. -/
lemma minimalUnitSublevelTranslateIsMaximalLatticeFree
    {f : (Fin q → ℝ)} {ψ : (Fin q → ℝ) → ℝ}
    (hψ : IsMinimalValidFunctionForContinuousInfiniteRelaxation f ψ) :
    is_maximal_lattice_free
      {x : (Fin q → ℝ) | x - f ∈ sublinear_unit_sublevel_set ψ} := by
  let K : Set (Fin q → ℝ) := sublinear_unit_sublevel_set ψ
  let B : Set (Fin q → ℝ) := {x : (Fin q → ℝ) | x - f ∈ K}
  have hsublinear : ψ.Sublinear := hψ.sublinear
  have hnonneg : ∀ r : (Fin q → ℝ), 0 ≤ ψ r := hψ.nonnegative
  have hK_closed : IsClosed K := isClosed_sublinear_unit_sublevel_set hsublinear
  have hK_convex : Convex ℝ K := convex_sublinear_unit_sublevel_set hsublinear
  have hK_zero : (0 : (Fin q → ℝ)) ∈ interior K :=
    zero_mem_interior_sublinear_unit_sublevel_set hsublinear
  have hB_convex : Convex ℝ B := by
    simpa only [B, Set.preimage, sub_eq_add_neg, add_comm] using
      hK_convex.translate_preimage_right (-f)
  have hB_free : is_lattice_free B := by
    apply continuousInfiniteGaugeTranslateLatticeFree hK_convex hK_zero
    have hgauge_eq : gauge K = ψ := by
      -- Identify the whole gauge function before transporting validity across the equality.
      funext r
      simpa [K] using gauge_sublinear_unit_sublevel_set_eq hsublinear hnonneg r
    rw [hgauge_eq]
    exact hψ.toIsValidFunctionForContinuousInfiniteRelaxation
  refine (is_maximal_lattice_free_iff).2 ⟨hB_convex, hB_free, ?_⟩
  intro L hBL hL_convex hL_free
  have hfB : f ∈ interior B := by
    have hfTranslated : f ∈ interior {x : (Fin q → ℝ) | (-f) + x ∈ K} := by
      apply (memInterior_setOf_add_mem_iff K (-f) f).2
      simpa using hK_zero
    simpa [B, sub_eq_add_neg, add_comm] using hfTranslated
  have hfL : f ∈ interior L := interior_mono hBL hfB
  have hLInterior : (interior L).Nonempty := ⟨f, hfL⟩
  have hclosure_free : is_lattice_free (closure L) := by
    -- A convex set with nonempty interior has the same interior as its closure.
    rw [is_lattice_free_iff]
    intro z
    rw [hL_convex.interior_closure_eq_interior_of_nonempty_interior hLInterior]
    exact (is_lattice_free_iff.mp hL_free) z
  have hfClosure : f ∈ interior (closure L) := by
    simpa [hL_convex.interior_closure_eq_interior_of_nonempty_interior hLInterior] using hfL
  have hclosure_valid :
      IsValidFunctionForContinuousInfiniteRelaxation f
        (gauge {r : (Fin q → ℝ) | f + r ∈ closure L}) :=
    IsValidFunctionForContinuousInfiniteRelaxation.gauge_translate (closure L) f isClosed_closure
      hL_convex.closure hclosure_free hfClosure
  have hK_absorbent : Absorbent ℝ K :=
    absorbent_nhds_zero (mem_interior_iff_mem_nhds.1 hK_zero)
  have hK_subset : K ⊆ {r : (Fin q → ℝ) | f + r ∈ closure L} := by
    intro r hr
    apply subset_closure
    apply hBL
    simpa [B] using hr
  have hgauge_le : ∀ r : (Fin q → ℝ), gauge {s : (Fin q → ℝ) | f + s ∈ closure L} r ≤ ψ r := by
    intro r
    calc
      gauge {s : (Fin q → ℝ) | f + s ∈ closure L} r ≤ gauge K r :=
        gauge_mono hK_absorbent hK_subset r
      _ = ψ r := gauge_sublinear_unit_sublevel_set_eq hsublinear hnonneg r
  have hgauge_eq : gauge {r : (Fin q → ℝ) | f + r ∈ closure L} = ψ :=
    hψ.eq_of_le hclosure_valid hgauge_le
  have hLB : L ⊆ B := by
    intro x hx
    have hxClosure : x - f ∈ {r : (Fin q → ℝ) | f + r ∈ closure L} := by
      simpa using subset_closure hx
    have hgauge_one : gauge {r : (Fin q → ℝ) | f + r ∈ closure L} (x - f) ≤ 1 :=
      gauge_le_one_of_mem hxClosure
    have hψ_one : ψ (x - f) ≤ 1 := by
      rwa [hgauge_eq] at hgauge_one
    exact hψ_one
  exact Set.Subset.antisymm hLB hBL

/-- A unique maximizer among finitely many linear functionals remains a maximizer after a
sufficiently small positive step along a fixed direction. -/
private lemma existsPositiveStepPreservingUniqueMaximum
    {t : ℕ} (normals : Fin t → (Fin q → ℝ)) (i : Fin t) (s r : (Fin q → ℝ))
    (hstrict : ∀ j : Fin t, j ≠ i → normals j ⬝ᵥ s < normals i ⬝ᵥ s) :
    ∃ ε : NNReal, 0 < ε ∧
      ∀ j : Fin t,
        normals j ⬝ᵥ (s - (ε : ℝ) • r) ≤
          normals i ⬝ᵥ (s - (ε : ℝ) • r) := by
  classical
  have heventually :
      ∀ᶠ a : ℝ in nhds 0, ∀ j : Fin t,
        normals j ⬝ᵥ (s - a • r) ≤ normals i ⬝ᵥ (s - a • r) := by
    apply Filter.eventually_all.2
    intro j
    by_cases hji : j = i
    · subst j
      exact Filter.Eventually.of_forall fun _ ↦ le_rfl
    · have hjContinuous : Continuous fun a : ℝ ↦ normals j ⬝ᵥ (s - a • r) := by
        fun_prop
      have hiContinuous : Continuous fun a : ℝ ↦ normals i ⬝ᵥ (s - a • r) := by
        fun_prop
      have hzero :
          normals j ⬝ᵥ (s - (0 : ℝ) • r) < normals i ⬝ᵥ (s - (0 : ℝ) • r) := by
        simpa only [zero_smul, sub_zero] using hstrict j hji
      exact
        (hjContinuous.continuousAt.eventually_lt hiContinuous.continuousAt hzero).mono
          fun _ ha ↦ ha.le
  obtain ⟨δ, hδpos, hδ⟩ := Metric.mem_nhds_iff.1 heventually
  let ε : NNReal := ⟨δ / 2, le_of_lt (half_pos hδpos)⟩
  refine ⟨ε, ?_, ?_⟩
  · -- The midpoint of the positive radius is a positive `NNReal` step.
    change 0 < δ / 2
    exact half_pos hδpos
  · intro j
    apply hδ
    rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_pos]
    · change δ / 2 < δ
      linarith
    · change 0 < δ / 2
      exact half_pos hδpos

/-- The gauge of a maximal lattice-free set translated by the negative of an interior center is
minimal valid for the continuous infinite relaxation at that center. -/
lemma gaugeTranslateIsMinimalOfMaximalLatticeFree
    {B : Set (Fin q → ℝ)} {f : (Fin q → ℝ)}
    (hB : is_maximal_lattice_free B)
    (hf : f ∈ interior B) :
    IsMinimalValidFunctionForContinuousInfiniteRelaxation f
      (gauge {r : (Fin q → ℝ) | f + r ∈ B}) := by
  classical
  have hconv : Convex ℝ B := hB.convex
  have hfree : is_lattice_free B := hB.lattice_free
  have hfull : affineSpan ℝ B = ⊤ :=
    (Convex.interior_nonempty_iff_affineSpan_eq_top hconv).1 ⟨f, hf⟩
  have hclosed : IsClosed B := maximalLatticeFree_isClosed hfull hB
  have hvalid :
      IsValidFunctionForContinuousInfiniteRelaxation f
        (gauge {r : (Fin q → ℝ) | f + r ∈ B}) :=
    IsValidFunctionForContinuousInfiniteRelaxation.gauge_translate B f hclosed hconv hfree hf
  obtain ⟨hpoly, _hfreeAgain, hfacets⟩ :=
    (maximal_lattice_free_iff_is_polyhedron_and_facets_meet_integer_lattice hfull).1 hB
  obtain ⟨t, ht, normals, hpresentation, _hunique⟩ :=
    exists_unique_centered_facet_presentation_up_to_reindexing hpoly hfree hf
  refine
    { toIsValidFunctionForContinuousInfiniteRelaxation := hvalid
      eq_of_le := ?_ }
  intro φ hφvalid hφle
  have hgaugeLe : ∀ r : (Fin q → ℝ), gauge {u : (Fin q → ℝ) | f + u ∈ B} r ≤ φ r := by
    intro r
    cases t with
    | zero => exact (ht.out rfl).elim
    | succ t =>
      rw [gaugeTranslatedCenteredPolyhedron_eq_supFacetNormals hfree hpresentation r]
      refine Finset.sup'_le Finset.univ_nonempty _ ?_
      intro i _hi
      obtain ⟨z, hz⟩ := hfacets
        (centered_facet_face f B (normals i)) (hpresentation.isFacetOf i)
      let zReal : (Fin q → ℝ) := Int.cast ∘ z
      let s : (Fin q → ℝ) := zReal - f
      have hzFace : zReal ∈ centered_facet_face f B (normals i) :=
        intrinsicInterior_subset hz
      have hiActive : normals i ⬝ᵥ s = 1 := by
        have hiCentered :=
          (mem_centered_facet_face_iff f B (normals i) zReal).1 hzFace |>.2
        simpa [s, zReal, centered_facet_functional] using hiCentered
      have hstrict :
          ∀ j : Fin t.succ, j ≠ i → normals j ⬝ᵥ s < normals i ⬝ᵥ s := by
        intro j hji
        have hjCentered : centered_facet_functional f (normals j) zReal < 1 :=
          centeredFacetIntrinsicInterior_strict hfull hpresentation i j hji hz
        have hjSlope : normals j ⬝ᵥ s < 1 := by
          simpa [s, zReal, centered_facet_functional] using hjCentered
        rwa [hiActive]
      obtain ⟨ε, hεpos, hmax⟩ :=
        existsPositiveStepPreservingUniqueMaximum normals i s r hstrict
      let w : (Fin q → ℝ) := s - (ε : ℝ) • r
      have hsupW :
          Finset.univ.sup' Finset.univ_nonempty (fun j : Fin t.succ ↦ normals j ⬝ᵥ w) =
            normals i ⬝ᵥ w := by
        apply le_antisymm
        · exact Finset.sup'_le Finset.univ_nonempty _ fun j _hj ↦ hmax j
        · exact Finset.le_sup' (fun j : Fin t.succ ↦ normals j ⬝ᵥ w) (Finset.mem_univ i)
      have hgaugeW : gauge {u : (Fin q → ℝ) | f + u ∈ B} w = normals i ⬝ᵥ w := by
        calc
          gauge {u : (Fin q → ℝ) | f + u ∈ B} w =
              Finset.univ.sup' Finset.univ_nonempty
                (fun j : Fin t.succ ↦ normals j ⬝ᵥ w) :=
            gaugeTranslatedCenteredPolyhedron_eq_supFacetNormals hfree hpresentation w
          _ = normals i ⬝ᵥ w := hsupW
      let y : (Fin q → ℝ) →₀ NNReal :=
        Finsupp.single r ε + Finsupp.single w 1
      have hy : y ∈ continuous_infinite_relaxation_feasible_set f := by
        -- The two coefficients balance at the chosen lattice point on facet `i`.
        rw [mem_continuous_infinite_relaxation_feasible_set_iff, mem_integerVectors_iff]
        refine ⟨z, ?_⟩
        ext k
        rw [continuous_infinite_balance_apply]
        dsimp [y]
        rw [Finsupp.sum_add_index]
        · simp [w, s, zReal, Pi.smul_apply, smul_eq_mul]
        · simp
        · intro u a b
          simp [NNReal.coe_add, add_mul]
      have hone : 1 ≤ y.sum (fun u a ↦ φ u * (a : ℝ)) :=
        continuous_infinite_valid_function_one_le hφvalid hy
      have hcutValue :
          y.sum (fun u a ↦ φ u * (a : ℝ)) =
            φ r * (ε : ℝ) + φ w := by
        -- Evaluate the cut only after feasibility has fixed the two-point assignment.
        dsimp [y]
        rw [Finsupp.sum_add_index]
        · simp
        · simp
        · intro u a b
          simp [NNReal.coe_add, left_distrib]
      rw [hcutValue] at hone
      have hφw : φ w ≤ normals i ⬝ᵥ w := by
        simpa [hgaugeW] using hφle w
      have hiAtW : normals i ⬝ᵥ w = 1 - (ε : ℝ) * (normals i ⬝ᵥ r) := by
        calc
          normals i ⬝ᵥ w = normals i ⬝ᵥ s - normals i ⬝ᵥ ((ε : ℝ) • r) := by
            dsimp only [w]
            rw [dotProduct_sub]
          _ = 1 - (ε : ℝ) * (normals i ⬝ᵥ r) := by
            rw [dotProduct_smul, smul_eq_mul, hiActive]
      have hφwBound : φ w ≤ 1 - (ε : ℝ) * (normals i ⬝ᵥ r) := by
        rwa [hiAtW] at hφw
      have hεReal : 0 < (ε : ℝ) := by exact_mod_cast hεpos
      nlinarith
  -- The assumed minorant and the facetwise reverse inequality give pointwise equality.
  funext r
  exact le_antisymm (hφle r) (hgaugeLe r)

/-- A function is minimal valid for the continuous infinite relaxation at `f` exactly when it
is the gauge of `B - f` for a maximal lattice-free convex set `B` containing `f` in its
interior. -/
theorem minimal_valid_function_iff_exists_maximal_integer_free_gauge
    (f : (Fin q → ℝ)) (ψ : (Fin q → ℝ) → ℝ) :
    IsMinimalValidFunctionForContinuousInfiniteRelaxation f ψ ↔
      ∃ B : Set (Fin q → ℝ), is_maximal_lattice_free B ∧ f ∈ interior B ∧
        ψ = gauge {r | f + r ∈ B} := by
  constructor
  · intro hψ
    let K : Set (Fin q → ℝ) := sublinear_unit_sublevel_set ψ
    let B : Set (Fin q → ℝ) := {x : (Fin q → ℝ) | x - f ∈ K}
    have hsublinear : ψ.Sublinear := hψ.sublinear
    have hnonneg : ∀ r : (Fin q → ℝ), 0 ≤ ψ r := hψ.nonnegative
    have hKzero : (0 : (Fin q → ℝ)) ∈ interior K :=
      zero_mem_interior_sublinear_unit_sublevel_set hsublinear
    have hBmax : is_maximal_lattice_free B := by
      -- Minimality makes the canonical translated unit sublevel set geometrically maximal.
      exact minimalUnitSublevelTranslateIsMaximalLatticeFree hψ
    have hfB : f ∈ interior B := by
      have hfTranslated : f ∈ interior {x : (Fin q → ℝ) | (-f) + x ∈ K} := by
        apply (memInterior_setOf_add_mem_iff K (-f) f).2
        simpa using hKzero
      simpa [B, sub_eq_add_neg, add_comm] using hfTranslated
    have htranslate : {r : (Fin q → ℝ) | f + r ∈ B} = K := by
      -- Translating `B = f + K` back by its center recovers the original unit sublevel set.
      ext r
      simp [B]
    have hgauge : gauge K = ψ := by
      funext r
      simpa [K] using gauge_sublinear_unit_sublevel_set_eq hsublinear hnonneg r
    refine ⟨B, hBmax, hfB, ?_⟩
    calc
      ψ = gauge K := hgauge.symm
      _ = gauge {r : (Fin q → ℝ) | f + r ∈ B} := by rw [htranslate]
  · rintro ⟨B, hB, hf, rfl⟩
    -- Facet lattice witnesses force every valid minorant to dominate the translated gauge.
    exact gaugeTranslateIsMinimalOfMaximalLatticeFree hB hf

/-- A minimal valid function for `R_f` is the gauge of `B - f` for some maximal `ℤ^q`-free
convex set `B` containing `f` in its interior. -/
theorem IsMinimalValidFunctionForContinuousInfiniteRelaxation.exists_maximal_integer_free_gauge
    {f : (Fin q → ℝ)} {ψ : (Fin q → ℝ) → ℝ}
    (hψ : IsMinimalValidFunctionForContinuousInfiniteRelaxation f ψ) :
    ∃ B : Set (Fin q → ℝ), is_maximal_lattice_free B ∧ f ∈ interior B ∧
      ψ = gauge {r | f + r ∈ B} :=
  (minimal_valid_function_iff_exists_maximal_integer_free_gauge f ψ).1 hψ

/-- Every minimal valid function for the continuous infinite relaxation at `f` in `ℝ^q`
is the pointwise maximum of at most `2 ^ q` linear functionals. -/
theorem minimalValidFunction_hasMaxLinearRepresentationOfSizeLE
    (f : Fin q → ℝ) (ψ : (Fin q → ℝ) → ℝ)
    (hψ : IsMinimalValidFunctionForContinuousInfiniteRelaxation f ψ) :
    HasMaxLinearRepresentationOfSizeLE (2 ^ q) ψ := by
  obtain ⟨B, hB, hf, hψB⟩ := hψ.exists_maximal_integer_free_gauge
  rw [hψB]
  exact hB.gauge_hasMaxLinearRepresentationOfSizeLE hf

/-- A minimal valid function for `R_f` is the gauge of the canonical pointwise translate
`(-f) +ᵥ B` of some maximal `ℤ^q`-free convex set `B` containing `f` in its interior. -/
theorem IsMinimalValidFunctionForContinuousInfiniteRelaxation.exists_maximal_integer_free_gauge_vadd
    {f : (Fin q → ℝ)} {ψ : (Fin q → ℝ) → ℝ}
    (hψ : IsMinimalValidFunctionForContinuousInfiniteRelaxation f ψ) :
    ∃ B : Set (Fin q → ℝ), is_maximal_lattice_free B ∧ f ∈ interior B ∧
      ψ = gauge ((-f) +ᵥ B) := by
  rcases hψ.exists_maximal_integer_free_gauge with ⟨B, hB, hf, hψB⟩
  refine ⟨B, hB, hf, ?_⟩
  have htranslate : (-f) +ᵥ B = {r : Fin q → ℝ | f + r ∈ B} := by
    simpa only [Set.preimage, vadd_eq_add] using (Set.preimage_vadd f B).symm
  rw [hψB, htranslate]

/-- If `ψ` is the gauge of `B - f` for some maximal `ℤ^q`-free convex set `B`, then `ψ` is a
minimal valid function for `R_f`, provided `f ∈ interior B`. -/
theorem IsMinimalValidFunctionForContinuousInfiniteRelaxation.of_exists_maximal_integer_free_gauge
    {f : (Fin q → ℝ)} {ψ : (Fin q → ℝ) → ℝ}
    (hψ : ∃ B : Set (Fin q → ℝ), is_maximal_lattice_free B ∧ f ∈ interior B ∧
      ψ = gauge {r | f + r ∈ B}) :
    IsMinimalValidFunctionForContinuousInfiniteRelaxation f ψ :=
  (minimal_valid_function_iff_exists_maximal_integer_free_gauge f ψ).2 hψ

/-- If `ψ` is the gauge of the canonical pointwise translate `(-f) +ᵥ B` of some maximal
`ℤ^q`-free convex set `B`, then `ψ` is a minimal valid function for `R_f`, provided
`f ∈ interior B`. -/
theorem IsMinimalValidFunctionForContinuousInfiniteRelaxation.of_exists_maximal_integer_free_gauge_vadd
    {f : (Fin q → ℝ)} {ψ : (Fin q → ℝ) → ℝ}
    (hψ : ∃ B : Set (Fin q → ℝ), is_maximal_lattice_free B ∧ f ∈ interior B ∧
      ψ = gauge ((-f) +ᵥ B)) :
    IsMinimalValidFunctionForContinuousInfiniteRelaxation f ψ := by
  rcases hψ with ⟨B, hB, hf, hψB⟩
  refine IsMinimalValidFunctionForContinuousInfiniteRelaxation.of_exists_maximal_integer_free_gauge ?_
  refine ⟨B, hB, hf, ?_⟩
  have htranslate : (-f) +ᵥ B = {r : Fin q → ℝ | f + r ∈ B} := by
    simpa only [Set.preimage, vadd_eq_add] using (Set.preimage_vadd f B).symm
  rw [hψB, htranslate]
