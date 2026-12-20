/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.LocallyConvex.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas

/-!
# Algebraic interiors of convex sets

The algebraic interior, or core, consists of points from which a short
segment in each direction stays in the set. Equivalently, translating
the set by the negative of such a point gives an absorbent set.

For convex sets in a real Banach space the core agrees with the topological
interior if the set has nonempty interior, the set is closed, or the space
is finite-dimensional. The module also proves this equality for images of
closed convex sets under surjective continuous linear maps from Banach
spaces to Hilbert spaces, and for differences of closed convex sets in a
real Hilbert space.
-/

open Set Topology
open scoped Pointwise

universe u

section

variable {E : Type u} [AddCommGroup E] [Module ℝ E]

/-- The algebraic interior (core) of a set consists of the points whose translates of the set around the origin are
absorbent. -/
@[expose] public def Set.algebraicInterior (C : Set E) : Set E :=
  {x | Absorbent ℝ ((fun y : E ↦ x + y) ⁻¹' C)}

-- Proof sketch: unfold `Set.algebraicInterior` and `Absorbent`; then rewrite absorption of the translated set
-- in terms of small positive scalar multiples of an arbitrary direction.
/-- A point lies in the core exactly when every direction can be followed along a short closed
segment while staying in the set. -/
public theorem Set.mem_algebraicInterior_iff {C : Set E} {x : E} :
    x ∈ Set.algebraicInterior C ↔
      ∀ y : E, ∃ ε > (0 : ℝ), ∀ t : ℝ, t ∈ Set.Icc (0 : ℝ) ε → x + t • y ∈ C := by
  let S : Set E := ((fun y : E ↦ x + y) ⁻¹' C)
  constructor
  · intro hx y
    -- Turn absorbency into a punctured neighborhood statement in the chosen direction.
    have hx' : Absorbent ℝ S := hx
    have h0S : (0 : E) ∈ S := hx'.zero_mem
    have hy :
        {c : ℝ | c • y ∈ S} ∈ 𝓝[≠] (0 : ℝ) :=
      hx'.eventually_nhdsNE_zero y
    rcases mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hy with ⟨U, hU_nhds, hU_subset⟩
    rcases Metric.mem_nhds_iff.mp hU_nhds with ⟨r, hr, hrU⟩
    refine ⟨r / 2, by positivity, ?_⟩
    intro t ht
    rcases eq_or_ne t 0 with rfl | ht0
    · -- The translated set contains `0`, so the segment criterion also covers the endpoint.
      simpa [S] using h0S
    · -- A nonzero scalar in the half-radius interval belongs to the punctured ball extracted above.
      have ht_ball : t ∈ Metric.ball (0 : ℝ) r := by
        rw [Metric.mem_ball, Real.dist_eq]
        have : t < r := by nlinarith [ht.2, hr]
        simpa [abs_of_nonneg ht.1] using this
      have ht_mem : t ∈ U ∩ ({0} : Set ℝ)ᶜ := ⟨hrU ht_ball, ht0⟩
      have : t • y ∈ S := hU_subset ht_mem
      simpa [S] using this
  · intro hx
    -- Build a punctured neighborhood criterion using forward segments
    -- in the directions `y` and `-y`.
    refine (absorbent_iff_eventually_nhdsNE_zero).2 ?_
    intro y
    rcases hx y with ⟨ε₁, hε₁, hseg₁⟩
    rcases hx (-y) with ⟨ε₂, hε₂, hseg₂⟩
    let ε : ℝ := min ε₁ ε₂
    have hε : 0 < ε := by
      dsimp [ε]
      positivity
    have hBall :
        Metric.ball (0 : ℝ) ε ∩ ({0} : Set ℝ)ᶜ ∈ 𝓝[≠] (0 : ℝ) := by
      refine mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr ?_
      refine ⟨Metric.ball (0 : ℝ) ε, Metric.ball_mem_nhds (0 : ℝ) hε, ?_⟩
      simp
    exact Filter.mem_of_superset hBall (fun c hc => by
      rcases hc with ⟨hc_ball, hc_ne⟩
      have hc_abs : |c| < ε := by
        simpa [Metric.mem_ball, Real.dist_eq, ε] using hc_ball
      by_cases hc_pos : 0 < c
      · -- Positive scalars use the segment in the original direction.
        have hc_mem : c ∈ Set.Icc (0 : ℝ) ε₁ := by
          constructor
          · exact le_of_lt hc_pos
          · have : c < ε := by
              simpa [abs_of_nonneg (le_of_lt hc_pos)] using hc_abs
            exact this.le.trans (min_le_left _ _)
        simpa [S] using hseg₁ c hc_mem
      · -- Negative scalars are rewritten as positive motion in the opposite direction.
        have hc_neg : c < 0 := lt_of_le_of_ne (not_lt.mp hc_pos) hc_ne
        have hnegc_mem : -c ∈ Set.Icc (0 : ℝ) ε₂ := by
          constructor
          · linarith
          · have : -c < ε := by
              simpa [abs_of_neg hc_neg] using hc_abs
            exact this.le.trans (min_le_right _ _)
        have : x + (-c) • (-y) ∈ C := hseg₂ (-c) hnegc_mem
        simpa [S, smul_neg] using this
      )

end

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- The origin lies in the algebraic interior of the preimage under translation by `x`
exactly when `x` lies in the algebraic interior of the original set. -/
private lemma Set.zero_mem_core_preimage {C : Set E} {x : E} :
    (0 : E) ∈ Set.algebraicInterior ((fun y : E ↦ x + y) ⁻¹' C) ↔ x ∈ Set.algebraicInterior C := by
  -- The segment characterization is translation-invariant after evaluating at the origin.
  rw [Set.mem_algebraicInterior_iff, Set.mem_algebraicInterior_iff]
  constructor <;> intro hx y
  · rcases hx y with ⟨ε, hε, hseg⟩
    refine ⟨ε, hε, ?_⟩
    intro t ht
    simpa using hseg t ht
  · rcases hx y with ⟨ε, hε, hseg⟩
    refine ⟨ε, hε, ?_⟩
    intro t ht
    simpa using hseg t ht

/-- For a convex set with nonempty interior, algebraic interior membership of the origin
implies interior membership of the origin. -/
private lemma Convex.zero_mem_interior_of_core
    {S : Set E} (hS_convex : Convex ℝ S) (hS_int : (interior S).Nonempty)
    (h0 : (0 : E) ∈ Set.algebraicInterior S) : (0 : E) ∈ interior S := by
  rcases hS_int with ⟨z, hz⟩
  -- Follow the core in the opposite direction and average with the given interior point.
  rcases (Set.mem_algebraicInterior_iff.mp h0) (-z) with ⟨ε, hε, hseg⟩
  have hneg : -ε • z ∈ S := by
    simpa [smul_neg] using hseg ε ⟨le_of_lt hε, le_rfl⟩
  have ha : 0 ≤ 1 / (1 + ε) := by positivity
  have hb : 0 < ε / (1 + ε) := by positivity
  have hab : 1 / (1 + ε) + ε / (1 + ε) = (1 : ℝ) := by
    field_simp [hε.ne']
  have hcombo :
      (1 / (1 + ε)) • (-ε • z) + (ε / (1 + ε)) • z ∈ interior S :=
    hS_convex.combo_self_interior_mem_interior hneg hz ha hb hab
  have hzero :
      (1 / (1 + ε)) • (-ε • z) + (ε / (1 + ε)) • z = (0 : E) := by
    rw [smul_smul, ← add_smul]
    have hscalar : (1 / (1 + ε)) * (-ε) + (ε / (1 + ε)) = (0 : ℝ) := by
      field_simp [hε.ne']
      ring
    rw [hscalar, zero_smul]
  exact hzero ▸ hcombo

/-- A closed set in a complete real normed space whose algebraic interior contains the origin
has nonempty interior. -/
private lemma Set.interior_nonempty_of_closed_core
    {S : Set E} (hS_closed : IsClosed S) (h0 : (0 : E) ∈ Set.algebraicInterior S) : (interior S).Nonempty := by
  have h0S : (0 : E) ∈ S := by
    rw [Set.algebraicInterior] at h0
    simpa using (h0.zero_mem : (0 : E) ∈ ((fun y : E ↦ (0 : E) + y) ⁻¹' S))
  -- Core membership lets every point land in a suitable positive dilation of `S`.
  have hUnion : (⋃ n : ℕ, (((n + 1 : ℕ) : ℝ) • S)) = Set.univ := by
    ext y
    constructor
    · intro _
      simp
    · intro _
      rcases (Set.mem_algebraicInterior_iff.mp h0) y with ⟨ε, hε, hseg⟩
      rcases exists_nat_one_div_lt hε with ⟨n, hn⟩
      have ht : (1 / (((n + 1 : ℕ) : ℝ))) ∈ Set.Icc (0 : ℝ) ε := by
        constructor
        · positivity
        · have : (1 / ((n : ℝ) + 1)) < ε := by
            simpa [Nat.cast_add, Nat.cast_one] using hn
          simpa [Nat.cast_add, Nat.cast_one] using this.le
      have hyS : (1 / (((n + 1 : ℕ) : ℝ))) • y ∈ S := by
        simpa using hseg (1 / (((n + 1 : ℕ) : ℝ))) ht
      refine Set.mem_iUnion.mpr ⟨n, ?_⟩
      refine ⟨(1 / (((n + 1 : ℕ) : ℝ))) • y, hyS, ?_⟩
      have hn_ne : (((n + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
      calc
        (((n + 1 : ℕ) : ℝ)) • ((1 / (((n + 1 : ℕ) : ℝ))) • y)
            = ((((n + 1 : ℕ) : ℝ)) * (1 / (((n + 1 : ℕ) : ℝ)))) • y := by
                rw [smul_smul]
        _ = y := by
          rw [one_div, mul_inv_cancel₀ hn_ne, one_smul]
  have hclosed_scaled : ∀ n : ℕ, IsClosed ((((n + 1 : ℕ) : ℝ) • S)) := fun n ↦
    hS_closed.smul₀ (((n + 1 : ℕ) : ℝ))
  -- Baire's theorem supplies one scaled copy with nonempty interior.
  rcases nonempty_interior_of_iUnion_of_closed hclosed_scaled hUnion with ⟨n, hscaled_int⟩
  rcases hscaled_int with ⟨x, hx⟩
  have hn_ne : (((n + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
  have hx' : x ∈ (((n + 1 : ℕ) : ℝ) • interior S) := by
    rwa [interior_smul₀ hn_ne] at hx
  rcases hx' with ⟨y, hy, rfl⟩
  exact ⟨y, hy⟩

/-- In a finite-dimensional real normed space, a convex set whose algebraic interior contains
the origin has nonempty interior. -/
private lemma Convex.interior_nonempty_of_fd_core
    {S : Set E} [FiniteDimensional ℝ E] (hS_convex : Convex ℝ S) (h0 : (0 : E) ∈ Set.algebraicInterior S) :
    (interior S).Nonempty := by
  have h0S : (0 : E) ∈ S := by
    rw [Set.algebraicInterior] at h0
    simpa using (h0.zero_mem : (0 : E) ∈ ((fun y : E ↦ (0 : E) + y) ⁻¹' S))
  have hspan_top : Submodule.span ℝ S = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro y
    -- Every direction has a nontrivial positive multiple inside `S`, hence lies in the span.
    rcases (Set.mem_algebraicInterior_iff.mp h0) y with ⟨ε, hε, hseg⟩
    have hεy : ε • y ∈ Submodule.span ℝ S := by
      exact Submodule.subset_span (by simpa using hseg ε ⟨le_of_lt hε, le_rfl⟩)
    exact ((Submodule.span ℝ S).smul_mem_iff hε.ne').1 hεy
  have hvector_eq :
      vectorSpan ℝ S = Submodule.span ℝ S := by
    simpa [vsub_eq_sub] using
      (vectorSpan_eq_span_vsub_set_right (k := ℝ) (s := S) (p := (0 : E)) h0S)
  have hAffineTop : affineSpan ℝ S = ⊤ := by
    refine (AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty
      (k := ℝ) (V := E) (P := E) ⟨0, h0S⟩).2 ?_
    rw [hvector_eq, hspan_top]
  exact (hS_convex.interior_nonempty_iff_affineSpan_eq_top).2 hAffineTop

-- Proof sketch: `interior C ⊆ Set.algebraicInterior C` follows from neighborhood absorbency at each interior point.
-- For the reverse inclusion, argue by cases on the three hypotheses: nonempty interior is
-- the direct convexity case; closedness reduces to that case via Baire-category nonemptiness of
-- the interior; finite dimensionality gives nonempty interior by showing the affine span is full.
/-- For a convex set in a complete real normed space, the interior coincides with its algebraic
interior whenever the interior is nonempty, the set is closed, or the ambient space is
finite-dimensional. -/
public theorem Convex.interior_eq_algebraicInterior {C : Set E} (hC : Convex ℝ C)
    (h : (interior C).Nonempty ∨ IsClosed C ∨ FiniteDimensional ℝ E) :
    interior C = Set.algebraicInterior C := by
  refine Set.Subset.antisymm ?_ ?_
  · intro x hx
    -- Translate the interior neighborhood at `x` back to a neighborhood of the origin.
    rw [Set.algebraicInterior]
    have hpre :
        (0 : E) ∈ interior ((fun y : E ↦ x + y) ⁻¹' C) := by
      have hx' : (0 : E) ∈ (Homeomorph.addLeft x) ⁻¹' interior C := by
        simpa using hx
      rwa [(Homeomorph.addLeft x).preimage_interior C] at hx'
    exact absorbent_nhds_zero (mem_interior_iff_mem_nhds.mp hpre)
  · intro x hx
    let S : Set E := ((fun y : E ↦ x + y) ⁻¹' C)
    have h0_core : (0 : E) ∈ Set.algebraicInterior S := by
      simpa [S] using (Set.zero_mem_core_preimage (C := C) (x := x)).2 hx
    have hS_convex : Convex ℝ S := by
      simpa [S, add_comm] using hC.translate_preimage_right x
    have h0_int : (0 : E) ∈ interior S := by
      rcases h with hC_int | hC_closed_or_finite
      · -- Branch (i): transport the given nonempty interior through the translation.
        have hS_int : (interior S).Nonempty := by
          rcases hC_int with ⟨z, hz⟩
          refine ⟨z - x, ?_⟩
          have hz' : z - x ∈ (Homeomorph.addLeft x) ⁻¹' interior C := by
            simpa [sub_eq_add_neg, add_assoc] using hz
          have hz'' : z - x ∈ interior ((Homeomorph.addLeft x) ⁻¹' C) := by
            rwa [(Homeomorph.addLeft x).preimage_interior C] at hz'
          simpa [S] using hz''
        exact Convex.zero_mem_interior_of_core
          hS_convex hS_int h0_core
      · rcases hC_closed_or_finite with hC_closed | hC_finite
        · -- Branch (ii): closedness gives nonempty interior by Baire, then branch (i) closes.
          have hS_closed : IsClosed S := by
            simpa [S] using hC_closed.preimage (continuous_const_add x)
          have hS_int : (interior S).Nonempty :=
            Set.interior_nonempty_of_closed_core hS_closed h0_core
          exact Convex.zero_mem_interior_of_core
            hS_convex hS_int h0_core
        · -- Branch (iii): finite dimensionality gives full affine span, hence nonempty interior.
          have hS_int : (interior S).Nonempty :=
            @Convex.interior_nonempty_of_fd_core E _ _ ‹CompleteSpace E› S hC_finite hS_convex h0_core
          exact Convex.zero_mem_interior_of_core
            hS_convex hS_int h0_core
    -- Push the interior membership of the translated set back to the original point.
    have hx_image : x ∈ (Homeomorph.addLeft x) '' interior S := ⟨0, h0_int, by simp⟩
    have himageS : (Homeomorph.addLeft x) '' S = C := by
      simpa [S] using image_preimage_eq C (Homeomorph.addLeft x).surjective
    have himageInt : (Homeomorph.addLeft x) '' interior S = interior C := by
      rw [(Homeomorph.addLeft x).image_interior, himageS]
    rw [← himageInt]
    exact hx_image

end

section

open Filter Metric
open scoped BigOperators

variable {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A ball in the closure of the linear image of a bounded slice of a closed convex set
containing zero yields a smaller ball in the image of the set itself. -/
private theorem ball_subset_image_of_ball_subset_closure
    (L : E →L[ℝ] F) {S : Set E} (hclosed : IsClosed S) (hconvex : Convex ℝ S)
    (hzero : (0 : E) ∈ S) {R r : ℝ} (hr : 0 < r)
    (hball : ball (0 : F) r ⊆ closure (L '' (S ∩ closedBall 0 R))) :
    ball (0 : F) (r / 2) ⊆ L '' S := by
  classical
  intro y hy
  -- Keep the normalized residual in the half-radius ball at every step.
  let B := {z : F // ‖z‖ < r / 2}
  have hstep (z : B) : ∃ a : E, a ∈ S ∩ closedBall 0 R ∧
      ‖(2 : ℝ) • (z : F) - L a‖ < r / 2 := by
    have hz : (2 : ℝ) • (z : F) ∈ ball (0 : F) r := by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      linarith [z.property]
    obtain ⟨_, ⟨a, ha, rfl⟩, hd⟩ := Metric.mem_closure_iff.mp (hball hz) (r / 2) (by positivity)
    exact ⟨a, ha, by rwa [dist_eq_norm] at hd⟩
  choose a ha hd using hstep
  let next (z : B) : B := ⟨(2 : ℝ) • (z : F) - L (a z), hd z⟩
  let z : ℕ → B := Nat.rec ⟨y, mem_ball_zero_iff.mp hy⟩ (fun _ v ↦ next v)
  let q : ℝ := 1 / 2
  let term (n : ℕ) := q ^ (n + 1) • a (z n)
  have hq₀ : 0 ≤ q := by norm_num [q]
  have hq₁ : q < 1 := by norm_num [q]
  have hnorm (n : ℕ) : ‖term n‖ ≤ q ^ n * (q * R) := by
    have hbounded : ‖a (z n)‖ ≤ R := mem_closedBall_zero_iff.mp (ha (z n)).2
    change ‖q ^ (n + 1) • a (z n)‖ ≤ _
    rw [norm_smul, Real.norm_of_nonneg (pow_nonneg hq₀ _), pow_succ, mul_assoc]
    gcongr
  have hs : Summable term :=
    (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hnorm
      ((summable_geometric_of_lt_one hq₀ hq₁).mul_right _)).of_norm
  have hweights (n : ℕ) : (∑ i ∈ Finset.range n, q ^ (i + 1)) + q ^ n = 1 := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hhalf : q ^ (n + 1) = q ^ n / 2 := by
        rw [pow_succ, div_eq_mul_inv]
        norm_num [q]
      rw [Finset.sum_range_succ, hhalf]
      linarith
  have hpartial (n : ℕ) : (∑ i ∈ Finset.range n, term i) ∈ S := by
    let w (i : ℕ) := if i = n then q ^ n else q ^ (i + 1)
    let p (i : ℕ) := if i = n then (0 : E) else a (z i)
    have hw (i : ℕ) (hi : i ∈ Finset.range n) : w i = q ^ (i + 1) :=
      ite_eq_right (Finset.mem_range.mp hi).ne
    have hp (i : ℕ) (hi : i ∈ Finset.range n) : p i = a (z i) :=
      ite_eq_right (Finset.mem_range.mp hi).ne
    have hsum : (∑ i ∈ Finset.range (n + 1), w i) = 1 := by
      rw [Finset.sum_range_succ, Finset.sum_congr rfl hw]
      simpa [w] using hweights n
    have hmem : (∑ i ∈ Finset.range (n + 1), w i • p i) ∈ S := by
      apply hconvex.sum_mem (fun i _ ↦ ?_) hsum (fun i _ ↦ ?_)
      · unfold w
        split <;> exact pow_nonneg hq₀ _
      · unfold p
        split
        · exact hzero
        · exact (ha (z i)).1
    rw [Finset.sum_range_succ] at hmem
    simp only [p, ite_eq_left rfl, smul_zero, add_zero] at hmem
    have heq : (∑ i ∈ Finset.range n, w i • p i) = ∑ i ∈ Finset.range n, term i :=
      Finset.sum_congr rfl fun i hi ↦ by
        rw [hw i hi, hp i hi]
    exact heq ▸ hmem
  have hlimit := hs.hasSum.tendsto_sum_nat
  refine ⟨∑' n, term n, hclosed.mem_of_tendsto hlimit (Eventually.of_forall hpartial), ?_⟩
  let residual (n : ℕ) : F := q ^ n • (z n).val
  have htel (n : ℕ) : L (∑ i ∈ Finset.range n, term i) = y - residual n := by
    induction n with
    | zero => simp [residual, z]
    | succ n ih =>
      have hz : (z (n + 1)).val = (2 : ℝ) • (z n).val - L (a (z n)) := rfl
      have htwo : q ^ (n + 1) * 2 = q ^ n := by
        rw [pow_succ, mul_assoc, show q * 2 = 1 by norm_num [q], mul_one]
      rw [Finset.sum_range_succ, map_add, ih]
      change y - q ^ n • (z n).val + L (q ^ (n + 1) • a (z n)) =
        y - q ^ (n + 1) • (z (n + 1)).val
      rw [hz, smul_sub, smul_smul, htwo, map_smul]
      abel
  have hres : Tendsto residual atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp only [sub_zero]
    refine squeeze_zero (g := fun n ↦ q ^ n * (r / 2)) (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) ?_
    · change ‖q ^ n • (z n).val‖ ≤ _
      rw [norm_smul, Real.norm_of_nonneg (pow_nonneg hq₀ _)]
      exact mul_le_mul_of_nonneg_left (z n).property.le (pow_nonneg hq₀ _)
    · simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq₀ hq₁).mul
        (tendsto_const_nhds (x := r / 2))
  have hmap := (L.continuous.tendsto _).comp hlimit
  simp only [Function.comp_def, htel] at hmap
  exact tendsto_nhds_unique hmap (by simpa using tendsto_const_nhds.sub hres)

variable [CompleteSpace F]

/-- The image of a closed convex set containing zero contains a neighborhood of zero
whenever zero belongs to the algebraic interior of the image. -/
private theorem zero_mem_interior_image_of_algebraicInterior
    (L : E →L[ℝ] F) {S : Set E} (hclosed : IsClosed S) (hconvex : Convex ℝ S)
    (hzero : (0 : E) ∈ S) (hcore : (0 : F) ∈ Set.algebraicInterior (L '' S)) :
    (0 : F) ∈ interior (L '' S) := by
  let K (R : ℝ) := closure (L '' (S ∩ closedBall 0 R))
  let d (n : ℕ) : ℝ := (n : ℝ) + 1
  have hd (n : ℕ) : 0 < d n := by dsimp [d]; positivity
  have hcover : (⋃ n : ℕ, d n • K (d n)) = (univ : Set F) := by
    refine Subset.antisymm (subset_univ _) (fun y _ ↦ ?_)
    obtain ⟨ε, hε, hseg⟩ := Set.mem_algebraicInterior_iff.mp hcore y
    obtain ⟨x, hx, heq⟩ := show ε • y ∈ L '' S by
      simpa using hseg ε ⟨hε.le, le_rfl⟩
    obtain ⟨n, hn⟩ := exists_nat_gt (max (1 / ε) ‖x‖)
    have hεd : 1 / ε < d n := by dsimp [d]; linarith [le_max_left (1 / ε) ‖x‖]
    have hxd : ‖x‖ < d n := by dsimp [d]; linarith [le_max_right (1 / ε) ‖x‖]
    have ht : (d n)⁻¹ < ε := by
      rw [← one_div, div_lt_iff₀ (hd n)]
      have := (div_lt_iff₀ hε).mp hεd
      rwa [mul_comm]
    let t := (d n)⁻¹ / ε
    have ht₀ : 0 ≤ t := by dsimp [t]; positivity
    have ht₁ : t ≤ 1 := (div_le_iff₀ hε).2 (by simpa using ht.le)
    have htx : t • x ∈ S := by
      simpa using hconvex hx hzero ht₀ (sub_nonneg.mpr ht₁) (show t + (1 - t) = 1 by ring)
    have htx_norm : ‖t • x‖ ≤ d n := by
      rw [norm_smul, Real.norm_of_nonneg ht₀]
      exact (mul_le_of_le_one_left (norm_nonneg _) ht₁).trans hxd.le
    refine mem_iUnion.mpr ⟨n, ⟨L (t • x), subset_closure
      ⟨t • x, ⟨htx, mem_closedBall_zero_iff.mpr htx_norm⟩, rfl⟩, ?_⟩⟩
    change d n • L (t • x) = y
    have hscalar : d n * (t * ε) = 1 := by
      dsimp [t]
      field_simp [(hd n).ne', hε.ne']
    rw [map_smul, heq]
    simp only [smul_smul, hscalar, one_smul]
  -- Baire gives a bounded slice whose image closure has an interior point.
  obtain ⟨n, ⟨b, hb⟩⟩ := nonempty_interior_of_iUnion_of_closed
    (fun n ↦ (isClosed_closure (s := L '' (S ∩ closedBall 0 (d n)))).smul₀ (d n)) hcover
  rw [interior_smul₀ (hd n).ne'] at hb
  obtain ⟨z, hz, -⟩ := hb
  obtain ⟨ε, hε, hseg⟩ := Set.mem_algebraicInterior_iff.mp hcore (-z)
  have hopp : -ε • z ∈ L '' S := by simpa [smul_neg] using hseg ε ⟨hε.le, le_rfl⟩
  obtain ⟨x, hx, hxL⟩ := hopp
  let R := max (d n) ‖x‖
  have hslice : S ∩ closedBall 0 (d n) ⊆ S ∩ closedBall 0 R :=
    fun _ hy ↦ ⟨hy.1, closedBall_subset_closedBall (le_max_left _ _) hy.2⟩
  have hzR : z ∈ interior (K R) := interior_mono (closure_mono (image_mono hslice)) hz
  have hxR : -ε • z ∈ K R := subset_closure
    ⟨x, ⟨hx, mem_closedBall_zero_iff.mpr (le_max_right _ _)⟩, hxL⟩
  have hKR : Convex ℝ (K R) :=
    ((hconvex.inter (convex_closedBall 0 R)).linear_image L.toLinearMap).closure
  -- Include the opposite image point in the slice and take a convex combination at zero.
  have hcenter :
      (1 / (1 + ε)) • (-ε • z) + (ε / (1 + ε)) • z ∈ interior (K R) :=
    hKR.combo_self_interior_mem_interior hxR hzR (by positivity) (by positivity)
      (by field_simp [hε.ne'])
  have hcancel : (1 / (1 + ε)) * (-ε) + ε / (1 + ε) = 0 := by ring
  rw [smul_smul, ← add_smul, hcancel, zero_smul] at hcenter
  obtain ⟨r, hr, hrball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hcenter)
  exact mem_interior_iff_mem_nhds.mpr (Metric.mem_nhds_iff.mpr ⟨r / 2, by positivity,
    ball_subset_image_of_ball_subset_closure L hclosed hconvex hzero hr hrball⟩)

end

/-- The image of a closed convex subset of a real Banach space under a surjective continuous
linear map to a real Hilbert space has interior equal to its algebraic interior. -/
public theorem ContinuousLinearMap.interior_image_eq_algebraicInterior
    {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (L : E →L[ℝ] F) (_hL : Function.Surjective L) {C : Set E}
    (hC_closed : IsClosed C) (hC_convex : Convex ℝ C) :
    interior (L '' C) = Set.algebraicInterior (L '' C) := by
  by_cases hint : (interior (L '' C)).Nonempty
  · exact (hC_convex.linear_image L.toLinearMap).interior_eq_algebraicInterior (Or.inl hint)
  have hcore : Set.algebraicInterior (L '' C) = ∅ := by
    apply Set.not_nonempty_iff_eq_empty.mp
    rintro ⟨y, hy⟩
    have hyim : y ∈ L '' C := by
      obtain ⟨ε, hε, hseg⟩ := Set.mem_algebraicInterior_iff.mp hy 0
      simpa using hseg 0 ⟨le_rfl, hε.le⟩
    obtain ⟨x, hx, rfl⟩ := hyim
    let S := (fun a : E ↦ x + a) ⁻¹' C
    have hS_closed : IsClosed S := hC_closed.preimage (continuous_const_add x)
    have hS_convex : Convex ℝ S := by simpa [S, add_comm] using hC_convex.translate_preimage_right x
    have hS_zero : (0 : E) ∈ S := by simpa [S] using hx
    have himage : L '' S = (Homeomorph.addLeft (L x)) ⁻¹' (L '' C) := by
      ext z
      constructor
      · rintro ⟨a, ha, rfl⟩
        exact ⟨x + a, ha, by simp⟩
      · rintro ⟨a, ha, heq⟩
        refine ⟨a - x, ?_, ?_⟩
        · simpa [S, add_comm x] using ha
        · change L a = L x + z at heq
          simp [map_sub, heq, add_comm (L x)]
    have hS_core : (0 : F) ∈ Set.algebraicInterior (L '' S) := by
      rw [himage]
      exact (Set.zero_mem_core_preimage (x := L x)).mpr hy
    have hS_int := zero_mem_interior_image_of_algebraicInterior L hS_closed hS_convex hS_zero hS_core
    rw [himage, ← (Homeomorph.addLeft (L x)).preimage_interior] at hS_int
    exact hint ⟨L x, by simpa using hS_int⟩
  rw [hcore, Set.not_nonempty_iff_eq_empty.mp hint]

/-- For closed convex subsets of a real Hilbert space, the interior of their pointwise difference
coincides with its algebraic interior. -/
public theorem Set.interior_sub_eq_algebraicInterior
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {C D : Set H} (hC_closed : IsClosed C) (hD_closed : IsClosed D)
    (hC_convex : Convex ℝ C) (hD_convex : Convex ℝ D) :
    interior (C - D) = Set.algebraicInterior (C - D) := by
  let L : H × H →L[ℝ] H := ContinuousLinearMap.fst ℝ H H - ContinuousLinearMap.snd ℝ H H
  have hL_surj : Function.Surjective L := by
    intro z
    exact ⟨(z, 0), by simp [L]⟩
  have himage : L '' (C ×ˢ D) = C - D := by
    ext z
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact Set.mem_sub.mpr ⟨p.1, hp.1, p.2, hp.2, by simp [L]⟩
    · rintro hz
      obtain ⟨c, hc, d, hd, heq⟩ := Set.mem_sub.mp hz
      exact ⟨(c, d), ⟨hc, hd⟩, by simpa [L] using heq⟩
  rw [← himage]
  exact L.interior_image_eq_algebraicInterior hL_surj (hC_closed.prod hD_closed)
    (hC_convex.prod hD_convex)
