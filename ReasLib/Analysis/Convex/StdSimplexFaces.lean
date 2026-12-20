/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Polyhedral
public import ReasLib.Optimization.Constraints.ExposedFace
public import Mathlib.Analysis.Convex.StdSimplex
public import Mathlib.LinearAlgebra.Pi
import Mathlib.Data.Fintype.EquivFin
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
public import ReasLib.Analysis.Convex.StandardSimplex

/-! # Affine dimension and equality faces of the real standard simplex -/

@[expose] public section

namespace StdSimplex

/-- Insert a zero into the omitted coordinate and keep the remaining
coordinates unchanged. -/
def insertZero {m : ℕ} (i : Fin m) :
    ({j : Fin m // j ≠ i} → ℝ) →ₗ[ℝ] (Fin m → ℝ) :=
  LinearMap.pi fun k : Fin m ↦
    if h : k = i then
      (0 : ({j : Fin m // j ≠ i} → ℝ) →ₗ[ℝ] ℝ)
    else
      LinearMap.proj (R := ℝ) (φ := fun _ : {j : Fin m // j ≠ i} ↦ ℝ) ⟨k, h⟩

end StdSimplex

noncomputable section

open scoped BigOperators Matrix

namespace StdSimplex

/-- The standard simplex on `Fin m` has affine dimension `m - 1`. -/
lemma finrank_direction_affineSpan {m : ℕ} (hm : 0 < m) :
    Module.finrank ℝ (affineSpan ℝ (standardSimplex ℝ (Fin m))).direction = m - 1 := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
  -- The simplex is the convex hull of `m` affinely independent basis vertices.
  rw [← convexHull_range_single_eq_standardSimplex (R := ℝ) (ι := Fin (q + 1)), affineSpan_convexHull,
    direction_affineSpan]
  simpa using
    (Pi.linearIndependent_single_one (Fin (q + 1)) ℝ).affineIndependent.finrank_vectorSpan
      (Fintype.card_fin (q + 1))

/-- On a simplex equality face, any coordinate whose coefficient is
strictly below the face value must vanish. -/
lemma coord_eq_zero_of_lt_of_mem_face {m : ℕ} {c : Fin m → ℝ} {δ : ℝ}
    (i : Fin m) {x : Fin m → ℝ}
    (hvalid : is_valid_inequality (standardSimplex ℝ (Fin m)) c δ)
    (hx : x ∈ face_set (standardSimplex ℝ (Fin m)) c δ) (hi : c i < δ) :
    x i = 0 := by
  rw [mem_face_set_iff] at hx
  have hbound : ∀ j : Fin m, c j ≤ δ := by
    intro j
    simpa [dotProduct, Pi.single_apply] using is_valid_inequality_iff.mp hvalid (single_mem_standardSimplex ℝ j)
  have hdefect :
      ∑ j : Fin m, x j * (δ - c j) = 0 := by
    -- Expand the defect sum into `δ * (∑ x j) - c ⬝ᵥ x`.
    calc
      ∑ j : Fin m, x j * (δ - c j)
          = ∑ j : Fin m, (δ * x j - c j * x j) := by
              refine Finset.sum_congr rfl ?_
              intro j hj
              ring
      _ = δ * ∑ j : Fin m, x j - c ⬝ᵥ x := by
            rw [Finset.sum_sub_distrib, Finset.mul_sum, dotProduct]
      _ = 0 := by
            rw [hx.1.2, hx.2]
            ring
  have hnonneg :
      ∀ j ∈ Finset.univ, 0 ≤ x j * (δ - c j) := by
    intro j hj
    exact mul_nonneg (hx.1.1 j) (sub_nonneg.mpr (hbound j))
  have hterm_le :
      x i * (δ - c i) ≤ ∑ j : Fin m, x j * (δ - c j) := by
    exact Finset.single_le_sum (fun j _ ↦ hnonneg j (by simp)) (by simp)
  have hterm_eq : x i * (δ - c i) = 0 := by
    have hterm_nonneg : 0 ≤ x i * (δ - c i) := hnonneg i (by simp)
    linarith
  have hgap_ne : δ - c i ≠ 0 := by
    exact ne_of_gt (sub_pos.mpr hi)
  exact (mul_eq_zero.mp hterm_eq).resolve_right hgap_ne

/-- A nonempty equality face of the standard simplex is the convex hull
of the basis vertices on which the defining inequality is tight. -/
lemma face_eq_convexHull_tightBasis {m : ℕ} {c : Fin m → ℝ} {δ : ℝ}
    (hvalid : is_valid_inequality (standardSimplex ℝ (Fin m)) c δ)
    (_hface_nonempty : (face_set (standardSimplex ℝ (Fin m)) c δ).Nonempty) :
    face_set (standardSimplex ℝ (Fin m)) c δ =
      convexHull ℝ (Set.range (fun i : {i : Fin m // c i = δ} ↦ Pi.single i.1 (1 : ℝ))) := by
  classical
  apply Set.Subset.antisymm
  · intro x hx
    rw [mem_face_set_iff] at hx
    have hbound : ∀ j : Fin m, c j ≤ δ := by
      intro j
      simpa [dotProduct, Pi.single_apply] using is_valid_inequality_iff.mp hvalid (single_mem_standardSimplex ℝ j)
    have hsum_tight :
        ∑ i : {i : Fin m // c i = δ}, x i.1 = 1 := by
      -- Tight coordinates carry the entire barycentric mass because all slack coordinates vanish.
      calc
        ∑ i : {i : Fin m // c i = δ}, x i.1
            = ∑ j : Fin m, if c j = δ then x j else 0 := by
                simpa [Finset.sum_filter] using
                  (Finset.sum_toFinset_eq_subtype
                    (p := fun j : Fin m ↦ c j = δ) (f := fun j : Fin m ↦ x j)).symm
        _ = ∑ j : Fin m, x j := by
              refine Finset.sum_congr rfl ?_
              intro j hj
              by_cases hjtight : c j = δ
              · simp [hjtight]
              · have hjlt : c j < δ := lt_of_le_of_ne (hbound j) hjtight
                simp [hjtight, coord_eq_zero_of_lt_of_mem_face (i := j) hvalid hx hjlt]
        _ = 1 := hx.1.2
    have hx_repr :
        x = ∑ i : {i : Fin m // c i = δ}, x i.1 • Pi.single i.1 (1 : ℝ) := by
      -- Only tight basis vectors can contribute to a point on the equality face.
      ext k
      by_cases hk : c k = δ
      · let ik : {i : Fin m // c i = δ} := ⟨k, hk⟩
        rw [Finset.sum_apply, Finset.sum_eq_single ik]
        · simp [ik]
        · intro j hj hjne
          have hjk : j.1 ≠ k := by
            intro hEq
            apply hjne
            exact Subtype.ext (by simpa [ik] using hEq)
          simp [hjk]
        · intro hik
          exact (hik (by simp)).elim
      · have hklt : c k < δ := lt_of_le_of_ne (hbound k) hk
        have hxk : x k = 0 := coord_eq_zero_of_lt_of_mem_face (i := k) hvalid hx hklt
        have hsum_zero :
            (∑ i : {i : Fin m // c i = δ}, x i.1 • Pi.single i.1 (1 : ℝ)) k = 0 := by
          rw [Finset.sum_apply]
          refine Finset.sum_eq_zero ?_
          intro j hj
          have hjk : j.1 ≠ k := by
            intro hEq
            exact hk (by simpa [hEq] using j.2)
          rw [Pi.smul_apply]
          simp [hjk]
        simpa [hxk] using hsum_zero.symm
    have hcenter :
        Finset.univ.centerMass (fun i : {i : Fin m // c i = δ} ↦ x i.1)
            (fun i : {i : Fin m // c i = δ} ↦ (Pi.single i.1 (1 : ℝ) : Fin m → ℝ)) ∈
          convexHull ℝ
            (Set.range (fun i : {i : Fin m // c i = δ} ↦ (Pi.single i.1 (1 : ℝ) : Fin m → ℝ))) := by
      refine Finset.univ.centerMass_mem_convexHull (fun i hi ↦ hx.1.1 i.1) ?_ ?_
      · simp [hsum_tight]
      · intro i hi
        exact ⟨i, rfl⟩
    have hcenter_eq :
        Finset.univ.centerMass (fun i : {i : Fin m // c i = δ} ↦ x i.1)
            (fun i : {i : Fin m // c i = δ} ↦ (Pi.single i.1 (1 : ℝ) : Fin m → ℝ)) =
          ∑ i : {i : Fin m // c i = δ}, x i.1 • Pi.single i.1 (1 : ℝ) := by
      simpa using
        (Finset.centerMass_eq_of_sum_1
          (t := Finset.univ) (w := fun i : {i : Fin m // c i = δ} ↦ x i.1)
          (z := fun i : {i : Fin m // c i = δ} ↦ (Pi.single i.1 (1 : ℝ) : Fin m → ℝ)) hsum_tight)
    rw [hcenter_eq] at hcenter
    exact hx_repr.symm ▸ hcenter
  · have hconv_face :
        Convex ℝ (face_set (standardSimplex ℝ (Fin m)) c δ) := by
      exact (isExposed_face_set_of_valid_inequality (P := standardSimplex ℝ (Fin m))
        (c := c) (δ := δ) hvalid).convex (convex_standardSimplex ℝ (Fin m))
    -- Every tight basis vertex already lies on the equality face.
    refine convexHull_min ?_ hconv_face
    rintro _ ⟨i, rfl⟩
    rw [mem_face_set_iff]
    refine ⟨single_mem_standardSimplex ℝ i.1, ?_⟩
    simpa [dotProduct, Pi.single_apply] using i.2

/-- A facet of the standard simplex is supported by exactly `m - 1`
basis vertices. -/
lemma card_tightBasis_of_facet {m : ℕ} (hm : 0 < m) {c : Fin m → ℝ} {δ : ℝ}
    (hvalid : is_valid_inequality (standardSimplex ℝ (Fin m)) c δ)
    (hFacet : IsFacetOf (standardSimplex ℝ (Fin m)) (face_set (standardSimplex ℝ (Fin m)) c δ)) :
    Fintype.card {i : Fin m // c i = δ} = m - 1 := by
  have hFacet' := isFacetOf_iff.mp hFacet
  have hdim_face :
      Module.finrank ℝ (affineSpan ℝ (face_set (standardSimplex ℝ (Fin m)) c δ)).direction = m - 2 := by
    have hface_plus_one :
        Module.finrank ℝ (affineSpan ℝ (face_set (standardSimplex ℝ (Fin m)) c δ)).direction + 1 =
          m - 1 := by
      simpa [finrank_direction_affineSpan hm] using hFacet'.2.2
    omega
  rw [face_eq_convexHull_tightBasis hvalid hFacet'.1, affineSpan_convexHull,
    direction_affineSpan] at hdim_face
  have htight_nonempty : Nonempty {i : Fin m // c i = δ} := by
    have hconv_nonempty :
        (convexHull ℝ
          (Set.range
            (fun i : {i : Fin m // c i = δ} ↦ (Pi.single i.1 (1 : ℝ) : Fin m → ℝ)))).Nonempty := by
      rw [← face_eq_convexHull_tightBasis hvalid hFacet'.1]
      exact hFacet'.1
    rw [convexHull_nonempty_iff] at hconv_nonempty
    rcases hconv_nonempty with ⟨y, ⟨i, rfl⟩⟩
    exact ⟨i⟩
  let p : {i : Fin m // c i = δ} → Fin m → ℝ := fun i ↦ Pi.single i.1 (1 : ℝ)
  have hp_aff := (Pi.linearIndependent_single_one (Fin m) ℝ).affineIndependent.subtype
    {i : Fin m | c i = δ}
  have hcard :
      Module.finrank ℝ
          (vectorSpan ℝ (Set.range p)) + 1 =
        Fintype.card {i : Fin m // c i = δ} := by
    have hpos := Fintype.card_pos_iff.mpr htight_nonempty
    have hsize : Fintype.card {i : Fin m // c i = δ} =
        (Fintype.card {i : Fin m // c i = δ} - 1) + 1 := by omega
    have hdim := hp_aff.finrank_vectorSpan hsize
    exact (congrArg (· + 1) hdim).trans hsize.symm
  have hdim_face' : Module.finrank ℝ (vectorSpan ℝ (Set.range p)) = m - 2 := by
    simpa [p] using hdim_face
  have hm_ge_two : 2 ≤ m := by
    have hface_plus_one :
        Module.finrank ℝ (affineSpan ℝ (face_set (standardSimplex ℝ (Fin m)) c δ)).direction + 1 =
          m - 1 := by
      simpa [finrank_direction_affineSpan hm] using hFacet'.2.2
    have hm_sub_pos : 0 < m - 1 := by
      have hsucc_pos :
          0 <
            Module.finrank ℝ (affineSpan ℝ (face_set (standardSimplex ℝ (Fin m)) c δ)).direction + 1 :=
        Nat.succ_pos _
      omega
    omega
  calc
    Fintype.card {i : Fin m // c i = δ}
        = Module.finrank ℝ (vectorSpan ℝ (Set.range p)) + 1 := by
          simpa using hcard.symm
    _ = (m - 2) + 1 := by rw [hdim_face']
    _ = m - 1 := by omega

/-- Every facet of the standard simplex is obtained by omitting one
coordinate vertex. -/
lemma facet_eq_coordinateFace {m : ℕ} (hm : 0 < m)
    {F : Set (Fin m → ℝ)} (hF : IsFacetOf (standardSimplex ℝ (Fin m)) F) :
    ∃ i : Fin m, F = {z : Fin m → ℝ | z ∈ standardSimplex ℝ (Fin m) ∧ z i = 0} := by
  classical
  rcases isFacetOf_iff.mp hF with ⟨hF_nonempty, hF_exposed, hF_dim⟩
  rcases hF_exposed.exists_eq_face_set_of_nonempty hF_nonempty with ⟨c, δ, hvalid, hF_eq⟩
  have hFacetFace :
      IsFacetOf (standardSimplex ℝ (Fin m)) (face_set (standardSimplex ℝ (Fin m)) c δ) := by
    simpa [hF_eq] using hF
  have htight_card :
      Fintype.card {i : Fin m // c i = δ} = m - 1 :=
    card_tightBasis_of_facet hm hvalid hFacetFace
  have hslack_card :
      Fintype.card {i : Fin m // c i ≠ δ} = 1 := by
    have hcompl := Fintype.card_subtype_compl (p := fun i : Fin m ↦ c i = δ)
    calc
      Fintype.card {i : Fin m // c i ≠ δ}
          = m - Fintype.card {i : Fin m // c i = δ} := by
              convert hcompl using 1
              simp
      _ = m - (m - 1) := by rw [htight_card]
      _ = 1 := by omega
  obtain ⟨i0, hi0⟩ := Fintype.card_eq_one_iff.mp hslack_card
  have hbound : ∀ j : Fin m, c j ≤ δ := by
    intro j
    simpa [dotProduct, Pi.single_apply] using is_valid_inequality_iff.mp hvalid (single_mem_standardSimplex ℝ j)
  have htight_of_ne : ∀ j : Fin m, j ≠ i0.1 → c j = δ := by
    intro j hj
    by_contra hj_slack
    exact hj (congrArg Subtype.val (hi0 ⟨j, hj_slack⟩))
  refine ⟨i0.1, ?_⟩
  rw [hF_eq]
  ext x
  constructor
  · intro hx
    rw [mem_face_set_iff] at hx
    have hi0_lt : c i0.1 < δ := lt_of_le_of_ne (hbound i0.1) i0.2
    exact ⟨hx.1, coord_eq_zero_of_lt_of_mem_face (i := i0.1) hvalid hx hi0_lt⟩
  · intro hx
    rw [mem_face_set_iff]
    refine ⟨hx.1, ?_⟩
    have hcoeff : ∀ j : Fin m, c j * x j = δ * x j := by
      intro j
      by_cases hj : j = i0.1
      · subst j
        rw [hx.2]
        ring
      · rw [htight_of_ne j hj]
    calc
      c ⬝ᵥ x = ∑ j : Fin m, δ * x j := by
                rw [dotProduct]
                refine Finset.sum_congr rfl ?_
                intro j hj
                exact hcoeff j
      _ = δ * ∑ j : Fin m, x j := by rw [Finset.mul_sum]
      _ = δ := by rw [hx.1.2, mul_one]

/-- Zero insertion evaluates to zero at the omitted index and to the original value elsewhere. -/
theorem insertZero_apply {m : ℕ} (i : Fin m)
    (w : {j : Fin m // j ≠ i} → ℝ) (k : Fin m) :
    insertZero i w k = if h : k = i then 0 else w ⟨k, h⟩ := by
  -- Expand the `pi`-linear map coordinatewise and split on the omitted index.
  by_cases hk : k = i
  · simp [insertZero, hk]
  · simp [insertZero, hk]

/-- The simplex face `z i = 0` is the image of the smaller simplex on
the omitted-index subtype under zero insertion. -/
theorem coordinateFace_eq_image_insertZero {m : ℕ} (i : Fin m) :
    {z : Fin m → ℝ | z ∈ standardSimplex ℝ (Fin m) ∧ z i = 0} =
      insertZero i '' standardSimplex ℝ {j : Fin m // j ≠ i} := by
  -- Restrict to the smaller simplex and reinsert the omitted zero coordinate.
  ext z
  constructor
  · intro hz
    refine ⟨fun j ↦ z j.1, ?_, ?_⟩
    · -- Restricting a face point to the omitted coordinates preserves simplex nonnegativity
      -- and sum.
      refine ⟨fun j ↦ hz.1.1 j.1, ?_⟩
      rw [← hz.1.2, Fintype.sum_eq_add_sum_subtype_ne (f := z) i, hz.2, zero_add]
    · -- Reinserting the omitted zero recovers the original face point coordinatewise.
      ext k
      by_cases hk : k = i
      · simp [insertZero_apply, hk, hz.2]
      · simp [insertZero_apply, hk]
  · rintro ⟨w, hw, rfl⟩
    refine ⟨?_, ?_⟩
    · -- Zero insertion preserves simplex membership because it adds one zero coordinate.
      refine ⟨?_, ?_⟩
      · intro k
        by_cases hk : k = i
        · simp [insertZero_apply, hk]
        · simpa [insertZero_apply, hk] using hw.1 ⟨k, hk⟩
      · rw [Fintype.sum_eq_add_sum_subtype_ne (f := insertZero i w) i]
        have hsum_sub :
            (∑ x : {j : Fin m // j ≠ i},
                insertZero i w x.1) =
              ∑ x : {j : Fin m // j ≠ i}, w x := by
          refine Finset.sum_congr rfl ?_
          intro x hx
          simp [insertZero_apply, x.2]
        rw [hsum_sub, hw.2]
        simp [insertZero_apply]
    · -- The inserted point vanishes at the omitted coordinate by construction.
      simp [insertZero_apply]

/-- Zero insertion sends the basis vector at a retained index `j` to the ambient basis
vector at `j.1`. -/
theorem insertZero_single {m : ℕ} (i : Fin m)
    (j : {j : Fin m // j ≠ i}) :
    insertZero i (Pi.single j (1 : ℝ)) = Pi.single j.1 (1 : ℝ) := by
  -- The only surviving coordinate is the one indexed by `j`.
  ext k
  by_cases hk : k = i
  · simp [insertZero_apply, hk, j.2]
  · simp [insertZero_apply, hk, Pi.single_apply, Subtype.ext_iff]

/-- Every simplex coordinate face is the convex hull of the basis vectors
omitting that coordinate. -/
theorem coordinateFace_eq_convexHull {m : ℕ} (i : Fin m) :
    {z : Fin m → ℝ | z ∈ standardSimplex ℝ (Fin m) ∧ z i = 0} =
      convexHull ℝ (Set.range (fun j : {j : Fin m // j ≠ i} ↦ Pi.single j.1 (1 : ℝ))) := by
  -- Rewrite the coordinate face as a smaller simplex and then push its basis-vertex convex hull
  -- through the zero-insertion linear map.
  rw [coordinateFace_eq_image_insertZero]
  rw [← convexHull_range_single_eq_standardSimplex (R := ℝ) (ι := {j : Fin m // j ≠ i})]
  rw [LinearMap.image_convexHull]
  congr 1
  ext z
  constructor
  · rintro ⟨w, ⟨j, rfl⟩, rfl⟩
    exact ⟨j, (insertZero_single i j).symm⟩
  · rintro ⟨j, rfl⟩
    exact ⟨Pi.single j (1 : ℝ), ⟨j, rfl⟩, insertZero_single i j⟩

end StdSimplex
