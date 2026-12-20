/-
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.IntrinsicInterior.Euclidean
import ReasLib.Analysis.AffineSpace.Hyperplane
import ReasLib.Analysis.Convex.IntrinsicInterior
import ReasLib.Analysis.Convex.RecessionCone.Bounded
import ReasLib.Analysis.Convex.Segment
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Abel
import ReasLib.Analysis.Convex.SupportingHyperplane
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Topology.Algebra.Affine
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-
Copyright (c) 2026 Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Changyu Zou, Yunxi Duan, Zaiwen Wen
-/

/-!
# Relative boundaries of Euclidean convex sets

For a closed set the relative boundary is the set difference between the
set and its relative interior. The module gives criteria for hitting that
boundary along a segment and obtains a supporting hyperplane containing
the boundary when the boundary is convex. For a closed convex set other
than an affine subspace or a relative closed halfspace, every relative
interior point lies on a segment joining two relative boundary points.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 18.
-/

public section

open scoped Matrix Pointwise

/-- For a closed set, the relative boundary is `C \ ri C`. -/
lemma euclideanRelativeBoundary_eq_diff_of_isClosed {n : ℕ}
    {C : Set (EuclideanSpace ℝ (Fin n))} (hC : IsClosed C) :
    euclideanRelativeBoundary n C = C \ euclideanRelativeInterior n C := by
  simpa [euclideanRelativeBoundary, hC.closure_eq]

/-- Relative boundary in `Fin n → ℝ`, transported via `EuclideanSpace.equiv`. -/
@[expose] noncomputable def euclideanRelativeBoundary_fin (n : ℕ) (C : Set (Fin n → ℝ)) : Set (Fin n → ℝ) :=
  let e := (EuclideanSpace.equiv (ι := Fin n) (𝕜 := ℝ))
  e '' euclideanRelativeBoundary n (e.symm '' C)

/-- A coordinate point lies in the relative boundary exactly when its inverse image
under the coordinate equivalence lies in the relative boundary of the inverse image set. -/
lemma mem_euclideanRelativeBoundary_fin_iff {n : ℕ} {C : Set (Fin n → ℝ)} {x : Fin n → ℝ} :
    x ∈ euclideanRelativeBoundary_fin n C ↔
      (EuclideanSpace.equiv (ι := Fin n) (𝕜 := ℝ)).symm x ∈
        euclideanRelativeBoundary n ((EuclideanSpace.equiv (ι := Fin n) (𝕜 := ℝ)).symm '' C) := by
  classical
  let e := (EuclideanSpace.equiv (ι := Fin n) (𝕜 := ℝ))
  change x ∈ e '' euclideanRelativeBoundary n (e.symm '' C) ↔ _
  constructor
  · rintro ⟨y, hy, rfl⟩
    change e.symm (e y) ∈ euclideanRelativeBoundary n (e.symm '' C)
    rwa [e.symm_apply_apply]
  · intro hx
    refine ⟨e.symm x, hx, ?_⟩
    simp

/-- The relative boundary of a closed coordinate set is the set minus its relative interior. -/
lemma euclideanRelativeBoundary_fin_eq_diff_of_isClosed {n : ℕ} {C : Set (Fin n → ℝ)}
    (hCclosed : IsClosed C) :
    euclideanRelativeBoundary_fin n C = C \ euclideanRelativeInterior_fin n C := by
  classical
  let e := (EuclideanSpace.equiv (ι := Fin n) (𝕜 := ℝ))
  have hCclosedE : IsClosed (e.symm '' C) := by
    exact (e.symm.toHomeomorph.isClosed_image).2 hCclosed
  ext x
  constructor
  · intro hx
    have hxE :
        e.symm x ∈ euclideanRelativeBoundary n (e.symm '' C) :=
      (mem_euclideanRelativeBoundary_fin_iff (n := n) (C := C) (x := x)).1 hx
    have hxE' :
        e.symm x ∈ (e.symm '' C) \ euclideanRelativeInterior n (e.symm '' C) := by
      simpa [euclideanRelativeBoundary_eq_diff_of_isClosed (n := n) (C := e.symm '' C) hCclosedE]
        using hxE
    rcases hxE' with ⟨hxE_C, hxE_notri⟩
    have hxC : x ∈ C := by
      have : x ∈ e '' (e.symm '' C) := ⟨e.symm x, hxE_C, by simp⟩
      simpa using this
    have hxnotri : x ∉ euclideanRelativeInterior_fin n C := by
      intro hxri
      have hxriE :
          e.symm x ∈ euclideanRelativeInterior n (e.symm '' C) := by
        exact (mem_euclideanRelativeInterior_fin_iff (n := n) (C := C) (x := x)).1 hxri
      exact hxE_notri hxriE
    exact ⟨hxC, hxnotri⟩
  · intro hx
    rcases hx with ⟨hxC, hxnotri⟩
    have hxE_C : e.symm x ∈ e.symm '' C := ⟨x, hxC, by simp⟩
    have hxE_notri : e.symm x ∉ euclideanRelativeInterior n (e.symm '' C) := by
      intro hxriE
      have hxri :
          x ∈ euclideanRelativeInterior_fin n C :=
        (mem_euclideanRelativeInterior_fin_iff (n := n) (C := C) (x := x)).2 hxriE
      exact hxnotri hxri
    have hxE :
        e.symm x ∈ euclideanRelativeBoundary n (e.symm '' C) := by
      have hxE' :
          e.symm x ∈ (e.symm '' C) \ euclideanRelativeInterior n (e.symm '' C) :=
        ⟨hxE_C, hxE_notri⟩
      simpa [euclideanRelativeBoundary_eq_diff_of_isClosed (n := n) (C := e.symm '' C) hCclosedE]
        using hxE'
    exact (mem_euclideanRelativeBoundary_fin_iff (n := n) (C := C) (x := x)).2 hxE

/-- If a closed convex set has a nonconvex relative boundary, two distinct boundary points have
a relative interior point on their open segment. -/
lemma exists_two_rb_points_with_ri_point_on_openSegment {n : ℕ}
    {C : Set (EuclideanSpace ℝ (Fin n))} (hCclosed : IsClosed C) (hCconv : Convex ℝ C)
    (hnotconv : ¬ Convex ℝ (euclideanRelativeBoundary n C)) :
    ∃ x₁ x₂ : EuclideanSpace ℝ (Fin n),
      x₁ ∈ euclideanRelativeBoundary n C ∧ x₂ ∈ euclideanRelativeBoundary n C ∧ x₁ ≠ x₂ ∧
        ∃ y : EuclideanSpace ℝ (Fin n),
          y ∈ euclideanRelativeInterior n C ∧ y ∈ openSegment ℝ x₁ x₂ := by
  classical
  set D : Set (EuclideanSpace ℝ (Fin n)) := euclideanRelativeBoundary n C
  have hnot' :
      ¬ ∀ x₁ ∈ D, ∀ x₂ ∈ D, openSegment ℝ x₁ x₂ ⊆ D := by
    intro h
    apply hnotconv
    exact (convex_iff_openSegment_subset).2 (by intro x hx y hy; exact h x hx y hy)
  have hnot'' :
      ∃ x₁ ∈ D, ∃ x₂ ∈ D, ∃ z, z ∈ openSegment ℝ x₁ x₂ ∧ z ∉ D := by
    by_contra hcontra
    have hsubset : ∀ x₁ ∈ D, ∀ x₂ ∈ D, openSegment ℝ x₁ x₂ ⊆ D := by
      intro x₁ hx₁ x₂ hx₂ z hz
      by_contra hznot
      apply hcontra
      exact ⟨x₁, hx₁, x₂, hx₂, z, hz, hznot⟩
    exact hnot' hsubset
  rcases hnot'' with ⟨x₁, hx₁D, x₂, hx₂D, z, hzseg, hznotD⟩
  have hD_eq :
      D = C \ euclideanRelativeInterior n C := by
    simpa [D] using (euclideanRelativeBoundary_eq_diff_of_isClosed (n := n) (C := C) hCclosed)
  have hx₁C : x₁ ∈ C := by
    have : x₁ ∈ C \ euclideanRelativeInterior n C := by simpa [hD_eq] using hx₁D
    exact this.1
  have hx₂C : x₂ ∈ C := by
    have : x₂ ∈ C \ euclideanRelativeInterior n C := by simpa [hD_eq] using hx₂D
    exact this.1
  have hzC : z ∈ C := by
    have hsegC : segment ℝ x₁ x₂ ⊆ C := hCconv.segment_subset hx₁C hx₂C
    rcases hzseg with ⟨a, b, ha, hb, hab, rfl⟩
    have hzseg' : (a • x₁ + b • x₂) ∈ segment ℝ x₁ x₂ :=
      ⟨a, b, le_of_lt ha, le_of_lt hb, hab, rfl⟩
    exact hsegC hzseg'
  have hzri : z ∈ euclideanRelativeInterior n C := by
    have hznot' : z ∉ C \ euclideanRelativeInterior n C := by simpa [hD_eq] using hznotD
    by_contra hzri'
    exact hznot' ⟨hzC, hzri'⟩
  have hx₁x₂ : x₁ ≠ x₂ := by
    intro h
    subst h
    have hzmem : z ∈ ({x₁} : Set (EuclideanSpace ℝ (Fin n))) := by
      have : z ∈ openSegment ℝ x₁ x₁ := by simpa using hzseg
      have hopen : openSegment ℝ x₁ x₁ = ({x₁} : Set (EuclideanSpace ℝ (Fin n))) := by
        simpa using (openSegment_same (𝕜 := ℝ) x₁)
      simpa [hopen] using this
    have : z ∈ D := by
      have : z = x₁ := by simpa using hzmem
      simpa [this] using hx₁D
    exact hznotD this
  refine ⟨x₁, x₂, hx₁D, hx₂D, hx₁x₂, z, hzri, ?_⟩
  exact hzseg

/-- In a closed set `C`, the open segment from a relative interior point to a point of the
affine span outside `C` meets the relative boundary. -/
lemma exists_relativeBoundary_mem_openSegment {n : ℕ}
    {C : Set (EuclideanSpace ℝ (Fin n))} (hCclosed : IsClosed C)
    {y x : EuclideanSpace ℝ (Fin n)}
    (hy : y ∈ euclideanRelativeInterior n C)
    (hxaff : x ∈ affineSpan ℝ C) (hxC : x ∉ C) :
    ∃ z, z ∈ euclideanRelativeBoundary n C ∧ z ∈ openSegment ℝ y x := by
  classical
  have hyC : y ∈ C := (euclideanRelativeInterior_subset_closure n C).1 hy
  have hxne : x ≠ y := by
    intro hxy
    apply hxC
    simpa [hxy] using hyC
  rcases hy with ⟨hy_aff, ε, hε, hsub⟩
  set v : EuclideanSpace ℝ (Fin n) := x - y
  have hv0 : v ≠ 0 := by
    intro hv
    apply hxne
    have : x - y = 0 := by simpa [v] using hv
    exact sub_eq_zero.mp this
  have hvnorm : 0 < ‖v‖ := by simpa using (norm_pos_iff.mpr hv0)
  have hvdir : v ∈ (affineSpan ℝ C).direction := by
    have hv' : x -ᵥ y ∈ (affineSpan ℝ C).direction :=
      (affineSpan ℝ C).vsub_mem_direction hxaff hy_aff
    simpa [vsub_eq_sub, v] using hv'
  let g : ℝ → EuclideanSpace ℝ (Fin n) := fun t => AffineMap.lineMap y x t
  let S : Set ℝ := g ⁻¹' C ∩ Set.Icc (0 : ℝ) 1
  have hcont : Continuous g := by
    simpa [g] using (AffineMap.lineMap_continuous (p := y) (q := x))
  have hSclosed : IsClosed S := (hCclosed.preimage hcont).inter isClosed_Icc
  have hScompact : IsCompact S :=
    IsCompact.of_isClosed_subset isCompact_Icc hSclosed (by intro t ht; exact ht.2)
  have hSnonempty : S.Nonempty := by
    refine ⟨0, ?_⟩
    have h0C : g 0 ∈ C := by
      simpa [g, AffineMap.lineMap_apply_module] using hyC
    have h0I : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by simp
    exact ⟨h0C, h0I⟩
  obtain ⟨t0, ht0S, ht0max⟩ :=
    hScompact.exists_isMaxOn hSnonempty (continuous_id.continuousOn)
  have ht0max' : ∀ t ∈ S, t ≤ t0 := (isMaxOn_iff).1 ht0max
  have ht0le1 : t0 ≤ 1 := ht0S.2.2
  have ht0ne1 : t0 ≠ 1 := by
    intro ht0eq
    apply hxC
    have hxC' : g t0 ∈ C := ht0S.1
    simpa [g, ht0eq, AffineMap.lineMap_apply_module] using hxC'
  have ht0lt1 : t0 < 1 := lt_of_le_of_ne ht0le1 ht0ne1
  -- Produce a positive parameter in `S` from `y ∈ ri C`.
  set t1 : ℝ := min (ε / ‖v‖) (1 / 2 : ℝ)
  have ht1pos : 0 < t1 := by
    have h1 : 0 < ε / ‖v‖ := div_pos hε hvnorm
    have h2 : 0 < (1 / 2 : ℝ) := by norm_num
    exact (lt_min_iff).2 ⟨h1, h2⟩
  have ht1le : t1 ≤ ε / ‖v‖ := min_le_left _ _
  have ht1lehalf : t1 ≤ (1 / 2 : ℝ) := min_le_right _ _
  have ht1Icc : t1 ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨le_of_lt ht1pos, ?_⟩
    linarith [ht1lehalf]
  have hnorm : ‖t1 • v‖ ≤ ε := by
    have ht1nonneg : 0 ≤ t1 := le_of_lt ht1pos
    have hle : t1 * ‖v‖ ≤ (ε / ‖v‖) * ‖v‖ :=
      mul_le_mul_of_nonneg_right ht1le (norm_nonneg v)
    have hvne : (‖v‖ : ℝ) ≠ 0 := by exact ne_of_gt hvnorm
    have hcalc : (ε / ‖v‖) * ‖v‖ = ε := by
      field_simp [hvne]
    calc
      ‖t1 • v‖ = t1 * ‖v‖ := by
        simp [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht1nonneg]
      _ ≤ (ε / ‖v‖) * ‖v‖ := hle
      _ = ε := hcalc
  have ht1ball : t1 • v ∈ ε • euclideanUnitBall n :=
    mem_smul_unitBall_of_norm_le hε hnorm
  have ht1aff : g t1 ∈ affineSpan ℝ C := by
    have h := AffineMap.lineMap_mem (Q := affineSpan ℝ C) (p₀ := y) (p₁ := x) t1 hy_aff hxaff
    simpa [g, AffineMap.lineMap_apply_module] using h
  have ht1C : g t1 ∈ C := by
    have ht1img :
        g t1 ∈ (fun z => y + z) '' (ε • euclideanUnitBall n) := by
      refine ⟨t1 • v, ht1ball, ?_⟩
      simp [g, v, AffineMap.lineMap_apply_module', add_comm, add_left_comm, add_assoc,
        sub_eq_add_neg]
    exact hsub ⟨ht1img, ht1aff⟩
  have ht1S : t1 ∈ S := ⟨ht1C, ht1Icc⟩
  have ht0pos : 0 < t0 := by
    have ht1le0 : t1 ≤ t0 := ht0max' t1 ht1S
    exact lt_of_lt_of_le ht1pos ht1le0
  set z : EuclideanSpace ℝ (Fin n) := g t0
  have hzC : z ∈ C := ht0S.1
  have hz_aff : z ∈ affineSpan ℝ C := by
    have h := AffineMap.lineMap_mem (Q := affineSpan ℝ C) (p₀ := y) (p₁ := x) t0 hy_aff hxaff
    simpa [z, g, AffineMap.lineMap_apply_module] using h
  have hzseg : z ∈ openSegment ℝ y x := by
    refine ⟨1 - t0, t0, ?_, ?_, ?_, ?_⟩
    · linarith [ht0lt1]
    · exact ht0pos
    · linarith
    · simpa [z, g, AffineMap.lineMap_apply_module] using (rfl : g t0 = g t0)
  have hz_not_ri : z ∉ euclideanRelativeInterior n C := by
    intro hzri
    rcases hzri with ⟨hz_aff', εz, hεz, hzsub⟩
    set δ : ℝ := min (εz / ‖v‖) ((1 - t0) / 2)
    have hδpos : 0 < δ := by
      have h1 : 0 < εz / ‖v‖ := div_pos hεz hvnorm
      have h2 : 0 < (1 - t0) / 2 := by linarith [ht0lt1]
      exact (lt_min_iff).2 ⟨h1, h2⟩
    have hδle : δ ≤ εz / ‖v‖ := min_le_left _ _
    have hδle' : δ ≤ (1 - t0) / 2 := min_le_right _ _
    have hδnonneg : 0 ≤ δ := le_of_lt hδpos
    have hnorm' : ‖δ • v‖ ≤ εz := by
      have hle : δ * ‖v‖ ≤ (εz / ‖v‖) * ‖v‖ :=
        mul_le_mul_of_nonneg_right hδle (norm_nonneg v)
      have hvne : (‖v‖ : ℝ) ≠ 0 := by exact ne_of_gt hvnorm
      have hcalc : (εz / ‖v‖) * ‖v‖ = εz := by
        field_simp [hvne]
      calc
        ‖δ • v‖ = δ * ‖v‖ := by
          simp [norm_smul, Real.norm_eq_abs, abs_of_nonneg hδnonneg]
        _ ≤ (εz / ‖v‖) * ‖v‖ := hle
        _ = εz := hcalc
    have hδball : δ • v ∈ εz • euclideanUnitBall n :=
      mem_smul_unitBall_of_norm_le hεz hnorm'
    have hzplus_aff : z + δ • v ∈ affineSpan ℝ C := by
      have hdir : δ • v ∈ (affineSpan ℝ C).direction :=
        (affineSpan ℝ C).direction.smul_mem δ hvdir
      have hz' : (δ • v) +ᵥ z ∈ affineSpan ℝ C :=
        AffineSubspace.vadd_mem_of_mem_direction (s := affineSpan ℝ C) hdir hz_aff
      simpa [vadd_eq_add, add_comm] using hz'
    have hzplusC : z + δ • v ∈ C := by
      have hzimg :
          z + δ • v ∈ (fun w => z + w) '' (εz • euclideanUnitBall n) := by
        refine ⟨δ • v, hδball, by simp⟩
      exact hzsub ⟨hzimg, hzplus_aff⟩
    have hz_eq : z = y + t0 • v := by
      simp [z, g, v, AffineMap.lineMap_apply_module', add_comm, add_left_comm, add_assoc]
    have htdir : g (t0 + δ) = z + δ • v := by
      calc
        g (t0 + δ) = y + (t0 + δ) • v := by
          simp [g, v, AffineMap.lineMap_apply_module', add_comm, add_left_comm, add_assoc]
        _ = y + t0 • v + δ • v := by
          simp [add_smul, add_assoc, add_left_comm, add_comm]
        _ = z + δ • v := by
          simpa [hz_eq, add_assoc, add_comm, add_left_comm] using
            (rfl : y + t0 • v + δ • v = y + t0 • v + δ • v)
    have ht0δIcc : t0 + δ ∈ Set.Icc (0 : ℝ) 1 := by
      refine ⟨?_, ?_⟩
      · linarith [hδnonneg, ht0S.2.1]
      ·
        have h1 : t0 + δ ≤ t0 + (1 - t0) / 2 := by linarith [hδle']
        have h2 : t0 + (1 - t0) / 2 ≤ 1 := by linarith [ht0le1]
        exact le_trans h1 h2
    have ht0δS : t0 + δ ∈ S := by
      have hC' : g (t0 + δ) ∈ C := by simpa [htdir] using hzplusC
      exact ⟨hC', ht0δIcc⟩
    have hcontr : t0 + δ ≤ t0 := ht0max' (t0 + δ) ht0δS
    have ht0δgt : t0 < t0 + δ := by linarith [hδpos]
    exact (lt_irrefl _ (lt_of_lt_of_le ht0δgt hcontr))
  have hzrb : z ∈ euclideanRelativeBoundary n C := by
    have : z ∈ C \ euclideanRelativeInterior n C := ⟨hzC, hz_not_ri⟩
    simpa [euclideanRelativeBoundary_eq_diff_of_isClosed (n := n) (C := C) hCclosed] using this
  exact ⟨z, hzrb, hzseg⟩

/-- A nonempty closed convex set that is not an affine subspace has nonempty relative boundary. -/
lemma euclideanRelativeBoundary_nonempty_of_isClosed_convex_of_not_affine {n : ℕ}
    {C : Set (EuclideanSpace ℝ (Fin n))} (hCclosed : IsClosed C) (hCconv : Convex ℝ C)
    (hCne : C.Nonempty)
    (hC_not_affine :
      ¬ ∃ A : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n)),
        (A : Set (EuclideanSpace ℝ (Fin n))) = C) :
    (euclideanRelativeBoundary n C).Nonempty := by
  classical
  obtain ⟨y, hyri⟩ :=
    (euclideanRelativeInterior_closure_convex_affineSpan n C hCconv).2.2.2.2 hCne
  by_contra hDne
  have hDempty : euclideanRelativeBoundary n C = ∅ := Set.not_nonempty_iff_eq_empty.mp hDne
  have hsubset : (affineSpan ℝ C : Set (EuclideanSpace ℝ (Fin n))) ⊆ C := by
    intro x hxaff
    by_contra hxC
    rcases
        exists_relativeBoundary_mem_openSegment (n := n) (C := C) hCclosed
          (y := y) (x := x) hyri hxaff hxC with ⟨z, hzrb, _hzseg⟩
    have : z ∈ (euclideanRelativeBoundary n C) := hzrb
    simpa [hDempty] using hzrb
  have hCeq :
      (affineSpan ℝ C : Set (EuclideanSpace ℝ (Fin n))) = C :=
    Set.Subset.antisymm hsubset (subset_affineSpan ℝ C)
  exact hC_not_affine ⟨affineSpan ℝ C, hCeq⟩

/-- For a closed convex set with nonempty convex relative boundary, a nonzero linear functional
attains an upper bound on the whole relative boundary and is strictly below it somewhere in the set. -/
lemma exists_supportingHyperplane_of_convex_relativeBoundary {n : ℕ}
    {C : Set (EuclideanSpace ℝ (Fin n))} (hCclosed : IsClosed C) (hCconv : Convex ℝ C)
    (hDconv : Convex ℝ (euclideanRelativeBoundary n C))
    (hDne : (euclideanRelativeBoundary n C).Nonempty) :
    ∃ (f : (EuclideanSpace ℝ (Fin n)) →ₗ[ℝ] ℝ) (a : ℝ),
      f ≠ 0 ∧ (∀ x ∈ C, f x ≤ a) ∧
        (∀ x ∈ euclideanRelativeBoundary n C, f x = a) ∧
          ∃ x0 ∈ C, f x0 < a := by
  classical
  set D : Set (EuclideanSpace ℝ (Fin n)) := euclideanRelativeBoundary n C
  have hDsub : D ⊆ C := by
    intro x hxD
    have hxD' : x ∈ C \ euclideanRelativeInterior n C := by
      simpa [D, euclideanRelativeBoundary_eq_diff_of_isClosed (n := n) (C := C) hCclosed] using hxD
    exact hxD'.1
  have hDdisj : Disjoint D (intrinsicInterior ℝ C) := by
    refine Set.disjoint_left.2 ?_
    intro x hxD hxI
    have hxD' :
        x ∈ C \ euclideanRelativeInterior n C := by
      simpa [D, euclideanRelativeBoundary_eq_diff_of_isClosed (n := n) (C := C) hCclosed] using hxD
    have hxI' : x ∈ euclideanRelativeInterior n C :=
      (intrinsicInterior_subset_euclideanRelativeInterior n C) hxI
    exact hxD'.2 hxI'
  let e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] (Fin n → ℝ) :=
    EuclideanSpace.equiv (ι := Fin n) (𝕜 := ℝ)
  let Cfun : Set (Fin n → ℝ) := e '' C
  let Dfun : Set (Fin n → ℝ) := e '' D
  have hCfunconv : Convex ℝ Cfun := hCconv.linear_image e.toLinearMap
  have hDfunconv : Convex ℝ Dfun := hDconv.linear_image e.toLinearMap
  have hDfunne : Dfun.Nonempty := hDne.image e
  have hDfunsub : Dfun ⊆ Cfun := by
    intro y hy
    rcases hy with ⟨x, hxD, rfl⟩
    exact ⟨x, hDsub hxD, rfl⟩
  have hriCfun : intrinsicInterior ℝ Cfun = e '' intrinsicInterior ℝ C := by
    simpa [Cfun] using (ContinuousLinearEquiv.image_intrinsicInterior (e := e) (s := C))
  have hDfun_disj : Disjoint Dfun (intrinsicInterior ℝ Cfun) := by
    refine Set.disjoint_left.2 ?_
    intro y hyD hyI
    rcases hyD with ⟨x, hxD, rfl⟩
    have hyI' : e x ∈ e '' intrinsicInterior ℝ C := by
      simpa [hriCfun] using hyI
    rcases hyI' with ⟨x', hx'I, hEq⟩
    have hxEq : x = x' := e.injective (by simpa using hEq.symm)
    have hxI : x ∈ intrinsicInterior ℝ C := by simpa [hxEq] using hx'I
    exact (Set.disjoint_left.1 hDdisj) hxD hxI
  obtain ⟨Hfun, hHnontriv, hDfunH⟩ :=
    (IsNontrivialSupportingHyperplane.exists_containing_iff_disjoint_intrinsicInterior (n := n)
        (C := Cfun) (D := Dfun) hCfunconv hDfunne hDfunconv hDfunsub).2 hDfun_disj
  rcases hHnontriv with ⟨hHsupport, hCfunnot⟩
  rcases Rockafellar.IsSupportingHyperplane.exists_strict_dotProduct
      (n := n) (C := Cfun) (H := Hfun) hHsupport hCfunnot with
    ⟨b, β, hb0, hHdef, hC_le, ⟨y0, hy0Cfun, hy0lt⟩⟩
  let f : (EuclideanSpace ℝ (Fin n)) →ₗ[ℝ] ℝ := (dotProductLinear n b) ∘ₗ e.toLinearMap
  have hf0 : f ≠ 0 := by
    intro hf
    have hzero : b ⬝ᵥ b = 0 := by
      have : f (e.symm b) = 0 := by simpa [hf]
      simpa [f, dotProductLinear] using this
    have hb' : b = 0 := (dotProduct_self_eq_zero (v := b)).1 hzero
    exact hb0 hb'
  have hC_le' : ∀ x ∈ C, f x ≤ β := by
    intro x hxC
    have hxCfun : e x ∈ Cfun := ⟨x, hxC, rfl⟩
    have hle : e x ⬝ᵥ b ≤ β := hC_le (e x) hxCfun
    simpa [f, dotProductLinear] using hle
  have hD_eq : ∀ x ∈ D, f x = β := by
    intro x hxD
    have hxH : e x ∈ Hfun := hDfunH ⟨x, hxD, rfl⟩
    have hxEq : e x ⬝ᵥ b = β := by simpa [hHdef] using hxH
    simpa [f, dotProductLinear] using hxEq
  rcases hy0Cfun with ⟨x0, hx0C, rfl⟩
  have hx0lt' : f x0 < β := by
    simpa [f, dotProductLinear] using hy0lt
  refine ⟨f, β, hf0, hC_le', ?_, ⟨x0, hx0C, hx0lt'⟩⟩
  intro x hxD
  exact hD_eq x (by simpa [D] using hxD)

/-- A nonempty closed convex set has nonconvex relative boundary if it is neither an affine
subspace nor the intersection of an affine subspace with a closed halfspace defined by a
nonzero linear functional. -/
lemma not_convex_euclideanRelativeBoundary_of_not_affine_not_closedHalf {n : ℕ}
    {C : Set (EuclideanSpace ℝ (Fin n))} (hCclosed : IsClosed C) (hCconv : Convex ℝ C)
    (hCne : C.Nonempty)
    (hC_not_affine :
      ¬ ∃ A : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n)),
        (A : Set (EuclideanSpace ℝ (Fin n))) = C)
    (hC_not_closedHalf_affine :
      ¬ ∃ (A : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n)))
          (f : (EuclideanSpace ℝ (Fin n)) →ₗ[ℝ] ℝ) (a : ℝ),
          f ≠ 0 ∧ C = (A : Set (EuclideanSpace ℝ (Fin n))) ∩ {x | f x ≤ a}) :
    ¬ Convex ℝ (euclideanRelativeBoundary n C) := by
  classical
  intro hDconv
  have hDne :
      (euclideanRelativeBoundary n C).Nonempty :=
    euclideanRelativeBoundary_nonempty_of_isClosed_convex_of_not_affine (n := n) (C := C)
      hCclosed hCconv hCne hC_not_affine
  obtain ⟨f, a, hf0, hC_le, hD_eq, ⟨x0, hx0C, hx0lt⟩⟩ :=
    exists_supportingHyperplane_of_convex_relativeBoundary (n := n) (C := C) hCclosed hCconv hDconv hDne
  obtain ⟨y0, hy0ri⟩ :=
    (euclideanRelativeInterior_closure_convex_affineSpan n C hCconv).2.2.2.2 hCne
  have hy0C : y0 ∈ C := (euclideanRelativeInterior_subset_closure n C).1 hy0ri
  let y : EuclideanSpace ℝ (Fin n) :=
    (1 - (1 / 2 : ℝ)) • y0 + (1 / 2 : ℝ) • x0
  have hyri : y ∈ euclideanRelativeInterior n C := by
    have hx0cl : x0 ∈ closure C := subset_closure hx0C
    rw [euclideanRelativeInterior_eq_intrinsicInterior] at hy0ri ⊢
    have hweight : 1 - (1 - (1 / 2 : ℝ)) = 1 / 2 := by ring
    simpa only [y, hweight] using
      hCconv.combo_intrinsicInterior_closure_mem_intrinsicInterior hy0ri hx0cl
        (t := 1 - (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  have hfy_lt : f y < a := by
    have hfy0 : f y0 ≤ a := hC_le y0 hy0C
    have hfy :
        f y = (1 - (1 / 2 : ℝ)) * f y0 + (1 / 2 : ℝ) * f x0 := by
      simp [y, map_add, map_smul, mul_add, add_comm, add_left_comm, add_assoc]
    have hhalf : (1 - (2⁻¹ : ℝ)) = (2⁻¹ : ℝ) := by norm_num
    have hfy' :
        f y = (1 / 2 : ℝ) * f y0 + (1 / 2 : ℝ) * f x0 := by
      simpa [hhalf] using hfy
    linarith [hfy', hfy0, hx0lt]
  have hsub :
      (affineSpan ℝ C : Set (EuclideanSpace ℝ (Fin n))) ∩ {x | f x ≤ a} ⊆ C := by
    intro x hx
    by_contra hxC
    have hxaff : x ∈ affineSpan ℝ C := hx.1
    have hxfle : f x ≤ a := hx.2
    rcases
        exists_relativeBoundary_mem_openSegment (n := n) (C := C) hCclosed
          (y := y) (x := x) hyri hxaff hxC with ⟨z, hzrb, hzseg⟩
    rcases hzseg with ⟨s, t, hs, ht, hst, rfl⟩
    have hfz : f (s • y + t • x) = s * f y + t * f x := by
      simp [map_add, map_smul, mul_add, add_comm, add_left_comm, add_assoc]
    have hfz_lt : f (s • y + t • x) < a := by
      calc
        f (s • y + t • x) = s * f y + t * f x := hfz
        _ < s * a + t * a := by
              exact
                add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hfy_lt hs)
                  (mul_le_mul_of_nonneg_left hxfle (le_of_lt ht))
        _ = (s + t) * a := by ring
        _ = a := by simpa [hst]
    have hfz_eq : f (s • y + t • x) = a := by
      exact hD_eq _ hzrb
    have : f (s • y + t • x) < f (s • y + t • x) := by
      simpa [hfz_eq] using hfz_lt
    exact (lt_irrefl _ this)
  have hCeq :
      C = (affineSpan ℝ C : Set (EuclideanSpace ℝ (Fin n))) ∩ {x | f x ≤ a} := by
    refine Set.Subset.antisymm ?_ hsub
    intro x hxC
    exact ⟨subset_affineSpan ℝ C hxC, hC_le x hxC⟩
  exact hC_not_closedHalf_affine ⟨affineSpan ℝ C, f, a, hf0, hCeq⟩

set_option maxHeartbeats 400000 in
/-- If the open segment between two relative boundary points of a closed convex set
meets its relative interior, the line through the endpoints has bounded intersection with the set. -/
lemma isBounded_inter_line_of_relativeBoundary_endpoints {n : ℕ}
    {C : Set (EuclideanSpace ℝ (Fin n))} (hCclosed : IsClosed C) (hCconv : Convex ℝ C)
    {x₁ x₂ : EuclideanSpace ℝ (Fin n)}
    (hx₁rb : x₁ ∈ euclideanRelativeBoundary n C) (hx₂rb : x₂ ∈ euclideanRelativeBoundary n C)
    (hri :
      ∃ y : EuclideanSpace ℝ (Fin n),
        y ∈ euclideanRelativeInterior n C ∧ y ∈ openSegment ℝ x₁ x₂) :
    Bornology.IsBounded
      (((AffineSubspace.mk' x₁ (Submodule.span ℝ {x₂ - x₁}) :
          AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n))) ∩ C) := by
  classical
  rcases hri with ⟨y, hyri, hyseg⟩
  rcases hyseg with ⟨a, b, ha, hb, hab, hy⟩
  have hb1 : b < 1 := by linarith [ha, hab]
  have ha' : a = 1 - b := by linarith [hab]
  set v : EuclideanSpace ℝ (Fin n) := x₂ - x₁
  have hx₁rb' : x₁ ∈ C ∧ x₁ ∉ euclideanRelativeInterior n C := by
    have : x₁ ∈ C \ euclideanRelativeInterior n C := by
      simpa [euclideanRelativeBoundary_eq_diff_of_isClosed (n := n) (C := C) hCclosed] using hx₁rb
    exact this
  have hx₂rb' : x₂ ∈ C ∧ x₂ ∉ euclideanRelativeInterior n C := by
    have : x₂ ∈ C \ euclideanRelativeInterior n C := by
      simpa [euclideanRelativeBoundary_eq_diff_of_isClosed (n := n) (C := C) hCclosed] using hx₂rb
    exact this
  have hyline : y = x₁ + b • v := by
    have hy' : y = AffineMap.lineMap x₁ x₂ b := by
      calc
        y = a • x₁ + b • x₂ := hy.symm
        _ = (1 - b) • x₁ + b • x₂ := by simp [ha']
        _ = AffineMap.lineMap x₁ x₂ b := by
              simp [AffineMap.lineMap_apply_module]
    simpa [AffineMap.lineMap_apply_module', v, add_comm] using hy'
  have hsubset :
      ((AffineSubspace.mk' x₁ (Submodule.span ℝ {x₂ - x₁}) :
          AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n))) ∩ C ⊆
        segment ℝ x₁ x₂ := by
    intro z hz
    rcases hz with ⟨hzM, hzC⟩
    have hzM' : z -ᵥ x₁ ∈ Submodule.span ℝ {v} := by
      simpa [AffineSubspace.mem_mk', v] using hzM
    rcases (Submodule.mem_span_singleton).1 hzM' with ⟨s, hs⟩
    have hzline : z = x₁ + s • v := by
      have hz' : z - x₁ = s • v := by
        simpa [vsub_eq_sub] using hs.symm
      have hz'' : z = s • v + x₁ := (sub_eq_iff_eq_add).1 hz'
      simpa [add_comm] using hz''
    have hcomb (t : ℝ) :
        (1 - t) • y + t • z =
          ((1 - t) + t) • x₁ + ((1 - t) * b + t * s) • v := by
      calc
        (1 - t) • y + t • z
            = (1 - t) • (x₁ + b • v) + t • (x₁ + s • v) := by
                simp [hyline, hzline]
        _ =
            ((1 - t) • x₁ + (1 - t) • (b • v)) + (t • x₁ + t • (s • v)) := by
              simp [smul_add, add_assoc, add_left_comm, add_comm]
        _ =
            ((1 - t) • x₁ + t • x₁) + ((1 - t) • (b • v) + t • (s • v)) := by
              abel
        _ =
            ((1 - t) + t) • x₁ + ((1 - t) * b + t * s) • v := by
              have hx1 : (1 - t) • x₁ + t • x₁ = ((1 - t) + t) • x₁ := by
                simpa [add_smul] using (add_smul (1 - t) t x₁).symm
              have hv :
                  (1 - t) • (b • v) + t • (s • v) =
                    ((1 - t) * b + t * s) • v := by
                calc
                  (1 - t) • (b • v) + t • (s • v)
                      = ((1 - t) * b) • v + (t * s) • v := by
                          simp [smul_smul]
                  _ = ((1 - t) * b + t * s) • v := by
                          simpa [add_smul] using
                            (add_smul ((1 - t) * b) (t * s) v).symm
              simp [hx1, hv]
    have hcomb' (t : ℝ) :
        (1 - t) • y + t • z = x₁ + ((1 - t) * b + t * s) • v := by
      have h1 : (1 - t) + t = 1 := by
        simpa using (sub_add_cancel 1 t)
      simpa [h1] using hcomb t
    have hs0 : 0 ≤ s := by
      by_contra hs0
      have hs0' : s < 0 := lt_of_not_ge hs0
      have hdenpos : 0 < b - s := by linarith [hb, hs0']
      have hden : b - s ≠ 0 := by linarith [hb, hs0']
      set t : ℝ := b / (b - s)
      have ht0 : 0 ≤ t := by
        exact div_nonneg (le_of_lt hb) (le_of_lt hdenpos)
      have ht1 : t < 1 := by
        have h : b < 1 * (b - s) := by linarith [hs0']
        have ht' : b / (b - s) < 1 := (div_lt_iff₀ hdenpos).2 (by simpa using h)
        simpa [t] using ht'
      have hcoef : (1 - t) * b + t * s = 0 := by
        dsimp [t]
        field_simp [hden]
        ring
      have hx1eq : (1 - t) • y + t • z = x₁ := by
        simpa [hcoef] using hcomb' t
      have hzcl : z ∈ closure C := subset_closure hzC
      have hx1ri :
          x₁ ∈ euclideanRelativeInterior n C := by
        have hri' :
            (1 - t) • y + t • z ∈ euclideanRelativeInterior n C := by
          rw [euclideanRelativeInterior_eq_intrinsicInterior] at hyri ⊢
          have hweight : 1 - (1 - t) = t := by ring
          simpa only [hweight] using
            hCconv.combo_intrinsicInterior_closure_mem_intrinsicInterior hyri hzcl
              (t := 1 - t) (sub_pos.mpr ht1) (sub_le_self 1 ht0)
        simpa [hx1eq] using hri'
      exact (hx₁rb'.2 hx1ri).elim
    have hs1 : s ≤ 1 := by
      by_contra hs1
      have hs1' : 1 < s := lt_of_not_ge hs1
      have hdenpos : 0 < s - b := by linarith [hb1, hs1']
      have hden : s - b ≠ 0 := by linarith [hb1, hs1']
      set t : ℝ := (1 - b) / (s - b)
      have ht0 : 0 ≤ t := by
        have : 0 ≤ 1 - b := by linarith [hb1]
        exact div_nonneg this (le_of_lt hdenpos)
      have ht1 : t < 1 := by
        have h : 1 - b < 1 * (s - b) := by linarith [hs1']
        have ht' : (1 - b) / (s - b) < 1 := (div_lt_iff₀ hdenpos).2 (by simpa using h)
        simpa [t] using ht'
      have hcoef : (1 - t) * b + t * s = 1 := by
        dsimp [t]
        field_simp [hden]
        ring
      have hx1v : x₁ + v = x₂ := by
        simpa [v, sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using
          (add_sub_cancel_left x₁ x₂)
      have hx2eq : (1 - t) • y + t • z = x₂ := by
        have htmp : (1 - t) • y + t • z = x₁ + (1 : ℝ) • v := by
          simpa [hcoef] using hcomb' t
        simpa [hx1v] using htmp
      have hzcl : z ∈ closure C := subset_closure hzC
      have hx2ri :
          x₂ ∈ euclideanRelativeInterior n C := by
        have hri' :
            (1 - t) • y + t • z ∈ euclideanRelativeInterior n C := by
          rw [euclideanRelativeInterior_eq_intrinsicInterior] at hyri ⊢
          have hweight : 1 - (1 - t) = t := by ring
          simpa only [hweight] using
            hCconv.combo_intrinsicInterior_closure_mem_intrinsicInterior hyri hzcl
              (t := 1 - t) (sub_pos.mpr ht1) (sub_le_self 1 ht0)
        simpa [hx2eq] using hri'
      exact (hx₂rb'.2 hx2ri).elim
    have hzlineMap : z = AffineMap.lineMap x₁ x₂ s := by
      have hz' : z = s • v + x₁ := by simpa [add_comm] using hzline
      simpa [AffineMap.lineMap_apply_module', v] using hz'
    refine ⟨1 - s, s, ?_, ?_, ?_, ?_⟩
    · linarith [hs1]
    · exact hs0
    · linarith
    · have : AffineMap.lineMap x₁ x₂ s = z := hzlineMap.symm
      simpa [AffineMap.lineMap_apply_module] using this
  exact (isBounded_segment (n := n) x₁ x₂).subset hsubset

set_option maxHeartbeats 400000 in
/-- Let `C` be closed and convex and let `M ∩ C` be nonempty and bounded. If the directions
of `M` and the affine span of `C` share a nonzero vector, each relative interior point
of `C` lies on a closed segment joining two relative boundary points. -/
lemma exists_boundary_segment_of_bounded_parallel_slice {n : ℕ}
    {C : Set (EuclideanSpace ℝ (Fin n))} (hCclosed : IsClosed C) (hCconv : Convex ℝ C)
    (M : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n)))
    (hMbdd :
      Bornology.IsBounded ((M : Set (EuclideanSpace ℝ (Fin n))) ∩ C))
    (hMne : ((M : Set (EuclideanSpace ℝ (Fin n))) ∩ C).Nonempty)
    (hv :
      ∃ v : EuclideanSpace ℝ (Fin n),
        v ≠ 0 ∧ v ∈ M.direction ∧ v ∈ (affineSpan ℝ C).direction) :
    ∀ ⦃x : EuclideanSpace ℝ (Fin n)⦄,
      x ∈ euclideanRelativeInterior n C →
        ∃ y z : EuclideanSpace ℝ (Fin n),
          y ∈ euclideanRelativeBoundary n C ∧ z ∈ euclideanRelativeBoundary n C ∧
            x ∈ segment ℝ y z := by
  classical
  intro x hxri
  rcases hv with ⟨v, hv0, hvM, hvA⟩
  let Mx : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n)) := AffineSubspace.mk' x M.direction
  have hMx_bdd :
      Bornology.IsBounded ((Mx : Set (EuclideanSpace ℝ (Fin n))) ∩ C) := by
    have hdir : Mx.direction = M.direction := by
      simp [Mx]
    exact
      bounded_inter_of_parallel_affine (n := n) (C := C) hCclosed hCconv M hMne hMbdd Mx hdir
  let Lx : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n)) :=
    AffineSubspace.mk' x (Submodule.span ℝ ({v} : Set (EuclideanSpace ℝ (Fin n))))
  have hLx_subset : (Lx : Set (EuclideanSpace ℝ (Fin n))) ⊆ (Mx : Set (EuclideanSpace ℝ (Fin n))) := by
    intro y hy
    have hy' : y -ᵥ x ∈ Submodule.span ℝ ({v} : Set (EuclideanSpace ℝ (Fin n))) := by
      simpa [Lx] using hy
    have hspan_le :
        Submodule.span ℝ ({v} : Set (EuclideanSpace ℝ (Fin n))) ≤ M.direction := by
      intro w hw
      rcases (Submodule.mem_span_singleton).1 hw with ⟨r, rfl⟩
      exact M.direction.smul_mem r hvM
    have : y -ᵥ x ∈ M.direction := hspan_le hy'
    simpa [Mx] using this
  have hLx_bdd :
      Bornology.IsBounded ((Lx : Set (EuclideanSpace ℝ (Fin n))) ∩ C) := by
    refine hMx_bdd.subset ?_
    intro y hy
    exact ⟨hLx_subset hy.1, hy.2⟩
  have hxC : x ∈ C := by
    exact (euclideanRelativeInterior_subset_closure n C).1 hxri
  have hxLx : x ∈ (Lx : Set (EuclideanSpace ℝ (Fin n))) := by
    simp [Lx]
  let K : Set (EuclideanSpace ℝ (Fin n)) := (Lx : Set (EuclideanSpace ℝ (Fin n))) ∩ C
  have hKne : K.Nonempty := ⟨x, ⟨hxLx, hxC⟩⟩
  have hKclosed : IsClosed K := by
    have hLxclosed : IsClosed (Lx : Set (EuclideanSpace ℝ (Fin n))) := by
      simpa using (AffineSubspace.closed_of_finiteDimensional (s := Lx))
    exact hLxclosed.inter hCclosed
  have hKcompact : IsCompact K := (Metric.isCompact_iff_isClosed_bounded).2 ⟨hKclosed, hLx_bdd⟩
  let f : EuclideanSpace ℝ (Fin n) → ℝ := fun p => inner ℝ p v
  have hfcont : Continuous f := by
    have h1 : Continuous (fun p : EuclideanSpace ℝ (Fin n) => p) := continuous_id
    have h2 : Continuous (fun _ : EuclideanSpace ℝ (Fin n) => v) := continuous_const
    simpa [f] using (Continuous.inner h1 h2)
  have hfcontOn : ContinuousOn f K := hfcont.continuousOn
  obtain ⟨y, hyK, hymin⟩ := hKcompact.exists_isMinOn hKne hfcontOn
  obtain ⟨z, hzK, hzmax⟩ := hKcompact.exists_isMaxOn hKne hfcontOn
  have hyLx : y ∈ (Lx : Set (EuclideanSpace ℝ (Fin n))) := hyK.1
  have hzLx : z ∈ (Lx : Set (EuclideanSpace ℝ (Fin n))) := hzK.1
  rcases (Submodule.mem_span_singleton).1 (by simpa [Lx] using hyLx) with ⟨ty, hty⟩
  rcases (Submodule.mem_span_singleton).1 (by simpa [Lx] using hzLx) with ⟨tz, htz⟩
  have hy_eq : y = x + ty • v := by
    have : y - x = ty • v := by
      simpa [vsub_eq_sub] using hty.symm
    have : y = ty • v + x := (sub_eq_iff_eq_add).1 this
    simpa [add_comm] using this
  have hz_eq : z = x + tz • v := by
    have : z - x = tz • v := by
      simpa [vsub_eq_sub] using htz.symm
    have : z = tz • v + x := (sub_eq_iff_eq_add).1 this
    simpa [add_comm] using this
  have hvinner : 0 < inner ℝ v v := by
    have hnonneg : 0 ≤ inner ℝ v v := by
      have : 0 ≤ ‖v‖ ^ 2 := by nlinarith
      simpa [real_inner_self_eq_norm_sq] using this
    have hneq : inner ℝ v v ≠ 0 := by
      intro h
      apply hv0
      exact (inner_self_eq_zero).1 h
    exact lt_of_le_of_ne hnonneg (Ne.symm hneq)
  have hxK : x ∈ K := ⟨hxLx, hxC⟩
  have hymin' : ∀ p ∈ K, f y ≤ f p := (isMinOn_iff).1 hymin
  have hzmax' : ∀ p ∈ K, f p ≤ f z := (isMaxOn_iff).1 hzmax
  have hy_le : f y ≤ f x := hymin' x hxK
  have hz_ge : f x ≤ f z := hzmax' x hxK
  have hfy : f y = f x + ty * inner ℝ v v := by
    simp [f, hy_eq, inner_add_left, inner_smul_left, inner_smul_right, mul_comm, mul_left_comm,
      mul_assoc, add_comm, add_left_comm, add_assoc]
  have hfz : f z = f x + tz * inner ℝ v v := by
    simp [f, hz_eq, inner_add_left, inner_smul_left, inner_smul_right, mul_comm, mul_left_comm,
      mul_assoc, add_comm, add_left_comm, add_assoc]
  have hty_le : ty ≤ 0 := by
    nlinarith [hy_le, hfy, hvinner]
  have htz_ge : 0 ≤ tz := by
    nlinarith [hz_ge, hfz, hvinner]
  rcases
      exists_add_sub_mem_of_mem_ri_of_mem_direction (n := n) (C := C)
        (x := x) (v := v) hxri hvA with ⟨ε, hεpos, hxplus, hxminus⟩
  have hxplusLx : x + ε • v ∈ (Lx : Set (EuclideanSpace ℝ (Fin n))) := by
    have hdir : ε • v ∈ Lx.direction := by
      have : ε • v ∈ Submodule.span ℝ ({v} : Set (EuclideanSpace ℝ (Fin n))) :=
        (Submodule.span ℝ ({v} : Set (EuclideanSpace ℝ (Fin n)))).smul_mem ε
          (Submodule.subset_span (by simp))
      simpa [Lx] using this
    have hx' : (ε • v) +ᵥ x ∈ Lx :=
      AffineSubspace.vadd_mem_of_mem_direction (s := Lx) hdir hxLx
    simpa [vadd_eq_add, add_comm] using hx'
  have hxminusLx : x - ε • v ∈ (Lx : Set (EuclideanSpace ℝ (Fin n))) := by
    have hdir : (-ε) • v ∈ Lx.direction := by
      have : (-ε) • v ∈ Submodule.span ℝ ({v} : Set (EuclideanSpace ℝ (Fin n))) :=
        (Submodule.span ℝ ({v} : Set (EuclideanSpace ℝ (Fin n)))).smul_mem (-ε)
          (Submodule.subset_span (by simp))
      simpa [Lx] using this
    have hx' : (-ε) • v +ᵥ x ∈ Lx :=
      AffineSubspace.vadd_mem_of_mem_direction (s := Lx) hdir hxLx
    simpa [vadd_eq_add, add_comm, sub_eq_add_neg] using hx'
  have hxplusK : x + ε • v ∈ K := ⟨hxplusLx, hxplus⟩
  have hxminusK : x - ε • v ∈ K := ⟨hxminusLx, hxminus⟩
  have hty_lt : ty < 0 := by
    have hmin' : f y ≤ f (x - ε • v) := hymin' (x - ε • v) hxminusK
    have hfxminus : f (x - ε • v) = f x - ε * inner ℝ v v := by
      simp [f, inner_add_left, inner_smul_left, inner_smul_right, mul_comm, mul_left_comm,
        mul_assoc, add_comm, add_left_comm, add_assoc, sub_eq_add_neg]
    nlinarith [hmin', hfy, hfxminus, hvinner, hεpos]
  have htz_gt : 0 < tz := by
    have hmax' : f (x + ε • v) ≤ f z := hzmax' (x + ε • v) hxplusK
    have hfxplus : f (x + ε • v) = f x + ε * inner ℝ v v := by
      simp [f, inner_add_left, inner_smul_left, inner_smul_right, mul_comm, mul_left_comm,
        mul_assoc, add_comm, add_left_comm, add_assoc]
    nlinarith [hmax', hfz, hfxplus, hvinner, hεpos]
  set lam : ℝ := (-ty) / (tz - ty)
  have hden : 0 < tz - ty := by linarith [hty_lt, htz_gt]
  have hlam0 : 0 ≤ lam := by
    have : 0 ≤ -ty := by linarith [hty_le]
    exact div_nonneg this (le_of_lt hden)
  have hlam1 : lam ≤ 1 := by
    have h : -ty ≤ (1 : ℝ) * (tz - ty) := by linarith [htz_ge]
    have h' : (-ty) / (tz - ty) ≤ (1 : ℝ) := (div_le_iff₀ hden).2 (by simpa using h)
    simpa [lam] using h'
  have hcoeff : (1 - lam) * ty + lam * tz = 0 := by
    have hden_ne : tz - ty ≠ 0 := by linarith [hty_lt, htz_gt]
    have hlam : lam * (tz - ty) = -ty := by
      dsimp [lam]
      field_simp [hden_ne]
    calc
      (1 - lam) * ty + lam * tz = ty + lam * (tz - ty) := by ring
      _ = ty + (-ty) := by simp [hlam]
      _ = 0 := by ring
  have hxseg : x ∈ segment ℝ y z := by
    refine ⟨1 - lam, lam, ?_, ?_, ?_, ?_⟩
    · linarith [hlam1]
    · exact hlam0
    · linarith
    ·
      have hxeq : (1 - lam) • y + lam • z = x + ((1 - lam) * ty + lam * tz) • v := by
        calc
          (1 - lam) • y + lam • z
              = (1 - lam) • (x + ty • v) + lam • (x + tz • v) := by
                  simp [hy_eq, hz_eq]
          _ =
              ((1 - lam) • x + (1 - lam) • (ty • v)) +
                (lam • x + lam • (tz • v)) := by
                  simp [smul_add, add_assoc, add_left_comm, add_comm]
          _ =
              ((1 - lam) • x + lam • x) +
                ((1 - lam) • (ty • v) + lam • (tz • v)) := by
                  abel
          _ = ((1 - lam + lam) • x) + (((1 - lam) * ty + lam * tz) • v) := by
                have hx :
                    (1 - lam) • x + lam • x = (1 - lam + lam) • x := by
                  simpa [add_smul] using (add_smul (1 - lam) lam x).symm
                have hv :
                    (1 - lam) • (ty • v) + lam • (tz • v) =
                      ((1 - lam) * ty + lam * tz) • v := by
                  calc
                    (1 - lam) • (ty • v) + lam • (tz • v)
                        = ((1 - lam) * ty) • v + (lam * tz) • v := by
                            simp [smul_smul, mul_comm, mul_left_comm, mul_assoc]
                    _ = ((1 - lam) * ty + lam * tz) • v := by
                            simpa [add_smul] using
                              (add_smul ((1 - lam) * ty) (lam * tz) v).symm
                simpa [hx, hv]
          _ = x + ((1 - lam) * ty + lam * tz) • v := by
                simp
      calc
        (1 - lam) • y + lam • z
            = x + ((1 - lam) * ty + lam * tz) • v := hxeq
        _ = x := by
            simpa [hcoeff]
  have hyC : y ∈ C := hyK.2
  have hzC : z ∈ C := hzK.2
  have hy_not_ri : y ∉ euclideanRelativeInterior n C := by
    intro hyri
    rcases
        exists_add_sub_mem_of_mem_ri_of_mem_direction (n := n) (C := C)
          (x := y) (v := v) hyri hvA with ⟨ε', hε'pos, hyplus, hyminus⟩
    have hyminusLx : y - ε' • v ∈ (Lx : Set (EuclideanSpace ℝ (Fin n))) := by
      have hdir : (-ε') • v ∈ Lx.direction := by
        have : (-ε') • v ∈ Submodule.span ℝ ({v} : Set (EuclideanSpace ℝ (Fin n))) :=
          (Submodule.span ℝ ({v} : Set (EuclideanSpace ℝ (Fin n)))).smul_mem (-ε')
            (Submodule.subset_span (by simp))
        simpa [Lx] using this
      have hy' : (-ε') • v +ᵥ y ∈ Lx :=
        AffineSubspace.vadd_mem_of_mem_direction (s := Lx) hdir hyLx
      simpa [vadd_eq_add, add_comm, sub_eq_add_neg] using hy'
    have hyminusK : y - ε' • v ∈ K := ⟨hyminusLx, hyminus⟩
    have hmin' : f y ≤ f (y - ε' • v) := hymin' (y - ε' • v) hyminusK
    have hfyminus : f (y - ε' • v) = f y - ε' * inner ℝ v v := by
      simp [f, inner_add_left, inner_smul_left, inner_smul_right, mul_comm, mul_left_comm,
        mul_assoc, add_comm, add_left_comm, add_assoc, sub_eq_add_neg]
    nlinarith [hmin', hfyminus, hvinner, hε'pos]
  have hz_not_ri : z ∉ euclideanRelativeInterior n C := by
    intro hzri
    rcases
        exists_add_sub_mem_of_mem_ri_of_mem_direction (n := n) (C := C)
          (x := z) (v := v) hzri hvA with ⟨ε', hε'pos, hzplus, hzminus⟩
    have hzplusLx : z + ε' • v ∈ (Lx : Set (EuclideanSpace ℝ (Fin n))) := by
      have hdir : ε' • v ∈ Lx.direction := by
        have : ε' • v ∈ Submodule.span ℝ ({v} : Set (EuclideanSpace ℝ (Fin n))) :=
          (Submodule.span ℝ ({v} : Set (EuclideanSpace ℝ (Fin n)))).smul_mem ε'
            (Submodule.subset_span (by simp))
        simpa [Lx] using this
      have hz' : ε' • v +ᵥ z ∈ Lx :=
        AffineSubspace.vadd_mem_of_mem_direction (s := Lx) hdir hzLx
      simpa [vadd_eq_add, add_comm] using hz'
    have hzplusK : z + ε' • v ∈ K := ⟨hzplusLx, hzplus⟩
    have hmax' : f (z + ε' • v) ≤ f z := hzmax' (z + ε' • v) hzplusK
    have hfzplus : f (z + ε' • v) = f z + ε' * inner ℝ v v := by
      simp [f, inner_add_left, inner_smul_left, inner_smul_right, mul_comm, mul_left_comm,
        mul_assoc, add_comm, add_left_comm, add_assoc]
    nlinarith [hmax', hfzplus, hvinner, hε'pos]
  have hyrb : y ∈ euclideanRelativeBoundary n C := by
    have : y ∈ C \ euclideanRelativeInterior n C := ⟨hyC, hy_not_ri⟩
    simpa [euclideanRelativeBoundary_eq_diff_of_isClosed (n := n) (C := C) hCclosed] using this
  have hzrb : z ∈ euclideanRelativeBoundary n C := by
    have : z ∈ C \ euclideanRelativeInterior n C := ⟨hzC, hz_not_ri⟩
    simpa [euclideanRelativeBoundary_eq_diff_of_isClosed (n := n) (C := C) hCclosed] using this
  exact ⟨y, z, hyrb, hzrb, hxseg⟩

/-- Every relative interior point of a closed convex set lies on a closed segment joining two
relative boundary points if the set is neither an affine subspace nor the intersection of
an affine subspace with a closed halfspace defined by a nonzero linear functional. -/
theorem exists_boundary_segment_of_mem_relativeInterior
    {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))} (hCclosed : IsClosed C) (hCconv : Convex ℝ C)
    (hC_not_affine :
      ¬ ∃ A : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n)), (A : Set (EuclideanSpace ℝ (Fin n))) = C)
    (hC_not_closedHalf_affine :
      ¬ ∃ (A : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n)))
          (f : (EuclideanSpace ℝ (Fin n)) →ₗ[ℝ] ℝ) (a : ℝ),
          f ≠ 0 ∧ C = (A : Set (EuclideanSpace ℝ (Fin n))) ∩ {x | f x ≤ a}) :
    ∀ ⦃x : EuclideanSpace ℝ (Fin n)⦄,
      x ∈ euclideanRelativeInterior n C →
        ∃ y z : EuclideanSpace ℝ (Fin n),
          y ∈ euclideanRelativeBoundary n C ∧ z ∈ euclideanRelativeBoundary n C ∧ x ∈ segment ℝ y z := by
  intro x hxri
  have hCne : C.Nonempty := by
    exact ⟨x, (euclideanRelativeInterior_subset_closure n C).1 hxri⟩
  have hnotconv :
      ¬ Convex ℝ (euclideanRelativeBoundary n C) :=
    not_convex_euclideanRelativeBoundary_of_not_affine_not_closedHalf (n := n) (C := C)
      hCclosed hCconv hCne hC_not_affine hC_not_closedHalf_affine
  obtain ⟨x₁, x₂, hx₁rb, hx₂rb, hx₁x₂, y, hyri, hyseg⟩ :=
    exists_two_rb_points_with_ri_point_on_openSegment (n := n) (C := C) hCclosed hCconv hnotconv
  let M : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n)) :=
    AffineSubspace.mk' x₁ (Submodule.span ℝ {x₂ - x₁})
  have hMbdd :
      Bornology.IsBounded ((M : Set (EuclideanSpace ℝ (Fin n))) ∩ C) := by
    exact
      isBounded_inter_line_of_relativeBoundary_endpoints (n := n) (C := C) hCclosed hCconv
        hx₁rb hx₂rb ⟨y, hyri, hyseg⟩
  have hx₁C : x₁ ∈ C := by
    have : x₁ ∈ C \ euclideanRelativeInterior n C := by
      simpa [euclideanRelativeBoundary_eq_diff_of_isClosed (n := n) (C := C) hCclosed] using hx₁rb
    exact this.1
  have hx₂C : x₂ ∈ C := by
    have : x₂ ∈ C \ euclideanRelativeInterior n C := by
      simpa [euclideanRelativeBoundary_eq_diff_of_isClosed (n := n) (C := C) hCclosed] using hx₂rb
    exact this.1
  have hMne : ((M : Set (EuclideanSpace ℝ (Fin n))) ∩ C).Nonempty := by
    have hx₁M : x₁ ∈ (M : Set (EuclideanSpace ℝ (Fin n))) := by
      simp [M]
    exact ⟨x₁, hx₁M, hx₁C⟩
  have hv :
      ∃ v : EuclideanSpace ℝ (Fin n),
        v ≠ 0 ∧ v ∈ M.direction ∧ v ∈ (affineSpan ℝ C).direction := by
    refine ⟨x₂ - x₁, ?_, ?_, ?_⟩
    · intro hzero
      apply hx₁x₂
      exact (sub_eq_zero.mp hzero).symm
    ·
      have : x₂ - x₁ ∈ Submodule.span ℝ ({x₂ - x₁} : Set (EuclideanSpace ℝ (Fin n))) :=
        Submodule.subset_span (by simp)
      simpa [M] using this
    ·
      have hx₁A : x₁ ∈ affineSpan ℝ C := (subset_affineSpan (k := ℝ) (s := C)) hx₁C
      have hx₂A : x₂ ∈ affineSpan ℝ C := (subset_affineSpan (k := ℝ) (s := C)) hx₂C
      have hvsub : x₂ -ᵥ x₁ ∈ (affineSpan ℝ C).direction :=
        (affineSpan ℝ C).vsub_mem_direction hx₂A hx₁A
      simpa [vsub_eq_sub] using hvsub
  exact
    exists_boundary_segment_of_bounded_parallel_slice (n := n) (C := C)
      hCclosed hCconv M hMbdd hMne hv hxri
