/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.IntegerProgramming.LatticeFree.QuotientPolyhedrality

/-!
# Lattice points in the relative interiors of facets

For a bounded full-dimensional maximal free polyhedron with a locally finite
forbidden set, each irredundant facet row has a forbidden point that is tight
on that row and interior to the system with that row removed.

When the recession cone of a full-dimensional maximal lattice-free convex set
equals its lineality space, the bounded quotient gives polyhedrality and
lifts the facet witnesses to lattice points in the relative interiors of the
original facets.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Section 6.2.2.
-/

public section

open Set MeasureTheory
open scoped IntegerVectorNotation Matrix Pointwise

noncomputable section

variable {p : ℕ}

/-- the polyhedron obtained by omitting one row from a finite inequality system. -/
def polyhedronWithoutRow
    {m q : ℕ}
    (A : Matrix (Fin m) (Fin q) ℝ)
    (b : Fin m → ℝ)
    (j : Fin m) : Set (Fin q → ℝ) :=
  {x | ∀ i : Fin m, i ≠ j → Matrix.mulVec A x i ≤ b i}

/-- strict satisfaction of every nonimplicit row other than `j` puts a point in the interior of
`polyhedronWithoutRow A b j` when the original polyhedron is full-dimensional. -/
lemma memInterior_polyhedronWithoutRow_of_strict_nonimplicit
    {m q : ℕ}
    {A : Matrix (Fin m) (Fin q) ℝ}
    {b : Fin m → ℝ}
    {j : Fin m}
    {x : Fin q → ℝ}
    (hfull : affineSpan ℝ (primal_feasible_region A b) = ⊤)
    (hstrict : ∀ i : Fin m, i ≠ j → ¬ is_implicit_equality A b i →
      Matrix.mulVec A x i < b i) :
    x ∈ interior (polyhedronWithoutRow A b j) := by
  classical
  let U : Set (Fin q → ℝ) :=
    {y | ∀ i : Fin m, i ≠ j → ¬ is_implicit_equality A b i →
      Matrix.mulVec A y i < b i}
  have hUOpen : IsOpen U := by
    let V : Fin m → Set (Fin q → ℝ) := fun i ↦
      if i ≠ j ∧ ¬ is_implicit_equality A b i then
        {y : Fin q → ℝ | Matrix.mulVec A y i < b i}
      else Set.univ
    have hUeq :
        U = ⋂ i : Fin m, V i := by
      ext y
      constructor
      · intro hy
        rw [Set.mem_iInter]
        intro i
        dsimp [V]
        split
        · rename_i hi
          exact hy i hi.1 hi.2
        · exact Set.mem_univ y
      · intro hy i hij hiImplicit
        have hyi := Set.mem_iInter.mp hy i
        dsimp [V] at hyi
        rw [ite_eq_left ⟨hij, hiImplicit⟩] at hyi
        exact hyi
    rw [hUeq]
    refine isOpen_iInter_of_finite fun i ↦ ?_
    dsimp [V]
    split_ifs
    · exact isOpen_lt (by continuity) continuous_const
    · exact isOpen_univ
  have hImplicitGlobal (i : Fin m) (hi : is_implicit_equality A b i)
      (y : Fin q → ℝ) : Matrix.mulVec A y i = b i := by
    have hPolySubset :
        primal_feasible_region A b ⊆ {z : Fin q → ℝ | A i ⬝ᵥ z = b i} := by
      intro z hz
      simpa [Matrix.mulVec] using hi hz
    have hSpanSubset :=
      affineSpan_subset_hyperplane_of_subset (c := A i) (δ := b i) hPolySubset
    have hySpan : y ∈ affineSpan ℝ (primal_feasible_region A b) := by
      rw [hfull]
      exact (show y ∈ (⊤ : AffineSubspace ℝ (Fin q → ℝ)) by simp)
    simpa [Matrix.mulVec] using hSpanSubset hySpan
  have hUSubset : U ⊆ polyhedronWithoutRow A b j := by
    intro y hy i hij
    by_cases hi : is_implicit_equality A b i
    · exact (hImplicitGlobal i hi y).le
    · exact (hy i hij hi).le
  -- The strict-row neighborhood is open and lies in the row-deleted polyhedron.
  rw [mem_interior_iff_mem_nhds]
  exact Filter.mem_of_superset (hUOpen.mem_nhds hstrict) hUSubset

/-- an interior point of the row-deleted system that satisfies the omitted row strictly is an
interior point of the full polyhedron. -/
lemma memInterior_polyhedron_of_memInterior_withoutRow_of_row_lt
    {m q : ℕ}
    {A : Matrix (Fin m) (Fin q) ℝ}
    {b : Fin m → ℝ}
    {j : Fin m}
    {x : Fin q → ℝ}
    (hother : x ∈ interior (polyhedronWithoutRow A b j))
    (hrow : Matrix.mulVec A x j < b j) :
    x ∈ interior (primal_feasible_region A b) := by
  let U : Set (Fin q → ℝ) :=
    interior (polyhedronWithoutRow A b j) ∩
      {y : Fin q → ℝ | Matrix.mulVec A y j < b j}
  have hUOpen : IsOpen U :=
    isOpen_interior.inter (isOpen_lt (by continuity) continuous_const)
  have hUSubset : U ⊆ primal_feasible_region A b := by
    intro y hy i
    by_cases hij : i = j
    · subst hij
      exact hy.2.le
    · exact (interior_subset hy.1) i hij
  -- Intersect the two open neighborhoods witnessing the other rows and the omitted row.
  rw [mem_interior_iff_mem_nhds]
  exact Filter.mem_of_superset (hUOpen.mem_nhds ⟨hother, hrow⟩) hUSubset

/-- a point interior to the row-deleted system and tight on the omitted row lies in the intrinsic
interior of the corresponding singleton active face. -/
lemma memIntrinsicInterior_singletonActiveFace_of_memInterior_withoutRow
    {m q : ℕ}
    {A : Matrix (Fin m) (Fin q) ℝ}
    {b : Fin m → ℝ}
    {j : Fin m}
    {x : Fin q → ℝ}
    (hother : x ∈ interior (polyhedronWithoutRow A b j))
    (hrow : Matrix.mulVec A x j = b j) :
    x ∈ intrinsicInterior ℝ
      (active_constraint_face A b ({j} : Set (Fin m))) := by
  let F : Set (Fin q → ℝ) := active_constraint_face A b ({j} : Set (Fin m))
  have hxFace : x ∈ F := by
    refine (mem_active_constraint_face_iff).2 ⟨?_, ?_⟩
    · intro i hi
      have hij : i = j := by simpa using hi
      simpa [hij] using hrow
    · intro i _hi
      by_cases hij : i = j
      · simpa [hij] using hrow.le
      · exact (interior_subset hother) i hij
  have hFaceHyperplane : F ⊆ {y : Fin q → ℝ | A j ⬝ᵥ y = b j} := by
    intro y hy
    have hyRow := (mem_active_constraint_face_iff.mp hy).1 j (by simp)
    simpa [Matrix.mulVec] using hyRow
  have hSpanHyperplane :=
    affineSpan_subset_hyperplane_of_subset (c := A j) (δ := b j) hFaceHyperplane
  let xAff : affineSpan ℝ F := ⟨x, subset_affineSpan ℝ F hxFace⟩
  refine mem_intrinsicInterior.mpr ⟨xAff, ?_, rfl⟩
  let U : Set (affineSpan ℝ F) :=
    ((↑) : affineSpan ℝ F → Fin q → ℝ) ⁻¹'
      interior (polyhedronWithoutRow A b j)
  have hUOpen : IsOpen U := isOpen_interior.preimage continuous_subtype_val
  have hxAffU : xAff ∈ U := hother
  have hUSubset : U ⊆ ((↑) ⁻¹' F : Set (affineSpan ℝ F)) := by
    intro y hy
    have hyRow : A j ⬝ᵥ (y : Fin q → ℝ) = b j := hSpanHyperplane y.property
    refine (mem_active_constraint_face_iff).2 ⟨?_, ?_⟩
    · intro i hi
      have hij : i = j := by simpa using hi
      simpa [Matrix.mulVec, hij] using hyRow
    · intro i _hi
      by_cases hij : i = j
      · simpa [Matrix.mulVec, hij] using hyRow.le
      · exact (interior_subset hy) i hij
  -- Relative openness is witnessed by the ambiently open row-deleted neighborhood.
  rw [mem_interior_iff_mem_nhds]
  exact Filter.mem_of_superset (hUOpen.mem_nhds hxAffU) hUSubset

/-- a finite family of positive real numbers has a common positive strict lower bound. -/
private lemma exists_commonPositiveLowerBound_finset
    {α : Type*}
    (T : Finset α)
    (g : α → ℝ)
    (hg : ∀ x ∈ T, 0 < g x) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ T, δ < g x := by
  classical
  induction T using Finset.induction_on with
  | empty =>
      exact ⟨1, zero_lt_one, by simp⟩
  | insert a T ha ih =>
      have hga : 0 < g a := hg a (by simp)
      have hgT : ∀ x ∈ T, 0 < g x := by
        intro x hx
        exact hg x (by simp [hx])
      rcases ih hgT with ⟨δ, hδ, hδT⟩
      refine ⟨min δ (g a) / 2, by positivity, ?_⟩
      intro x hx
      by_cases hxa : x = a
      · subst x
        have hmin : min δ (g a) ≤ g a := min_le_right _ _
        linarith
      · have hxT : x ∈ T := by simpa [hxa] using hx
        have hmin : min δ (g a) ≤ δ := min_le_left _ _
        linarith [hδT x hxT]

/-- a nonzero valid inequality is strict at every interior point of its feasible set. -/
lemma dotProduct_lt_of_memInterior_of_validInequality
    {q : ℕ}
    {P : Set (Fin q → ℝ)}
    {c x : Fin q → ℝ}
    {β : ℝ}
    (hc : c ≠ 0)
    (hvalid : is_valid_inequality P c β)
    (hx : x ∈ interior P) :
    c ⬝ᵥ x < β := by
  have hxLe : c ⬝ᵥ x ≤ β := (is_valid_inequality_iff.mp hvalid) (interior_subset hx)
  apply lt_of_le_of_ne hxLe
  intro hxEq
  rw [mem_interior_iff_mem_nhds] at hx
  rcases Metric.mem_nhds_iff.mp hx with ⟨ε, hεPos, hεSubset⟩
  have hcNormPos : 0 < ‖c‖ := norm_pos_iff.mpr hc
  have hselfNonneg : 0 ≤ c ⬝ᵥ c := by
    unfold dotProduct
    exact Finset.sum_nonneg (fun i _ ↦ mul_self_nonneg (c i))
  have hselfNe : c ⬝ᵥ c ≠ 0 := by
    intro hzero
    exact hc (dotProduct_self_eq_zero.mp hzero)
  have hselfPos : 0 < c ⬝ᵥ c := lt_of_le_of_ne hselfNonneg (Ne.symm hselfNe)
  let a : ℝ := ε / (2 * ‖c‖)
  have haPos : 0 < a := by
    dsimp [a]
    positivity
  have haNorm : ‖a • c‖ < ε := by
    calc
      ‖a • c‖ = |a| * ‖c‖ := norm_smul _ _
      _ = a * ‖c‖ := by rw [abs_of_pos haPos]
      _ = ε / 2 := by
        dsimp [a]
        field_simp [hcNormPos.ne']
      _ < ε := by linarith
  have hperturbedBall : x + a • c ∈ Metric.ball x ε := by
    rw [Metric.mem_ball, dist_eq_norm]
    simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using haNorm
  have hperturbedLe : c ⬝ᵥ (x + a • c) ≤ β :=
    (is_valid_inequality_iff.mp hvalid) (hεSubset hperturbedBall)
  have hperturbedGt : β < c ⬝ᵥ (x + a • c) := by
    rw [dotProduct_add, dotProduct_smul, hxEq, smul_eq_mul]
    nlinarith
  exact (not_lt_of_ge hperturbedLe) hperturbedGt

/-- each irredundant facet row of a bounded full-dimensional maximal-free polyhedron contains a
forbidden point that is tight on that row and interior to the system with that row omitted. -/
lemma boundedMaximalLocallyFiniteFree_singletonFacetContact
    {m q : ℕ}
    {S : Set (Fin q → ℝ)}
    {A : Matrix (Fin m) (Fin q) ℝ}
    {b : Fin m → ℝ}
    (hLocal : ∀ B : Set (Fin q → ℝ), Bornology.IsBounded B → (B ∩ S).Finite)
    (hBounded : Bornology.IsBounded (primal_feasible_region A b))
    (hFull : affineSpan ℝ (primal_feasible_region A b) = ⊤)
    (hMaximal : is_maximal_free_of S (primal_feasible_region A b))
    (j : Fin m)
    (hjRemaining : j ∈ remaining_inequality_indices A b)
    (hjIrredundant : is_irredundant_row A b j) :
    ∃ s : Fin q → ℝ, s ∈ S ∧
      s ∈ interior (polyhedronWithoutRow A b j) ∧
        Matrix.mulVec A s j = b j := by
  classical
  by_contra hNoContact
  push Not at hNoContact
  have hConvex : Convex ℝ (primal_feasible_region A b) := convex_primal_feasible_region A b
  have hInterior : (interior (primal_feasible_region A b)).Nonempty :=
    (Convex.interior_nonempty_iff_affineSpan_eq_top hConvex).2 hFull
  have hNonempty : (primal_feasible_region A b).Nonempty := hInterior.mono interior_subset
  obtain ⟨xhat, hxhatFace, hxhatStrict⟩ :=
    exists_mem_singleton_face_strict_on_other_rows
      A b j hNonempty hjIrredundant
  have hxhatPoly : xhat ∈ primal_feasible_region A b :=
    mem_polyhedron_of_mem_active_constraint_face hxhatFace
  have hxhatRow : Matrix.mulVec A xhat j = b j :=
    (mem_active_constraint_face_iff.mp hxhatFace).1 j (by simp)
  have hxhatOther : xhat ∈ interior (polyhedronWithoutRow A b j) :=
    memInterior_polyhedronWithoutRow_of_strict_nonimplicit hFull hxhatStrict
  have hjNotImplicit : ¬ is_implicit_equality A b j :=
    (mem_remaining_inequality_indices_iff A b j).1 hjRemaining
  have hrowNe : A j ≠ 0 := by
    intro hrowZero
    apply hjNotImplicit
    intro x hx
    have hbZero : b j = 0 := by
      simpa [Matrix.mulVec, hrowZero] using hxhatRow.symm
    simp [Matrix.mulVec, hrowZero, hbZero]
  obtain ⟨R, hRPos, hPolyBall⟩ := hBounded.subset_ball_lt 0 0
  let C : Set (Fin q → ℝ) :=
    primal_feasible_region (coordinateBoxMatrix q) (fun _ ↦ R)
  have hBallSubsetC : Metric.ball (0 : Fin q → ℝ) R ⊆ C := by
    intro x hx
    apply mem_coordinateBoxPolyhedron_iff.mpr
    intro i
    have hxi : |x i| < R :=
      (norm_le_pi_norm x i).trans_lt (by
        simpa [Metric.mem_ball, dist_zero_right] using hx)
    exact ⟨(abs_lt.mp hxi).1.le, (abs_lt.mp hxi).2.le⟩
  have hPolySubsetInteriorC : primal_feasible_region A b ⊆ interior C := by
    intro x hx
    rw [mem_interior_iff_mem_nhds]
    exact Filter.mem_of_superset
      (Metric.isOpen_ball.mem_nhds (hPolyBall hx)) hBallSubsetC
  have hCBounded : Bornology.IsBounded C :=
    coordinateBoxPolyhedron_isBounded hRPos.le
  have hFinite : (C ∩ S).Finite := hLocal C hCBounded
  let T : Finset (Fin q → ℝ) := hFinite.toFinset
  have hTmem (s : Fin q → ℝ) : s ∈ T ↔ s ∈ C ∩ S := hFinite.mem_toFinset
  let G : Finset (Fin q → ℝ) :=
    T.filter fun s ↦ s ∈ interior (polyhedronWithoutRow A b j)
  have hGapPos (s : Fin q → ℝ) (hsG : s ∈ G) :
      0 < Matrix.mulVec A s j - b j := by
    have hsT : s ∈ T := (Finset.mem_filter.mp hsG).1
    have hsS : s ∈ S := ((hTmem s).mp hsT).2
    have hsOther : s ∈ interior (polyhedronWithoutRow A b j) :=
      (Finset.mem_filter.mp hsG).2
    have hsNotInterior : s ∉ interior (primal_feasible_region A b) :=
      is_free_of.not_mem_interior (is_maximal_free_of.free hMaximal) hsS
    have hnotLt : ¬ Matrix.mulVec A s j < b j := by
      intro hsLt
      exact hsNotInterior
        (memInterior_polyhedron_of_memInterior_withoutRow_of_row_lt hsOther hsLt)
    have hnotEq : Matrix.mulVec A s j ≠ b j := by
      intro hsEq
      exact hNoContact s hsS hsOther hsEq
    exact sub_pos.mpr (lt_of_le_of_ne (not_lt.mp hnotLt) (Ne.symm hnotEq))
  obtain ⟨δ, hδPos, hδGap⟩ :=
    exists_commonPositiveLowerBound_finset G
      (fun s ↦ Matrix.mulVec A s j - b j) hGapPos
  let bRelaxed : Fin m → ℝ := Function.update b j (b j + δ)
  let PRelaxed : Set (Fin q → ℝ) := C ∩ primal_feasible_region A bRelaxed
  have hPolySubsetRelaxed : primal_feasible_region A b ⊆ PRelaxed := by
    intro x hx
    refine ⟨interior_subset (hPolySubsetInteriorC hx), ?_⟩
    intro i
    by_cases hij : i = j
    · rw [hij]
      simp [bRelaxed]
      exact (hx j).trans (le_add_of_nonneg_right hδPos.le)
    · simpa [bRelaxed, hij] using hx i
  have hRelaxedConvex : Convex ℝ PRelaxed := by
    exact (convex_primal_feasible_region _ _).inter (convex_primal_feasible_region _ _)
  rcases hjIrredundant with ⟨y, hyOther, hyRow⟩
  let d : Fin q → ℝ := y - xhat
  let gap : ℝ := Matrix.mulVec A y j - b j
  let margin : ℝ := R - ‖xhat‖
  have hgapPos : 0 < gap := sub_pos.mpr hyRow
  have hdNe : d ≠ 0 := by
    intro hdZero
    have hyEq : y = xhat := sub_eq_zero.mp hdZero
    rw [hyEq, hxhatRow] at hyRow
    exact (lt_irrefl _ hyRow)
  have hdNormPos : 0 < ‖d‖ := norm_pos_iff.mpr hdNe
  have hmarginPos : 0 < margin := by
    have hxhatBall := hPolyBall hxhatPoly
    simpa [margin, Metric.mem_ball, dist_zero_right] using hxhatBall
  let bound : ℝ := min 1 (min (δ / gap) (margin / ‖d‖))
  let t : ℝ := bound / 2
  have hboundPos : 0 < bound := by
    dsimp [bound]
    exact lt_min zero_lt_one (lt_min (div_pos hδPos hgapPos) (div_pos hmarginPos hdNormPos))
  have htPos : 0 < t := by
    dsimp [t]
    positivity
  have htLtBound : t < bound := by
    dsimp [t]
    linarith
  have htLtOne : t < 1 := htLtBound.trans_le (min_le_left _ _)
  have htGap : t * gap < δ := by
    have ht : t < δ / gap :=
      htLtBound.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    exact (lt_div_iff₀ hgapPos).mp ht
  have htNorm : t * ‖d‖ < margin := by
    have ht : t < margin / ‖d‖ :=
      htLtBound.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    exact (lt_div_iff₀ hdNormPos).mp ht
  let yout : Fin q → ℝ := xhat + t • d
  have hyoutBall : yout ∈ Metric.ball (0 : Fin q → ℝ) R := by
    have hnorm : ‖yout‖ ≤ ‖xhat‖ + t * ‖d‖ := by
      calc
        ‖yout‖ ≤ ‖xhat‖ + ‖t • d‖ := norm_add_le _ _
        _ = ‖xhat‖ + t * ‖d‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos htPos]
    rw [Metric.mem_ball, dist_zero_right]
    dsimp [margin] at htNorm
    linarith
  have hyoutRelaxedRows : yout ∈ primal_feasible_region A bRelaxed := by
    intro i
    by_cases hij : i = j
    · rw [hij]
      have hrowFormula : Matrix.mulVec A yout j = b j + t * gap := by
        dsimp [yout, d, gap]
        simp only [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_sub,
          Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
        rw [hxhatRow]
      rw [hrowFormula]
      simpa [bRelaxed] using htGap.le
    · have hxhatLe := hxhatPoly i
      have hyLe := hyOther i hij
      have hrowFormula :
          Matrix.mulVec A yout i =
            (1 - t) * Matrix.mulVec A xhat i + t * Matrix.mulVec A y i := by
        dsimp [yout, d]
        simp only [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_sub,
          Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
        ring
      rw [hrowFormula]
      have htNonneg : 0 ≤ t := htPos.le
      have honeNonneg : 0 ≤ 1 - t := sub_nonneg.mpr htLtOne.le
      have hle := add_le_add
        (mul_le_mul_of_nonneg_left hxhatLe honeNonneg)
        (mul_le_mul_of_nonneg_left hyLe htNonneg)
      simpa [bRelaxed, hij, ← add_mul] using hle
  have hyoutRelaxed : yout ∈ PRelaxed :=
    ⟨hBallSubsetC hyoutBall, hyoutRelaxedRows⟩
  have hyoutNotPoly : yout ∉ primal_feasible_region A b := by
    intro hyoutPoly
    have hrowFormula : Matrix.mulVec A yout j = b j + t * gap := by
      dsimp [yout, d, gap]
      simp only [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_sub,
        Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      rw [hxhatRow]
    have hyoutLe := hyoutPoly j
    rw [hrowFormula] at hyoutLe
    nlinarith
  have hRelaxedNotFree : ¬ is_free_of S PRelaxed := by
    intro hFree
    have hEq : PRelaxed = primal_feasible_region A b :=
      is_maximal_free_of.eq_of_subset hMaximal hPolySubsetRelaxed hRelaxedConvex hFree
    exact hyoutNotPoly (by rwa [← hEq])
  rw [is_free_of_iff] at hRelaxedNotFree
  push Not at hRelaxedNotFree
  rcases hRelaxedNotFree with ⟨s, hsS, hsInterior⟩
  have hsRelaxed : s ∈ PRelaxed := interior_subset hsInterior
  have hsT : s ∈ T := (hTmem s).mpr ⟨hsRelaxed.1, hsS⟩
  have hRelaxedSubsetOther : PRelaxed ⊆ polyhedronWithoutRow A b j := by
    intro x hx i hij
    have hxi := hx.2 i
    simpa [bRelaxed, hij] using hxi
  have hsOther : s ∈ interior (polyhedronWithoutRow A b j) :=
    interior_mono hRelaxedSubsetOther hsInterior
  have hsG : s ∈ G := Finset.mem_filter.mpr ⟨hsT, hsOther⟩
  have hsmallGap : δ < Matrix.mulVec A s j - b j := hδGap s hsG
  have hRelaxedValid : is_valid_inequality PRelaxed (A j) (b j + δ) := by
    rw [is_valid_inequality_iff]
    intro x hx
    have hxj := hx.2 j
    simpa [Matrix.mulVec, bRelaxed] using hxj
  have hsRowLt : Matrix.mulVec A s j < b j + δ := by
    simpa [Matrix.mulVec] using
      dotProduct_lt_of_memInterior_of_validInequality hrowNe hRelaxedValid hsInterior
  linarith

/-- matrix multiplication by `LinearMap.toMatrix' f` computes row functionals after applying `f`. -/
lemma matrixMulVec_comp_linearMap
    {m n q : ℕ}
    (A : Matrix (Fin m) (Fin q) ℝ)
    (f : (Fin n → ℝ) →ₗ[ℝ] (Fin q → ℝ))
    (x : Fin n → ℝ) :
    Matrix.mulVec (A * LinearMap.toMatrix' f) x = Matrix.mulVec A (f x) := by
  -- Normalize the composite matrix action before any rowwise reasoning.
  rw [← Matrix.mulVec_mulVec, LinearMap.toMatrix'_mulVec]

/-- pulling back a finite inequality system along a linear map composes its matrix with that map. -/
lemma polyhedron_preimage_linearMap_eq
    {m n q : ℕ}
    (A : Matrix (Fin m) (Fin q) ℝ)
    (b : Fin m → ℝ)
    (f : (Fin n → ℝ) →ₗ[ℝ] (Fin q → ℝ)) :
    f ⁻¹' primal_feasible_region A b =
      primal_feasible_region (A * LinearMap.toMatrix' f) b := by
  -- The two systems have identical row values after the matrix-composition normalization.
  ext x
  simp only [Set.mem_preimage, mem_primal_feasible_region_iff]
  rw [matrixMulVec_comp_linearMap]

/-- deleting a row commutes with pulling a finite inequality system back along a linear map. -/
lemma polyhedronWithoutRow_preimage_linearMap_eq
    {m n q : ℕ}
    (A : Matrix (Fin m) (Fin q) ℝ)
    (b : Fin m → ℝ)
    (j : Fin m)
    (f : (Fin n → ℝ) →ₗ[ℝ] (Fin q → ℝ)) :
    f ⁻¹' polyhedronWithoutRow A b j =
      polyhedronWithoutRow (A * LinearMap.toMatrix' f) b j := by
  -- Omitting a row does not affect the same rowwise matrix-composition identity.
  ext x
  simp only [Set.mem_preimage, polyhedronWithoutRow, Set.mem_ofPred_eq]
  rw [matrixMulVec_comp_linearMap]

/-- once `recessionCone ℝ K = linealitySpace ℝ K`, the remaining forward
direction reduces to a bounded quotient argument that yields both polyhedrality and facet lattice
witnesses. -/
lemma maximalLatticeFree_polyhedralFacets_of_recessionEqLineality
    {K : Set (Fin p → ℝ)}
    (hfull : affineSpan ℝ K = ⊤)
    (hK : is_maximal_lattice_free K)
    (hrec : recessionCone ℝ K = linealitySpace ℝ K) :
    is_polyhedron K ∧
      ∀ F : Set (Fin p → ℝ), IsFacetOf K F →
        ∃ z : Fin p → ℤ, (Int.cast ∘ z) ∈ intrinsicInterior ℝ F := by
  -- Route correction: the forward implication should now factor through theorem (2) and a bounded
  -- quotient reduction instead of replaying the bounded source proof directly in the theorem body.
  have hconv : Convex ℝ K := is_maximal_lattice_free.convex hK
  have hclosed : IsClosed K := maximalLatticeFree_isClosed hfull hK
  have hqBounded :
      Bornology.IsBounded ((linealityQuotientCoordinateMap K) '' K) :=
    linealityQuotientImage_bounded_of_recessionEqLineality hconv hclosed hrec
  have hqInterface := linealityQuotientImage_maximalProjectedIntegerFree hfull hK
  rcases hqInterface with ⟨hqFull, hqMaximalFree⟩
  let π := linealityQuotientCoordinateMap K
  have hqLocal :
      ∀ B : Set (Fin (Module.finrank ℝ ((Fin p → ℝ) ⧸ linealitySubmodule ℝ K)) → ℝ),
        Bornology.IsBounded B →
          (B ∩ (π '' (ℤ^p : Set (Fin p → ℝ)))).Finite :=
    projectedIntegerVectors_locallyFinite_of_boundedMaximalFree
      π hqBounded hqFull hqMaximalFree
  have hqPoly : is_polyhedron (π '' K) :=
    boundedMaximalLocallyFiniteFree_isPolyhedron hqLocal hqBounded hqFull hqMaximalFree
  refine ⟨isPolyhedron_of_linealityQuotientImage_isPolyhedron hqPoly, ?_⟩
  rcases is_polyhedron_iff.mp hqPoly with ⟨m, A, b, hqPresentation⟩
  rcases exists_equivalent_row_irredundant_representation A b with
    ⟨A', b', hsamePolyhedron, hminimal⟩
  have hqRepresentation : π '' K = primal_feasible_region A' b' :=
    hqPresentation.trans hsamePolyhedron.symm
  let C : Matrix (Fin m) (Fin p) ℝ := A' * LinearMap.toMatrix' π
  have hKRepresentation : K = primal_feasible_region C b' := by
    -- Pull the minimal quotient presentation back through the saturated quotient map.
    calc
      K = π ⁻¹' (π '' K) := (linealityQuotientImage_preimage_eq (K := K)).symm
      _ = π ⁻¹' primal_feasible_region A' b' :=
        congrArg (fun Q : Set _ ↦ π ⁻¹' Q) hqRepresentation
      _ = primal_feasible_region C b' := by
        simpa [C] using polyhedron_preimage_linearMap_eq A' b' π
  have hqPresentedBounded : Bornology.IsBounded (primal_feasible_region A' b') := by
    rwa [← hqRepresentation]
  have hqPresentedFull : affineSpan ℝ (primal_feasible_region A' b') = ⊤ := by
    rwa [← hqRepresentation]
  have hqPresentedMaximal :
      is_maximal_free_of (π '' (ℤ^p : Set (Fin p → ℝ)))
        (primal_feasible_region A' b') := by
    rwa [← hqRepresentation]
  have hπSurjective : Function.Surjective π :=
    (linealityQuotientImage_interface hconv hclosed).1
  have hπOpen : IsOpenMap π :=
    LinearMap.isOpenMap_of_finiteDimensional π hπSurjective
  have hπContinuous : Continuous π := LinearMap.continuous_of_finiteDimensional π
  intro F hF
  have hFPresented : IsFacetOf (primal_feasible_region C b') F := by
    rwa [← hKRepresentation]
  rcases isFacetOf_iff.mp hFPresented with
    ⟨hFNonempty, hFExposed, hFCodimension⟩
  have hPresentedNonempty : (primal_feasible_region C b').Nonempty :=
    hFNonempty.mono hFExposed.subset
  have hFFacet : is_facet (primal_feasible_region C b') F :=
    (is_facet_iff_nonempty_finrank_direction_affineSpan_add_one_eq
      C b' hPresentedNonempty F hFExposed).2 ⟨hFNonempty, hFCodimension⟩
  obtain ⟨j, hFRow⟩ :=
    exists_eq_active_constraint_face_singleton_of_is_facet
      C b' hPresentedNonempty F hFFacet
  have hjPulledNotImplicit : ¬ is_implicit_equality C b' j.1 :=
    (mem_remaining_inequality_indices_iff C b' j.1).1 j.2
  have hjQuotientNotImplicit : ¬ is_implicit_equality A' b' j.1 := by
    intro hjImplicit
    apply hjPulledNotImplicit
    intro x hx
    have hxPreimage : x ∈ π ⁻¹' primal_feasible_region A' b' := by
      rw [polyhedron_preimage_linearMap_eq A' b' π]
      simpa [C] using! hx
    have hrowQuotient : Matrix.mulVec A' (π x) j.1 = b' j.1 :=
      hjImplicit hxPreimage
    have hrowComposite := congrFun (matrixMulVec_comp_linearMap A' π x) j.1
    exact hrowComposite.trans hrowQuotient
  have hjQuotientRemaining : j.1 ∈ remaining_inequality_indices A' b' :=
    (mem_remaining_inequality_indices_iff A' b' j.1).2 hjQuotientNotImplicit
  have hjQuotientIrredundant : is_irredundant_row A' b' j.1 :=
    hminimal j.1 hjQuotientNotImplicit
  obtain ⟨s, hsProjectedInteger, hsOtherRows, hsTightRow⟩ :=
    boundedMaximalLocallyFiniteFree_singletonFacetContact
      hqLocal hqPresentedBounded hqPresentedFull hqPresentedMaximal
        j.1 hjQuotientRemaining hjQuotientIrredundant
  rcases hsProjectedInteger with ⟨zReal, hzRealInteger, hzRealImage⟩
  rcases mem_integerVectors_iff.mp hzRealInteger with ⟨z, rfl⟩
  have hzPreimageInterior :
      (Int.cast ∘ z : Fin p → ℝ) ∈
        π ⁻¹' interior (polyhedronWithoutRow A' b' j.1) := by
    simpa [hzRealImage] using hsOtherRows
  have hzInteriorPreimage :
      (Int.cast ∘ z : Fin p → ℝ) ∈
        interior (π ⁻¹' polyhedronWithoutRow A' b' j.1) := by
    rw [← hπOpen.preimage_interior_eq_interior_preimage hπContinuous]
    exact hzPreimageInterior
  have hzOtherRows :
      (Int.cast ∘ z : Fin p → ℝ) ∈ interior (polyhedronWithoutRow C b' j.1) := by
    rw [← polyhedronWithoutRow_preimage_linearMap_eq A' b' j.1 π]
    exact hzInteriorPreimage
  have hzTightRow : Matrix.mulVec C (Int.cast ∘ z) j.1 = b' j.1 := by
    have hrowComposite :=
      congrFun (matrixMulVec_comp_linearMap A' π (Int.cast ∘ z)) j.1
    dsimp [C]
    rw [hrowComposite, hzRealImage]
    exact hsTightRow
  refine ⟨z, ?_⟩
  rw [hFRow]
  exact
    memIntrinsicInterior_singletonActiveFace_of_memInterior_withoutRow
      hzOtherRows hzTightRow

end
