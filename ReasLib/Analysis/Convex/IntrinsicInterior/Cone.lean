/-
Copyright (c) 2026 Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Yunxi Duan, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Cone
public import ReasLib.Analysis.Convex.IntrinsicInterior.Euclidean
import Mathlib.Analysis.Convex.Cone.Closure
public import ReasLib.Geometry.Convex.Cone.PositiveSpan
import ReasLib.Analysis.Convex.Homogenization.Euclidean
import ReasLib.Analysis.Convex.RecessionCone.Cone
import ReasLib.Geometry.Convex.Cone.Hull
import Mathlib.Tactic.FieldSimp

/-!
# Relative interiors of convex cones

The relative interior of a Euclidean convex cone is invariant under
strictly positive dilation. Both the relative interior and the closure
can be bundled as convex cones. For a nonempty convex set, the relative
interior of its positive conic hull consists of positive multiples of
points in its relative interior. For a finite family of generators,
a combination with strictly positive coefficients lies in the relative
interior of the pointed cone they generate.

## References

* R. Tyrrell Rockafellar, *Convex Analysis*, Sections 6 and 18.
-/

public section

noncomputable section

open scoped Pointwise

/-- The relative interior of a Euclidean convex cone is invariant under positive real scalings. -/
theorem ConvexCone.pos_smul_euclideanRelativeInterior_eq_self {n : Nat}
    (K : ConvexCone Real (EuclideanSpace Real (Fin n))) (r : Real) (hr : 0 < r) :
    r • euclideanRelativeInterior n (K : Set (EuclideanSpace Real (Fin n))) =
      euclideanRelativeInterior n (K : Set (EuclideanSpace Real (Fin n))) := by
  rw [← euclideanRelativeInterior_smul n _ K.convex r, K.pos_smul_coe_eq_self r hr]

/-- The relative interior of a Euclidean convex cone, bundled as a convex cone. -/
@[expose] def ConvexCone.euclideanRelativeInterior {n : Nat}
    (K : ConvexCone Real (EuclideanSpace Real (Fin n))) :
    ConvexCone Real (EuclideanSpace Real (Fin n)) :=
  (convex_euclideanRelativeInterior n _ K.convex).toConvexConeOfPosSMul
    (fun r hr => (K.pos_smul_euclideanRelativeInterior_eq_self r hr).subset)

/-- The carrier of the bundled relative interior is the relative interior of the original carrier. -/
@[simp] theorem ConvexCone.coe_euclideanRelativeInterior {n : Nat}
    (K : ConvexCone Real (EuclideanSpace Real (Fin n))) :
    (K.euclideanRelativeInterior : Set (EuclideanSpace Real (Fin n))) =
      _root_.euclideanRelativeInterior n (K : Set (EuclideanSpace Real (Fin n))) :=
  Convex.coe_toConvexConeOfPosSMul _ _

/-- The relative interior and the closure of a Euclidean convex cone are both carriers
of convex cones. -/
theorem euclideanRelativeInterior_and_closure_convexCone (n : Nat)
    (K : ConvexCone Real (EuclideanSpace Real (Fin n))) :
    (∃ K' : ConvexCone Real (EuclideanSpace Real (Fin n)),
        (K' : Set (EuclideanSpace Real (Fin n))) =
          euclideanRelativeInterior n (K : Set (EuclideanSpace Real (Fin n)))) ∧
      (∃ K' : ConvexCone Real (EuclideanSpace Real (Fin n)),
        (K' : Set (EuclideanSpace Real (Fin n))) =
          closure (K : Set (EuclideanSpace Real (Fin n)))) := by
  exact ⟨⟨K.euclideanRelativeInterior, K.coe_euclideanRelativeInterior⟩,
    ⟨K.closure, ConvexCone.coe_closure K⟩⟩

/-- The relative interior of the positive convex-cone hull of a nonempty convex set
consists of strictly positive scalings of points in its relative interior. -/
lemma euclideanRelativeInterior_fin_hull_eq_pos_smul {n : ℕ} {C : Set (Fin n → ℝ)}
    (hCconv : Convex ℝ C) (hCne : C.Nonempty) :
    euclideanRelativeInterior_fin n (ConvexCone.hull ℝ C : Set (Fin n → ℝ)) =
      {v | ∃ r : ℝ, 0 < r ∧ ∃ x : Fin n → ℝ,
          x ∈ euclideanRelativeInterior_fin n C ∧ v = r • x} := by
  classical
  let e := (EuclideanSpace.equiv (ι := Fin n) (𝕜 := ℝ))
  have hcone_eq :
      e.symm '' (ConvexCone.hull ℝ C : Set (Fin n → ℝ)) =
        (ConvexCone.hull ℝ (e.symm '' C) : Set (EuclideanSpace ℝ (Fin n))) :=
    convexCone_hull_image_linearEquiv e.symm.toLinearEquiv C
  ext v
  constructor
  · intro hv
    have hvE :
        e.symm v ∈ euclideanRelativeInterior n (e.symm '' (ConvexCone.hull ℝ C : Set (Fin n → ℝ))) :=
      (mem_euclideanRelativeInterior_fin_iff (n := n)
        (C := (ConvexCone.hull ℝ C : Set (Fin n → ℝ))) (x := v)).1 hv
    have hvE' :
        e.symm v ∈ euclideanRelativeInterior n (ConvexCone.hull ℝ (e.symm '' C) :
          Set (EuclideanSpace ℝ (Fin n))) := by
      have hvE' := hvE
      rw [hcone_eq] at hvE'
      exact hvE'
    have hCconv' : Convex ℝ (e.symm '' C) :=
      Convex.affine_image (f := e.symm.toAffineMap) hCconv
    have hCne' : (e.symm '' C).Nonempty := by
      rcases hCne with ⟨x, hx⟩
      exact ⟨e.symm x, ⟨x, hx, rfl⟩⟩
    have hvE'' :
        e.symm v ∈ {v | ∃ r : ℝ, 0 < r ∧ ∃ x ∈ euclideanRelativeInterior n (e.symm '' C),
          v = r • x} := by
      have hriEq :
          euclideanRelativeInterior n (ConvexCone.hull ℝ (e.symm '' C) :
            Set (EuclideanSpace ℝ (Fin n))) =
            {v | ∃ r : ℝ, 0 < r ∧ ∃ x ∈ euclideanRelativeInterior n (e.symm '' C),
              v = r • x} :=
        euclideanRelativeInterior_convexConeGenerated_eq_smul (n := n) (C := e.symm '' C)
          hCconv' hCne'
      have hvE'' := hvE'
      rw [hriEq] at hvE''
      exact hvE''
    rcases hvE'' with ⟨r, hr, x, hxri, hxEq⟩
    have hxri' : e x ∈ euclideanRelativeInterior_fin n C := ⟨x, hxri, rfl⟩
    have hvEq : v = r • e x := by
      have hEq : e (e.symm v) = e (r • x) := by
        simp [hxEq]
      have hEq' := hEq
      simp [e.map_smul] at hEq'
      exact hEq'
    exact ⟨r, hr, e x, hxri', by simp [hvEq]⟩
  · rintro ⟨r, hr, x, hxri, rfl⟩
    have hxriE :
        e.symm x ∈ euclideanRelativeInterior n (e.symm '' C) :=
      (mem_euclideanRelativeInterior_fin_iff (n := n) (C := C) (x := x)).1 hxri
    have hCconv' : Convex ℝ (e.symm '' C) :=
      Convex.affine_image (f := e.symm.toAffineMap) hCconv
    have hCne' : (e.symm '' C).Nonempty := by
      rcases hCne with ⟨x', hx'⟩
      exact ⟨e.symm x', ⟨x', hx', rfl⟩⟩
    have hxE :
        r • e.symm x ∈
          euclideanRelativeInterior n (ConvexCone.hull ℝ (e.symm '' C) :
            Set (EuclideanSpace ℝ (Fin n))) := by
      have hxE' :
          r • e.symm x ∈ {v | ∃ r : ℝ, 0 < r ∧ ∃ x ∈ euclideanRelativeInterior n (e.symm '' C),
            v = r • x} := by
        exact ⟨r, hr, e.symm x, hxriE, rfl⟩
      have hriEq :
          euclideanRelativeInterior n (ConvexCone.hull ℝ (e.symm '' C) :
            Set (EuclideanSpace ℝ (Fin n))) =
            {v | ∃ r : ℝ, 0 < r ∧ ∃ x ∈ euclideanRelativeInterior n (e.symm '' C),
              v = r • x} :=
        euclideanRelativeInterior_convexConeGenerated_eq_smul (n := n) (C := e.symm '' C)
          hCconv' hCne'
      have hxE'' := hxE'
      rw [← hriEq] at hxE''
      exact hxE''
    have hxE' :
        r • e.symm x ∈ euclideanRelativeInterior n (e.symm '' (ConvexCone.hull ℝ C :
          Set (Fin n → ℝ))) := by
      have hxE' := hxE
      rw [← hcone_eq] at hxE'
      exact hxE'
    exact
      (mem_euclideanRelativeInterior_fin_iff (n := n)
        (C := (ConvexCone.hull ℝ C : Set (Fin n → ℝ))) (x := r • x)).2 hxE'

open scoped BigOperators in
/-- A linear combination with strictly positive weights lies in the relative interior of
the pointed cone hull of the finite direction family, including the empty family. -/
lemma mem_euclideanRelativeInterior_cone_of_strict_positive_combination {n m : ℕ}
    (d : Fin m → Fin n → ℝ) (b : Fin m → ℝ) (hb : ∀ j, 0 < b j) :
    (∑ j, b j • d j) ∈ euclideanRelativeInterior_fin n (cone n (Set.range d)) := by
  classical
  by_cases hm : m = 0
  · subst hm
    have hrange : (Set.range d) = (∅ : Set (Fin n → ℝ)) := by
      ext x
      constructor
      · intro hx
        rcases hx with ⟨j, _⟩
        exact (Fin.elim0 j)
      · intro hx
        exact (Set.notMem_empty x hx).elim
    have hhull :
        ConvexCone.hull ℝ (∅ : Set (Fin n → ℝ)) = ⊥ :=
      le_antisymm (ConvexCone.hull_min (Set.empty_subset _)) bot_le
    have hcone : cone n (Set.range d) = ({0} : Set (Fin n → ℝ)) := by
      rw [hrange, cone_eq_pointedConeHull, ← insert_zero_convexCone_hull_eq_pointedCone_hull,
        hhull, ConvexCone.coe_bot, insert_empty_eq]
    rw [hcone, euclideanRelativeInterior_fin_singleton]
    simp
  ·
    have hmpos : 0 < m := Nat.pos_of_ne_zero hm
    let j0 : Fin m := ⟨0, hmpos⟩
    have hdenpos : 0 < ∑ j, b j := by
      have hnonneg : ∀ j, 0 ≤ b j := fun j => le_of_lt (hb j)
      have hsum_ge :
          b j0 ≤ ∑ j, b j := by
        exact
          Finset.single_le_sum (f := fun j => b j) (s := (Finset.univ : Finset (Fin m)))
            (fun j _ => hnonneg j) (by simp [j0])
      exact lt_of_lt_of_le (hb j0) hsum_ge
    set den : ℝ := ∑ j, b j
    have hdenne : den ≠ 0 := ne_of_gt hdenpos
    let w : Fin m → ℝ := fun j => b j / den
    have hwpos : ∀ j, 0 < w j := by
      intro j
      exact div_pos (hb j) hdenpos
    have hsumw : ∑ j, w j = 1 := by
      calc
        ∑ j, w j = ∑ j, b j / den := by rfl
        _ = ∑ j, b j * (1 / den) := by
            simp [div_eq_mul_inv]
        _ = (∑ j, b j) * (1 / den) := by
            symm
            simpa using
              (Finset.sum_mul (s := (Finset.univ : Finset (Fin m)))
                (f := fun j => b j) (a := (1 / den)))
        _ = den * (1 / den) := by
            simp [den]
        _ = 1 := by
            field_simp [hdenne]
    let x0 : Fin n → ℝ := ∑ j, w j • d j
    have hx0ri :
        x0 ∈ euclideanRelativeInterior_fin n (convexHull ℝ (Set.range d)) := by
      simpa [x0] using
        (mem_euclideanRelativeInterior_convexHull_of_strict_combination (n := n) (k := m)
          (p := d) (a := w) hwpos hsumw)
    have hCconv : Convex ℝ (convexHull ℝ (Set.range d)) := by
      exact (convex_convexHull (𝕜 := ℝ) (s := Set.range d))
    have hCne : (convexHull ℝ (Set.range d)).Nonempty := by
      refine ⟨d j0, ?_⟩
      exact (subset_convexHull (𝕜 := ℝ) (s := Set.range d)) ⟨j0, rfl⟩
    have hri_eq :
        euclideanRelativeInterior_fin n
            (ConvexCone.hull ℝ (convexHull ℝ (Set.range d)) : Set (Fin n → ℝ)) =
          {v | ∃ r : ℝ, 0 < r ∧ ∃ x : Fin n → ℝ,
              x ∈ euclideanRelativeInterior_fin n (convexHull ℝ (Set.range d)) ∧ v = r • x} := by
      exact
        (euclideanRelativeInterior_fin_hull_eq_pos_smul (n := n)
          (C := convexHull ℝ (Set.range d)) hCconv hCne)
    have hsmul : den • x0 = ∑ j, b j • d j := by
      calc
        den • x0 = ∑ j, den • (w j • d j) := by
          simp [x0, Finset.smul_sum]
        _ = ∑ j, (den * w j) • d j := by
          simp [smul_smul]
        _ = ∑ j, b j • d j := by
          refine Finset.sum_congr rfl ?_
          intro j _hj
          have hmul : den * (b j / den) = b j := by
            field_simp [hdenne]
          simp [w, hmul]
    have hmem :
        (∑ j, b j • d j) ∈
          {v | ∃ r : ℝ, 0 < r ∧ ∃ x : Fin n → ℝ,
              x ∈ euclideanRelativeInterior_fin n (convexHull ℝ (Set.range d)) ∧ v = r • x} := by
      refine ⟨den, hdenpos, x0, hx0ri, ?_⟩
      exact hsmul.symm
    let K : Set (Fin n → ℝ) := (ConvexCone.hull ℝ (Set.range d) : Set (Fin n → ℝ))
    have hhull :
        (ConvexCone.hull ℝ (convexHull ℝ (Set.range d)) : Set (Fin n → ℝ)) = K := by
      simpa [K] using (ConvexCone.hull_convexHull (Set.range d))
    have hmem' :
        (∑ j, b j • d j) ∈ euclideanRelativeInterior_fin n K := by
      have hmem' :
          (∑ j, b j • d j) ∈
            euclideanRelativeInterior_fin n
              (ConvexCone.hull ℝ (convexHull ℝ (Set.range d)) : Set (Fin n → ℝ)) := by
        simpa [hri_eq] using hmem
      simpa [hhull] using hmem'
    have hri_cone_eq : euclideanRelativeInterior_fin n (cone n (Set.range d)) =
        euclideanRelativeInterior_fin n K := by
      have hconv_cone : Convex ℝ (cone n (Set.range d)) :=
        convex_convexHull ℝ _
      have hconvK : Convex ℝ K := (ConvexCone.hull ℝ (Set.range d)).convex
      have hKne : K.Nonempty :=
        ⟨d j0, ConvexCone.subset_hull ⟨j0, rfl⟩⟩
      have h0cl : (0 : Fin n → ℝ) ∈ closure K :=
        zero_mem_closure_of_pos_smul_closed hKne
          (fun _ hx _ ht => ConvexCone.smul_mem (C := ConvexCone.hull ℝ (Set.range d)) ht hx)
      have hcone_set : cone n (Set.range d) = insert 0 K := by
        rw [cone_eq_pointedConeHull, ← insert_zero_convexCone_hull_eq_pointedCone_hull]
      have hclosure_eq : closure (cone n (Set.range d)) = closure K := by
        rw [hcone_set]
        exact Set.Subset.antisymm
          (closure_minimal (Set.insert_subset h0cl subset_closure) isClosed_closure)
          (closure_mono (Set.subset_insert 0 K))
      simp only [euclideanRelativeInterior_fin_eq_intrinsicInterior]
      rw [← hconv_cone.intrinsicInterior_closure, hclosure_eq, hconvK.intrinsicInterior_closure]
    simpa [hri_cone_eq] using hmem'
