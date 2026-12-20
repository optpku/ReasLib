/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.IntegerProgramming.LiftProject
public import ReasLib.Optimization.IntegerProgramming.ZeroOnePoints
public import ReasLib.Analysis.Convex.MatrixPolyhedron

/-!
# Sequential convexification of binary coordinates

At each step, take the convex hull of the zero and one slices of the next
coordinate. For a convex set bounded by the unit box on the coordinates being
processed, the iterate after `t` steps is the hull of the original points whose
first `t` coordinates are binary. For a polyhedron different from its full
binary-coordinate hull, the one-step lift-and-project closure on those
coordinates is a strict subset of the original polyhedron.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Sections 5.4.1 and 5.6.
-/

public section

noncomputable section

variable {n p : ℕ}

/-- The `t`th sequential convexification of `P`, obtained by successively convexifying along the
first `t` coordinates. -/
private def sequentialConvexificationIterAux
    (hpn : p ≤ n)
    (P : Set (Fin n → ℝ))
    (t : ℕ)
    (ht : t ≤ p) : Set (Fin n → ℝ) :=
  match t with
  | 0 => P
  | t + 1 =>
      coordinate_lift_project_hull (sequentialConvexificationIterAux hpn P t (Nat.le_of_succ_le ht)) (Fin.castLE hpn ⟨t, lt_of_lt_of_le (Nat.lt_succ_self t) ht⟩)
termination_by t

/-- The `t`th sequential convexification of `P`, obtained by successively convexifying along the
first `t` coordinates. -/
noncomputable def sequential_convexification_iter
    (hpn : p ≤ n)
    (P : Set (Fin n → ℝ))
    {t : ℕ}
    (ht : t ≤ p) : Set (Fin n → ℝ) :=
  sequentialConvexificationIterAux hpn P t ht

/-- The zeroth sequential convexification of `P` is `P` itself. -/
theorem sequential_convexification_iter_zero
    (hpn : p ≤ n)
    (P : Set (Fin n → ℝ)) :
    sequential_convexification_iter hpn P (Nat.zero_le p) = P :=
  by
    simp [sequential_convexification_iter, sequentialConvexificationIterAux]

/-- The successor sequential convexification is obtained by convexifying the previous iterate
along the next coordinate. -/
theorem sequential_convexification_iter_succ
    (hpn : p ≤ n)
    (P : Set (Fin n → ℝ))
    {t : ℕ}
    (ht : t + 1 ≤ p) :
    sequential_convexification_iter hpn P ht =
      coordinate_lift_project_hull (sequential_convexification_iter hpn P (Nat.le_of_succ_le ht)) (Fin.castLE hpn ⟨t, lt_of_lt_of_le (Nat.lt_succ_self t) ht⟩) :=
  by
    simp [sequential_convexification_iter, sequentialConvexificationIterAux]

/-- when no coordinates are forced to be binary, the prefix-binary set is
just `P`. -/
private lemma prefix_binary_points_zero_eq_self
    (hpn : p ≤ n)
    (P : Set (Fin n → ℝ)) :
    prefix_binary_points hpn P (Nat.zero_le p) = P := by
  -- There are no coordinates in `Fin 0`, so the binary-side condition is vacuous.
  ext x
  simp [mem_prefix_binary_points_iff]

/-- the `(t + 1)`-prefix binary points are exactly the previous
prefix-binary points cut by the next coordinate being `0` or `1`. -/
private lemma prefix_binary_points_succ_eq_union_coordinate_slices
    (hpn : p ≤ n)
    (P : Set (Fin n → ℝ))
    {t : ℕ}
    (ht : t + 1 ≤ p) :
    prefix_binary_points hpn P ht =
      ((prefix_binary_points hpn P (Nat.le_of_succ_le ht)) ∩
          {x : Fin n → ℝ |
            x (Fin.castLE hpn ⟨t, lt_of_lt_of_le (Nat.lt_succ_self t) ht⟩) = 0}) ∪
        ((prefix_binary_points hpn P (Nat.le_of_succ_le ht)) ∩
          {x : Fin n → ℝ |
            x (Fin.castLE hpn ⟨t, lt_of_lt_of_le (Nat.lt_succ_self t) ht⟩) = 1}) := by
  let j : Fin n := Fin.castLE hpn ⟨t, lt_of_lt_of_le (Nat.lt_succ_self t) ht⟩
  ext x
  constructor
  · intro hx
    rw [mem_prefix_binary_points_iff] at hx
    -- Restrict the binary conditions from the first `t + 1` coordinates to the first `t`.
    have hprev : x ∈ prefix_binary_points hpn P (Nat.le_of_succ_le ht) := by
      rw [mem_prefix_binary_points_iff]
      refine ⟨hx.1, ?_⟩
      intro k
      simpa using hx.2 ⟨k.1, Nat.lt_succ_of_lt k.2⟩
    -- The last binary condition is exactly the `j`th-coordinate slice.
    have hnext : x j = 0 ∨ x j = 1 := by
      simpa [j] using hx.2 ⟨t, Nat.lt_succ_self t⟩
    rcases hnext with hnext | hnext
    · exact Or.inl ⟨hprev, hnext⟩
    · exact Or.inr ⟨hprev, hnext⟩
  · -- Reassemble the `t + 1` binary conditions from the previous stage and the new slice.
    have hfinish
        (hprev : x ∈ prefix_binary_points hpn P (Nat.le_of_succ_le ht))
        (hnext : x j = 0 ∨ x j = 1) :
        x ∈ prefix_binary_points hpn P ht := by
      rw [mem_prefix_binary_points_iff]
      rw [mem_prefix_binary_points_iff] at hprev
      refine ⟨hprev.1, ?_⟩
      intro k
      have hkle : k.1 ≤ t := Nat.le_of_lt_succ k.2
      by_cases hk : k.1 = t
      · have hk' : k = ⟨t, Nat.lt_succ_self t⟩ := Fin.ext hk
        simpa [j, hk'] using hnext
      · have hklt : k.1 < t := lt_of_le_of_ne hkle hk
        simpa using hprev.2 ⟨k.1, hklt⟩
    intro hx
    rcases hx with ⟨hprev, hx0⟩ | ⟨hprev, hx1⟩
    · exact hfinish hprev (Or.inl hx0)
    · exact hfinish hprev (Or.inr hx1)

/-- Each stage of a bounded binary-coordinate convexification agrees with the hull of its prefix-binary points. -/
theorem sequential_convexification_iter_eq_convexHull_prefix_binary_of_convex
    (hpn : p ≤ n)
    (P : Set (Fin n → ℝ))
    (hP_convex : Convex ℝ P)
    (hP_subset : P ⊆ prefix_unit_box hpn)
    {t : ℕ}
    (ht : t ≤ p) :
    sequential_convexification_iter hpn P ht =
      convexHull ℝ (prefix_binary_points hpn P ht) := by
  induction t with
  | zero =>
      -- The zeroth iterate is `P`, and polyhedra are convex, so taking the convex hull does
      -- nothing.
      simpa [sequential_convexification_iter_zero, prefix_binary_points_zero_eq_self] using
        (Convex.convexHull_eq hP_convex).symm
  | succ t ih =>
      let j : Fin n := Fin.castLE hpn ⟨t, lt_of_lt_of_le (Nat.lt_succ_self t) ht⟩
      have hprefixBounds :
          ∀ x ∈ prefix_binary_points hpn P (Nat.le_of_succ_le ht), 0 ≤ x j ∧ x j ≤ 1 := by
        intro x hx
        have hxP : x ∈ P := (mem_prefix_binary_points_iff hpn P (Nat.le_of_succ_le ht) x).mp hx |>.1
        have hxBox : x ∈ prefix_unit_box hpn := hP_subset hxP
        exact (mem_prefix_unit_box_iff hpn x).mp hxBox
          ⟨t, lt_of_lt_of_le (Nat.lt_succ_self t) ht⟩
      -- Route correction: follow the recursive convexification step, insert the induction
      -- hypothesis once, and use the slice-interface lemmas instead of unfolding the construction.
      calc
        sequential_convexification_iter hpn P ht
            = coordinate_lift_project_hull (sequential_convexification_iter hpn P (Nat.le_of_succ_le ht)) j := by
                simpa [j] using sequential_convexification_iter_succ hpn P ht
        _ = coordinate_lift_project_hull (convexHull ℝ (prefix_binary_points hpn P (Nat.le_of_succ_le ht))) j := by
              rw [ih (Nat.le_of_succ_le ht)]
        _ = convexHull ℝ
              ((prefix_binary_points hpn P (Nat.le_of_succ_le ht) ∩
                  {x : Fin n → ℝ | x j = 0}) ∪
                (prefix_binary_points hpn P (Nat.le_of_succ_le ht) ∩
                  {x : Fin n → ℝ | x j = 1})) := by
              exact coordinate_lift_project_hull_convexHull_eq_of_coordinate_bounds
                (prefix_binary_points hpn P (Nat.le_of_succ_le ht)) j hprefixBounds
        _ = convexHull ℝ (prefix_binary_points hpn P ht) := by
              rw [← prefix_binary_points_succ_eq_union_coordinate_slices hpn P ht]

/-- For a polyhedron `P` contained in the unit box on its first `p` coordinates, the `t`th
sequential convexification for `t ≤ p` is the convex hull of the points of `P` whose first `t`
coordinates are binary. At `t = 0`, both sides equal `P` by convexity. -/
theorem sequential_convexification_iter_eq_convexHull_prefix_binary_points
    (hpn : p ≤ n)
    (P : Set (Fin n → ℝ))
    (hP_polyhedron : is_polyhedron P)
    (hP_subset : P ⊆ prefix_unit_box hpn)
    {t : ℕ}
    (ht : t ≤ p) :
    sequential_convexification_iter hpn P ht =
      convexHull ℝ (prefix_binary_points hpn P ht) :=
  sequential_convexification_iter_eq_convexHull_prefix_binary_of_convex hpn P hP_polyhedron.convex hP_subset ht

/-- For a polyhedron `P` contained in the unit box on its first `p` coordinates, the final
sequential convexification is the convex hull of the points of `P` whose first `p`
coordinates are binary. -/
theorem sequential_convexification_iter_eq_convexHull_zero_one_points
    (hpn : p ≤ n)
    (P : Set (Fin n → ℝ))
    (hP_polyhedron : is_polyhedron P)
    (hP_subset : P ⊆ prefix_unit_box hpn) :
    sequential_convexification_iter hpn P (Nat.le_refl p) =
      convexHull ℝ (zero_one_points hpn P) := by
  calc
    sequential_convexification_iter hpn P (Nat.le_refl p)
        = convexHull ℝ (prefix_binary_points hpn P (Nat.le_refl p)) :=
          sequential_convexification_iter_eq_convexHull_prefix_binary_points
            hpn P hP_polyhedron hP_subset (Nat.le_refl p)
    _ = convexHull ℝ (zero_one_points hpn P) := by
        rw [prefix_binary_points_full_eq_zero_one_points]


/-- Let `P` be a polyhedron contained in the unit box on its first `p` coordinates.
If `P` differs from the convex hull of its points whose first `p` coordinates are binary,
then its one-step lift-and-project closure on those coordinates is a strict subset of `P`. -/
theorem prefix_lift_project_closure_ssubset_of_ne_binary_hull
    (P : Set (Fin n → ℝ))
    (p : ℕ)
    (hp : p ≤ n)
    (hP_polyhedron : is_polyhedron P)
    (hP_subset : P ⊆ prefix_unit_box hp)
    (hP_ne : P ≠ convexHull ℝ (zero_one_points hp P)) :
    prefix_lift_project_closure hp P ⊂ P := by
  have hP_convex : Convex ℝ P := hP_polyhedron.convex
  by_cases hp0 : p = 0
  · have hP_eq : P = convexHull ℝ (zero_one_points hp P) := by
      rw [zero_one_points_eq_self_of_eq_zero hp P hp0]
      exact (convexHull_eq_self.2 hP_convex).symm
    exact False.elim (hP_ne hP_eq)
  · have hcoord_subset (j : Fin p) :
        coordinate_lift_project_hull P (Fin.castLE hp j) ⊆ P := by
      rw [coordinate_lift_project_hull_def]
      refine convexHull_min ?_ hP_convex
      intro x hx
      rcases hx with hx | hx <;> exact hx.1
    have hclosure_subset : prefix_lift_project_closure hp P ⊆ P := by
      intro x hx
      let j : Fin p := ⟨0, Nat.pos_of_ne_zero hp0⟩
      exact hcoord_subset j ((mem_prefix_lift_project_closure_iff hp P x).mp hx j)
    have hclosure_ne : prefix_lift_project_closure hp P ≠ P := by
      intro hclosure_eq
      have hcoord_eq (j : Fin p) :
          coordinate_lift_project_hull P (Fin.castLE hp j) = P := by
        refine Set.Subset.antisymm (hcoord_subset j) ?_
        intro x hx
        have hx' : x ∈ prefix_lift_project_closure hp P := by
          rwa [hclosure_eq]
        exact (mem_prefix_lift_project_closure_iff hp P x).mp hx' j
      have hseq_eq :
          ∀ {t : ℕ} (ht : t ≤ p), sequential_convexification_iter hp P ht = P := by
        intro t ht
        induction t with
        | zero => exact sequential_convexification_iter_zero hp P
        | succ t ih =>
            rw [sequential_convexification_iter_succ hp P ht, ih (Nat.le_of_succ_le ht)]
            exact hcoord_eq ⟨t, lt_of_lt_of_le (Nat.lt_succ_self t) ht⟩
      apply hP_ne
      calc
        P = sequential_convexification_iter hp P (Nat.le_refl p) :=
          (hseq_eq (Nat.le_refl p)).symm
        _ = convexHull ℝ (zero_one_points hp P) :=
          sequential_convexification_iter_eq_convexHull_zero_one_points hp P hP_polyhedron hP_subset
    exact Set.ssubset_iff_subset_ne.mpr ⟨hclosure_subset, hclosure_ne⟩

end
