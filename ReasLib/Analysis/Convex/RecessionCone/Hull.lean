/-
Project repository: https://github.com/optpku/ReasLib
-/

module

/-
Copyright (c) 2026 Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Qiming Dai, Zaiwen Wen
-/

public import ReasLib.Analysis.Convex.RecessionCone.Bounded
import ReasLib.Analysis.Convex.RecessionCone.BoundedSum
import ReasLib.Analysis.Convex.RecessionCone.LinearImage
import ReasLib.Analysis.Convex.Homogenization.Recession
import ReasLib.Analysis.InnerProductSpace.EuclideanSpace.Coordinates

/-!
# Closure of generated cones in coordinate spaces

For a nonempty closed convex set avoiding the origin, adjoining its recession
directions to its origin-adjoined generated cone gives the closure of that
cone. The proof lifts the set to height one and projects the closed cone
back to the original coordinate space. If the set is bounded, its generated
cone with the origin adjoined is already closed.

## References

* Heinz H. Bauschke and Patrick L. Combettes, *Convex Analysis and Monotone
  Operator Theory in Hilbert Spaces* (2017), Chapter 6.
-/

public section

noncomputable section

open EuclideanSpace (headCoord tailCoords tailLinearMap heightOneCone liftHeightOne)
open scoped Pointwise

/-- In the lifted cone, a closure point with zero tail must be the origin. -/
private lemma tail_kernel_closure_cone_zero {n : Nat} {C : Set (Fin n → Real)}
    (hCne : Set.Nonempty C) (hCclosed : IsClosed C) (hCconv : Convex Real C)
    (hC0 : (0 : Fin n → Real) ∉ C) :
    let e := (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin n))
    let C' : Set (EuclideanSpace Real (Fin n)) := Set.image e.symm C
    let K : Set (EuclideanSpace Real (Fin (1 + n))) := (heightOneCone C' : Set _)
    ∀ v, v ∈ closure K → tailCoords v = 0 → v = 0 := by
  classical
  intro e C' K v hv htail0
  have hC'ne : C'.Nonempty := hCne.image e.symm
  have hC'conv : Convex Real C' := by
    simpa using hCconv.linear_image (e.symm.toLinearMap)
  have hC'closed : IsClosed C' := by
    have himage :
        Set.image e.symm C = e ⁻¹' C := by
      simpa using
        (ContinuousLinearEquiv.image_eq_preimage_symm (e := e.symm) (s := C))
    have hpre : IsClosed (e ⁻¹' C) := hCclosed.preimage e.continuous
    simpa [C', himage] using hpre
  have hclosure :
      closure K = K ∪ {v | headCoord v = 0 ∧ tailCoords v ∈ Set.rayRecessionCone ℝ C'} :=
    closure_cone_eq_union_recession hC'ne hC'closed hC'conv
  have hv' :
      v ∈ K ∪ {v | headCoord v = 0 ∧ tailCoords v ∈ Set.rayRecessionCone ℝ C'} := by
    simpa [hclosure] using hv
  cases hv' with
  | inl hvK =>
      have hmem :
          0 < headCoord v ∧ tailCoords v ∈ (headCoord v) • C' := by
        exact (mem_K_iff_first_tail n C' hC'conv v).1 hvK
      rcases hmem with ⟨hpos, htailmem⟩
      rcases htailmem with ⟨c, hcC, htail_eq⟩
      have hsmul : (headCoord v : Real) • c = 0 := by
        calc
          (headCoord v : Real) • c = tailCoords v := by simp [htail_eq]
          _ = 0 := by simp [htail0]
      have hc0 : c = 0 := by
        rcases (smul_eq_zero.mp hsmul) with hzero | hc0
        · exact (False.elim ((ne_of_gt hpos) hzero))
        · exact hc0
      have hC0' : (0 : EuclideanSpace Real (Fin n)) ∈ C' := by
        simpa [hc0] using hcC
      have hC0'' : (0 : Fin n → Real) ∈ C := by
        rcases hC0' with ⟨x, hxC, hx0⟩
        have hx0' : x = 0 := by
          exact e.symm.injective hx0
        simpa [hx0'] using hxC
      exact (hC0 hC0'').elim
  | inr hvrec =>
      rcases hvrec with ⟨hfirst0, _⟩
      have hEq :
          ∀ u v : EuclideanSpace Real (Fin (1 + n)),
            headCoord u = headCoord v → tailCoords u = tailCoords v → u = v := by
        exact EuclideanSpace.eq_of_headCoord_tailCoords_eq n
      have hfirst0' : headCoord v = headCoord (0 : EuclideanSpace Real (Fin (1 + n))) := by
        have hzero : headCoord (0 : EuclideanSpace Real (Fin (1 + n))) = 0 := by
          simp [headCoord]
        simp [hzero, hfirst0]
      have htail0' : tailCoords v = tailCoords (0 : EuclideanSpace Real (Fin (1 + n))) := by
        have hzero : tailCoords (0 : EuclideanSpace Real (Fin (1 + n))) = 0 := by
          ext i; simp [tailCoords]
        simp [hzero, htail0]
      exact hEq v 0 hfirst0' htail0'

/-- The tail image of the lifted cone closes by adjoining recession directions. -/
private lemma closure_tail_image_cone_eq_union_recession {n : Nat} {C : Set (Fin n → Real)}
    (hCne : Set.Nonempty C) (hCclosed : IsClosed C) (hCconv : Convex Real C)
    (hC0 : (0 : Fin n → Real) ∉ C) :
    let e := (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin n))
    let C' : Set (EuclideanSpace Real (Fin n)) := Set.image e.symm C
    let K : Set (EuclideanSpace Real (Fin (1 + n))) := (heightOneCone C' : Set _)
    let A := tailLinearMap n
    closure (A '' K) = (A '' K) ∪ Set.rayRecessionCone ℝ C' := by
  classical
  intro e C' K A
  have hC'ne : C'.Nonempty := hCne.image e.symm
  have hC'conv : Convex Real C' := by
    simpa using hCconv.linear_image (e.symm.toLinearMap)
  have hC'closed : IsClosed C' := by
    have himage :
        Set.image e.symm C = e ⁻¹' C := by
      simpa using
        (ContinuousLinearEquiv.image_eq_preimage_symm (e := e.symm) (s := C))
    have hpre : IsClosed (e ⁻¹' C) := hCclosed.preimage e.continuous
    simpa [C', himage] using hpre
  have hA : ∀ v, A v = tailCoords v := tail_linearMap_apply n
  have hKne : Set.Nonempty K := by
    rcases hC'ne with ⟨x0, hx0⟩
    change (heightOneCone C' : Set (EuclideanSpace Real (Fin (1 + n)))).Nonempty
    rw [heightOneCone]
    refine ⟨liftHeightOne x0, ConvexCone.subset_hull ?_⟩
    exact ⟨EuclideanSpace.headCoord_liftHeightOne x0,
      by simpa only [EuclideanSpace.tailCoords_liftHeightOne] using hx0⟩
  have hKconv : Convex Real K := (heightOneCone C').convex
  have hclosureK :
      closure K = K ∪ {v | headCoord v = 0 ∧ tailCoords v ∈ Set.rayRecessionCone ℝ C'} :=
    closure_cone_eq_union_recession hC'ne hC'closed hC'conv
  have hlineal :
      ∀ z, z ≠ 0 → z ∈ Set.rayRecessionCone ℝ (closure K) → A z = 0 →
        z ∈ Set.linealitySpace (closure K) := by
    intro z hz0 hzrec hAz
    have hzero_rec : (0 : EuclideanSpace Real (Fin n)) ∈ Set.rayRecessionCone ℝ C' :=
      Set.zero_mem_rayRecessionCone
    have hzero : (0 : EuclideanSpace Real (Fin (1 + n))) ∈ closure K := by
      have hfirst0 : headCoord (0 : EuclideanSpace Real (Fin (1 + n))) = 0 := by
        simp [headCoord]
      have htail0 : tailCoords (0 : EuclideanSpace Real (Fin (1 + n))) = 0 := by
        ext i; simp [tailCoords]
      have hzero' :
          (0 : EuclideanSpace Real (Fin (1 + n))) ∈
            {v | headCoord v = 0 ∧ tailCoords v ∈ Set.rayRecessionCone ℝ C'} := by
        refine ⟨hfirst0, ?_⟩
        simpa [htail0] using hzero_rec
      have : (0 : EuclideanSpace Real (Fin (1 + n))) ∈
          K ∪ {v | headCoord v = 0 ∧ tailCoords v ∈ Set.rayRecessionCone ℝ C'} := by
        exact Or.inr hzero'
      simpa only [hclosureK] using this
    have hz_closure : z ∈ closure K := by
      have hz' :=
        Set.mem_rayRecessionCone_iff.mp hzrec hzero (1 : Real) zero_le_one
      simpa using hz'
    have htailz : tailCoords z = 0 := by
      simpa [hA z] using hAz
    have hz0' : z = 0 := by
      exact tail_kernel_closure_cone_zero hCne hCclosed hCconv hC0 z hz_closure htailz
    exact (False.elim (hz0 hz0'))
  have hcl :
      closure (A '' K) = A '' closure K := by
    exact closure_image_eq_image_closure_of_kernel_lineality hKne hKconv A hlineal
  have hAboundary :
      A '' {v | headCoord v = 0 ∧ tailCoords v ∈ Set.rayRecessionCone ℝ C'} =
        Set.rayRecessionCone ℝ C' := by
    ext w
    constructor
    · rintro ⟨v, hv, rfl⟩
      rcases hv with ⟨_, htailrec⟩
      simpa [hA v] using htailrec
    · intro hw
      let v := EuclideanSpace.appendHomeomorph 1 n (0, w)
      have hfirst_tail : headCoord v = 0 ∧ tailCoords v = w := by
        have h := first_tail_append n 0 w
        exact ⟨h.1.trans (by simp), h.2⟩
      have hv :
          v ∈ {v | headCoord v = 0 ∧ tailCoords v ∈ Set.rayRecessionCone ℝ C'} := by
        refine ⟨hfirst_tail.1, ?_⟩
        simpa [hfirst_tail.2] using hw
      refine ⟨v, hv, ?_⟩
      simp [hA v, hfirst_tail.2]
  calc
    closure (A '' K) = A '' closure K := hcl
    _ = A '' (K ∪ {v | headCoord v = 0 ∧ tailCoords v ∈ Set.rayRecessionCone ℝ C'}) := by
      simp [hclosureK]
    _ = A '' K ∪ A '' {v | headCoord v = 0 ∧ tailCoords v ∈ Set.rayRecessionCone ℝ C'} := by
      simp [Set.image_union]
    _ = A '' K ∪ Set.rayRecessionCone ℝ C' := by
      simp [hAboundary]

/-- The origin-adjoined cone generated by a convex set agrees with the union of its
positive dilates after taking the union of each side with any set containing the origin. -/
lemma convexConeGenerated_union_recession_eq_iUnion_pos {n : Nat}
    {C : Set (Fin n → Real)} (hCconv : Convex Real C) {recC : Set (Fin n → Real)}
    (hrec0 : (0 : Fin n → Real) ∈ recC) :
    let K : Set (Fin n → Real) := insert 0 (ConvexCone.hull ℝ C : Set _)
    K ∪ recC = (⋃ (t : Real) (_ : 0 < t), (t • C)) ∪ recC := by
  classical
  intro K
  ext x
  constructor
  · intro hx
    rcases hx with hxK | hxrec
    · have hx' : x = 0 ∨ x ∈ (ConvexCone.hull Real C : Set _) := by
        simpa [K, Set.mem_insert_iff] using hxK
      cases hx' with
      | inl hx0 =>
          right
          simpa [hx0] using hrec0
      | inr hxHull =>
          rcases (ConvexCone.mem_hull_of_convex (s := C) hCconv).1 hxHull with ⟨t, htpos, htmem⟩
          left
          refine Set.mem_iUnion.2 ?_
          refine ⟨t, ?_⟩
          refine Set.mem_iUnion.2 ?_
          refine ⟨htpos, ?_⟩
          simpa using htmem
    · exact Or.inr hxrec
  · intro hx
    rcases hx with hxpos | hxrec
    · rcases (Set.mem_iUnion).1 hxpos with ⟨t, ht⟩
      rcases (Set.mem_iUnion).1 ht with ⟨htpos, hxmem⟩
      have hxHull : x ∈ (ConvexCone.hull Real C : Set _) :=
        (ConvexCone.mem_hull_of_convex (s := C) hCconv).2 ⟨t, htpos, hxmem⟩
      have hxK : x ∈ K := by
        have : x = 0 ∨ x ∈ (ConvexCone.hull Real C : Set _) := Or.inr hxHull
        simpa [K, Set.mem_insert_iff] using this
      exact Or.inl hxK
    · exact Or.inr hxrec

/-- For a nonempty closed convex set avoiding the origin, the closure of its
origin-adjoined convex cone is the union of the cone and the transported recession
directions. It is also the union of all positive dilates and those directions. -/
theorem closure_convexConeGenerated_eq_union_recessionCone
    {n : Nat} {C : Set (Fin n → Real)}
    (hCne : Set.Nonempty C) (hCclosed : IsClosed C) (hCconv : Convex Real C)
    (hC0 : (0 : Fin n → Real) ∉ C) :
    let e := (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin n))
    let C' : Set (EuclideanSpace Real (Fin n)) := Set.image e.symm C
    let recC : Set (Fin n → Real) := Set.image e (Set.rayRecessionCone ℝ C')
    let K : Set (Fin n → Real) := insert 0 (ConvexCone.hull ℝ C : Set _)
    closure K = K ∪ recC ∧
      K ∪ recC =
        (⋃ (t : Real) (_ : 0 < t), (t • C)) ∪ recC := by
  classical
  intro e C' recC K
  let K' : Set (EuclideanSpace Real (Fin (1 + n))) := (heightOneCone C' : Set _)
  let A := tailLinearMap n
  have hC'conv : Convex Real C' := by
    simpa using hCconv.linear_image (e.symm.toLinearMap)
  have hclosure_image :
      closure (A '' K') = (A '' K') ∪ Set.rayRecessionCone ℝ C' := by
    exact closure_tail_image_cone_eq_union_recession hCne hCclosed hCconv hC0
  have hAimage :
      A '' K' = (ConvexCone.hull Real C' : Set _) := by
    exact tail_image_cone_eq_convexCone_hull n C' hC'conv
  have hclosure_hull :
      closure (ConvexCone.hull Real C' : Set _) =
        (ConvexCone.hull Real C' : Set _) ∪ Set.rayRecessionCone ℝ C' := by
    simpa [hAimage] using hclosure_image
  have himage_hull :
      e '' (ConvexCone.hull Real C' : Set _) = (ConvexCone.hull Real C : Set _) := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      rcases (ConvexCone.mem_hull_of_convex (s := C') hC'conv).1 hy with ⟨r, hr, hrC⟩
      rcases hrC with ⟨c', hc'C, rfl⟩
      rcases hc'C with ⟨c, hcC, hc_eq⟩
      have hc' : e c' = c := by
        have := congrArg e hc_eq
        simpa [eq_comm] using this
      have hx : e (r • c') ∈ r • C := by
        refine ⟨c, hcC, ?_⟩
        have hx' : e (r • c') = r • c := by
          calc
            e (r • c') = r • e c' := by
              simp
            _ = r • c := by simp [hc']
        simpa [eq_comm] using hx'
      exact (ConvexCone.mem_hull_of_convex (s := C) hCconv).2 ⟨r, hr, hx⟩
    · intro hx
      rcases (ConvexCone.mem_hull_of_convex (s := C) hCconv).1 hx with ⟨r, hr, hrC⟩
      rcases hrC with ⟨c, hcC, rfl⟩
      have hcC' : e.symm c ∈ C' := by
        exact ⟨c, hcC, rfl⟩
      have hx' : e.symm (r • c) ∈ (ConvexCone.hull Real C' : Set _) := by
        have hmem : e.symm (r • c) ∈ r • C' := by
          refine ⟨e.symm c, hcC', ?_⟩
          simp
        exact (ConvexCone.mem_hull_of_convex (s := C') hC'conv).2 ⟨r, hr, hmem⟩
      refine ⟨e.symm (r • c), hx', ?_⟩
      simp
  have hclosure_hull_C :
      closure (ConvexCone.hull Real C : Set _) =
        (ConvexCone.hull Real C : Set _) ∪ recC := by
    have himage_closure :
        closure (e '' (ConvexCone.hull Real C' : Set _)) =
          e '' closure (ConvexCone.hull Real C' : Set _) := by
      symm
      simpa using
        (ContinuousLinearEquiv.image_closure (e := e)
          (s := (ConvexCone.hull Real C' : Set _)))
    calc
      closure (ConvexCone.hull Real C : Set _) =
          closure (e '' (ConvexCone.hull Real C' : Set _)) := by
            simp [himage_hull]
      _ = e '' closure (ConvexCone.hull Real C' : Set _) := himage_closure
      _ = e '' ((ConvexCone.hull Real C' : Set _) ∪ Set.rayRecessionCone ℝ C') := by
            simp [hclosure_hull]
      _ = e '' (ConvexCone.hull Real C' : Set _) ∪ e '' Set.rayRecessionCone ℝ C' := by
            simp [Set.image_union]
      _ = (ConvexCone.hull Real C : Set _) ∪ recC := by
            simp [himage_hull, recC]
  have hrec0 : (0 : Fin n → Real) ∈ recC := by
    have hzero_rec : (0 : EuclideanSpace Real (Fin n)) ∈ Set.rayRecessionCone ℝ C' := Set.zero_mem_rayRecessionCone
    refine ⟨0, hzero_rec, ?_⟩
    simp
  have hK_union : K ∪ recC = (ConvexCone.hull Real C : Set _) ∪ recC := by
    ext x
    constructor
    · intro hx
      rcases hx with hxK | hxrec
      · have hx' : x = 0 ∨ x ∈ (ConvexCone.hull Real C : Set _) := by
          simpa [K, Set.mem_insert_iff] using hxK
        cases hx' with
        | inl hx0 =>
            right
            simpa [hx0] using hrec0
        | inr hxHull =>
            left
            exact hxHull
      · exact Or.inr hxrec
    · intro hx
      rcases hx with hxHull | hxrec
      · have hxK : x ∈ K := by
          have : x = 0 ∨ x ∈ (ConvexCone.hull Real C : Set _) := Or.inr hxHull
          simpa [K, Set.mem_insert_iff] using this
        exact Or.inl hxK
      · exact Or.inr hxrec
  have hclosureK : closure K = K ∪ recC := by
    have hzero_closure_hull :
        (0 : Fin n → Real) ∈ closure (ConvexCone.hull Real C : Set _) := by
      have : (0 : Fin n → Real) ∈ (ConvexCone.hull Real C : Set _) ∪ recC := by
        exact Or.inr hrec0
      simpa [hclosure_hull_C] using this
    have hKdef : K = (ConvexCone.hull Real C : Set _) ∪ {0} := by
      ext x
      constructor
      · intro hx
        have hx' : x = 0 ∨ x ∈ (ConvexCone.hull Real C : Set _) := by
          simpa [K, Set.mem_insert_iff] using hx
        rcases hx' with hx0 | hxHull
        · right
          simp [hx0]
        · left
          exact hxHull
      · intro hx
        rcases hx with hxHull | hx0
        · have : x = 0 ∨ x ∈ (ConvexCone.hull Real C : Set _) := Or.inr hxHull
          simpa [K, Set.mem_insert_iff] using this
        · have : x = 0 ∨ x ∈ (ConvexCone.hull Real C : Set _) := Or.inl (by simpa using hx0)
          simpa [K, Set.mem_insert_iff] using this
    have hclosureK' :
        closure K = closure (ConvexCone.hull Real C : Set _) := by
      calc
        closure K = closure ((ConvexCone.hull Real C : Set _) ∪ {0}) := by
          simp [hKdef]
        _ = closure (ConvexCone.hull Real C : Set _) ∪ closure ({0} : Set (Fin n → Real)) := by
          simpa using
            (closure_union
              (s := (ConvexCone.hull Real C : Set (Fin n → Real)))
              (t := ({0} : Set (Fin n → Real))))
        _ = closure (ConvexCone.hull Real C : Set _) := by
          apply Set.union_eq_left.mpr
          intro x hx
          have hx0 : x = 0 := by
            have hx' : x ∈ ({0} : Set (Fin n → Real)) := by
              simpa [closure_singleton] using hx
            simpa [Set.mem_singleton_iff] using hx'
          simpa [hx0] using hzero_closure_hull
    calc
      closure K = closure (ConvexCone.hull Real C : Set _) := hclosureK'
      _ = (ConvexCone.hull Real C : Set _) ∪ recC := hclosure_hull_C
      _ = K ∪ recC := by
          symm
          exact hK_union
  have hK_union_pos :
      K ∪ recC = (⋃ (t : Real) (h : 0 < t), (t • C)) ∪ recC := by
    simpa [K] using
      (convexConeGenerated_union_recession_eq_iUnion_pos (C := C) hCconv
        (recC := recC) hrec0)
  exact ⟨hclosureK, hK_union_pos⟩

/-- The origin-adjoined convex cone generated by a nonempty closed bounded convex
set avoiding the origin is closed. -/
theorem closed_convexConeGenerated_of_bounded {n : Nat} {C : Set (Fin n → Real)}
    (hCne : Set.Nonempty C) (hCclosed : IsClosed C) (hCbdd : Bornology.IsBounded C)
    (hCconv : Convex Real C) (hC0 : (0 : Fin n → Real) ∉ C) :
    IsClosed (insert 0 (ConvexCone.hull ℝ C : Set (Fin n → Real))) := by
  classical
  let e := (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin n))
  let C' : Set (EuclideanSpace Real (Fin n)) := Set.image e.symm C
  let recC : Set (Fin n → Real) := Set.image e (Set.rayRecessionCone ℝ C')
  let K : Set (Fin n → Real) := insert 0 (ConvexCone.hull ℝ C : Set _)
  have hrecC :
      Set.rayRecessionCone ℝ C' = ({0} : Set (EuclideanSpace Real (Fin n))) := by
    exact (e.symm.lipschitzWith.isBounded_image hCbdd).recessionCone_eq_singleton_zero
      (hCne.image e.symm)
  have hclosure :
      closure K = K ∪ recC := by
    simpa [e, C', recC, K] using
      (closure_convexConeGenerated_eq_union_recessionCone
        (C := C) hCne hCclosed hCconv hC0).1
  have hrecC' : recC = ({0} : Set (Fin n → Real)) := by
    simp [recC, hrecC]
  have h0 : (0 : Fin n → Real) ∈ K := by
    have h0' :
        (0 : Fin n → Real) ∈
          Set.insert (0 : Fin n → Real) (ConvexCone.hull Real C : Set (Fin n → Real)) :=
      (Set.mem_insert_iff).2 (Or.inl rfl)
    exact h0'
  have hclosureK : closure K = K := by
    calc
      closure K = K ∪ recC := hclosure
      _ = K ∪ {0} := by simp [hrecC']
      _ = K := by
        apply Set.union_eq_left.mpr
        intro x hx
        have hx0 : x = 0 := by simpa [Set.mem_singleton_iff] using hx
        simpa [hx0] using h0
  exact (closure_eq_iff_isClosed (s := K)).1 hclosureK
