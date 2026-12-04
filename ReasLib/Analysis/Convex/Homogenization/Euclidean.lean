/-
Copyright (c) 2026 Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Yunxi Duan, Zaiwen Wen
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Convex.Cone.Basic
public import Mathlib.Algebra.Group.Pointwise.Set.Scalar
public import ReasLib.Analysis.Convex.IntrinsicInterior.Euclidean
public import ReasLib.Analysis.Convex.Cone
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Group.Pointwise.Set.BigOperators
import Mathlib.Analysis.Convex.Cone.Closure
import ReasLib.Analysis.Convex.FiniteCombination

public section

noncomputable section

open scoped Pointwise

/-- Convexity of the slice `{v | first v = 1 ∧ tail v ∈ C}`. -/
lemma convex_heightOneSlice (n : Nat) (C : Set (EuclideanSpace Real (Fin n)))
    (hC : Convex Real C) :
    Convex Real
      {v : EuclideanSpace Real (Fin (1 + n)) |
        (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin (1 + n)) v) 0 = 1 ∧
        (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin n)).symm
              (fun i =>
                (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin (1 + n)) v) (Fin.natAdd 1 i)) ∈
            C} := by
  classical
  let coords : EuclideanSpace Real (Fin (1 + n)) → (Fin (1 + n) → Real) :=
    EuclideanSpace.equiv (𝕜 := Real) (ι := Fin (1 + n))
  let first : EuclideanSpace Real (Fin (1 + n)) → Real := fun v => coords v 0
  let tail : EuclideanSpace Real (Fin (1 + n)) → EuclideanSpace Real (Fin n) :=
    fun v =>
      (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin n)).symm (fun i => coords v (Fin.natAdd 1 i))
  have hconv : Convex Real {v | first v = 1 ∧ tail v ∈ C} := by
    refine (convex_iff_add_mem).2 ?_
    intro v hv w hw a b ha hb hab
    have hv' : first v = 1 ∧ tail v ∈ C := by
      simpa using hv
    have hw' : first w = 1 ∧ tail w ∈ C := by
      simpa using hw
    have hv1 : first v = 1 := hv'.1
    have hvC : tail v ∈ C := hv'.2
    have hw1 : first w = 1 := hw'.1
    have hwC : tail w ∈ C := hw'.2
    have hfirst :
        first (a • v + b • w) = (a : Real) * first v + b * first w := by
      simp [first, coords]
    have htail :
        tail (a • v + b • w) = a • tail v + b • tail w := by
      apply (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin n)).injective
      funext i
      simp [tail, coords]
    have htailC : tail (a • v + b • w) ∈ C := by
      have : a • tail v + b • tail w ∈ C := hC hvC hwC ha hb hab
      simpa [htail] using this
    have hfirst_eq : first (a • v + b • w) = 1 := by
      calc
        first (a • v + b • w) = a * first v + b * first w := hfirst
        _ = a * 1 + b * 1 := by simp [hv1, hw1]
        _ = 1 := by nlinarith
    exact ⟨hfirst_eq, htailC⟩
  simpa [coords, first, tail] using hconv

/-- A vector belongs to the convex cone hull of the height-one slice of a convex set if
and only if its first coordinate is positive and its tail lies in the dilation of the set
by that coordinate. -/
lemma mem_K_iff_first_tail (n : Nat) (C : Set (EuclideanSpace Real (Fin n)))
    (hC : Convex Real C) :
    let coords : EuclideanSpace Real (Fin (1 + n)) → (Fin (1 + n) → Real) :=
      EuclideanSpace.equiv (𝕜 := Real) (ι := Fin (1 + n))
    let first : EuclideanSpace Real (Fin (1 + n)) → Real := fun v => coords v 0
    let tail : EuclideanSpace Real (Fin (1 + n)) → EuclideanSpace Real (Fin n) :=
      fun v =>
        (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin n)).symm
          (fun i => coords v (Fin.natAdd 1 i))
    let S : Set (EuclideanSpace Real (Fin (1 + n))) := {v | first v = 1 ∧ tail v ∈ C}
    let K : Set (EuclideanSpace Real (Fin (1 + n))) :=
      (ConvexCone.hull Real S : Set (EuclideanSpace Real (Fin (1 + n))))
    ∀ v, v ∈ K ↔ 0 < first v ∧ tail v ∈ (first v) • C := by
  classical
  intro coords first tail S K v
  have hconvS : Convex Real S := by
    simpa [S, coords, first, tail] using
      (convex_heightOneSlice (n := n) (C := C) hC)
  constructor
  · intro hvK
    rcases (ConvexCone.mem_hull_of_convex (s := S) hconvS).1 hvK with ⟨r, hr, hrS⟩
    rcases hrS with ⟨w, hwS, rfl⟩
    rcases hwS with ⟨hw1, hwC⟩
    have hfirst :
        first (r • w) = (r : Real) * first w := by
      simp [first, coords]
    have htail : tail (r • w) = r • tail w := by
      apply (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin n)).injective
      funext i
      simp [tail, coords]
    have hfirst_pos : 0 < first (r • w) := by
      simpa [hfirst, hw1] using hr
    have htail_mem : tail (r • w) ∈ (first (r • w)) • C := by
      have : tail (r • w) ∈ r • C := by
        exact ⟨tail w, hwC, by simp [htail]⟩
      simpa [hfirst, hw1] using this
    exact ⟨hfirst_pos, htail_mem⟩
  · rintro ⟨hv_pos, hvC⟩
    rcases hvC with ⟨x, hxC, hx⟩
    have htail : tail v = first v • x := by
      simpa using hx.symm
    have hfirst_ne : (first v : Real) ≠ 0 := ne_of_gt hv_pos
    let w : EuclideanSpace Real (Fin (1 + n)) := (first v)⁻¹ • v
    have hw1 : first w = 1 := by
      have hfirst :
          first w = (first v)⁻¹ * first v := by
        simp [w, first, coords]
      have hmul : (first v)⁻¹ * first v = 1 := by
        field_simp [hfirst_ne]
      simp [hfirst, hmul]
    have htailw : tail w = x := by
      have htailw' : tail w = (first v)⁻¹ • tail v := by
        apply (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin n)).injective
        funext i
        simp [w, tail, coords]
      calc
        tail w = (first v)⁻¹ • tail v := htailw'
        _ = (first v)⁻¹ • (first v • x) := by simp [htail]
        _ = x := by
          have hmul : (first v)⁻¹ * first v = 1 := by
            field_simp [hfirst_ne]
          simp [smul_smul, hmul]
    have hwS : w ∈ S := by
      exact ⟨hw1, by simpa [htailw] using hxC⟩
    have hvK : v ∈ K := by
      have hvw : (first v : Real) • w = v := by
        have hmul : (first v : Real) * (first v)⁻¹ = 1 := by
          field_simp [hfirst_ne]
        calc
          (first v : Real) • w = (first v : Real) • ((first v)⁻¹ • v) := rfl
          _ = ((first v : Real) * (first v)⁻¹) • v := by simp [smul_smul]
          _ = v := by simp [hmul]
      have : v = first v • w := hvw.symm
      refine (ConvexCone.mem_hull_of_convex (s := S) hconvS).2 ?_
      refine ⟨first v, hv_pos, ?_⟩
      refine ⟨w, hwS, ?_⟩
      exact this.symm
    simpa using hvK

/-- For a nonempty convex set `C` in Euclidean space, the relative interior of the convex
cone hull of its height-one slice consists of the vectors with strictly positive first
coordinate whose tail belongs to the relative interior of `C` dilated by that coordinate. -/
theorem euclideanRelativeInterior_hull_heightOneSlice (n : Nat)
    (C : Set (EuclideanSpace Real (Fin n))) (hC : Convex Real C) (hCne : C.Nonempty) :
    let coords : EuclideanSpace Real (Fin (1 + n)) → (Fin (1 + n) → Real) :=
      EuclideanSpace.equiv (𝕜 := Real) (ι := Fin (1 + n))
    let first : EuclideanSpace Real (Fin (1 + n)) → Real := fun v => coords v 0
    let tail : EuclideanSpace Real (Fin (1 + n)) → EuclideanSpace Real (Fin n) :=
      fun v =>
        (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin n)).symm
          (fun i => coords v (Fin.natAdd 1 i))
    let S : Set (EuclideanSpace Real (Fin (1 + n))) := {v | first v = 1 ∧ tail v ∈ C}
    let K : Set (EuclideanSpace Real (Fin (1 + n))) :=
      (ConvexCone.hull Real S : Set (EuclideanSpace Real (Fin (1 + n))))
    euclideanRelativeInterior (1 + n) K =
      {v | 0 < first v ∧ tail v ∈ (first v) • euclideanRelativeInterior n C} := by
  classical
  let coords : EuclideanSpace Real (Fin (1 + n)) → (Fin (1 + n) → Real) :=
    EuclideanSpace.equiv (𝕜 := Real) (ι := Fin (1 + n))
  let first : EuclideanSpace Real (Fin (1 + n)) → Real := fun v => coords v 0
  let tail : EuclideanSpace Real (Fin (1 + n)) → EuclideanSpace Real (Fin n) :=
    fun v =>
      (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin n)).symm
        (fun i => coords v (Fin.natAdd 1 i))
  let S : Set (EuclideanSpace Real (Fin (1 + n))) := {v | first v = 1 ∧ tail v ∈ C}
  let K : Set (EuclideanSpace Real (Fin (1 + n))) :=
    (ConvexCone.hull Real S : Set (EuclideanSpace Real (Fin (1 + n))))
  let first1 : EuclideanSpace Real (Fin 1) → Real :=
    fun y => (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin 1) y) 0
  let append :
      EuclideanSpace Real (Fin 1) → EuclideanSpace Real (Fin n) →
        EuclideanSpace Real (Fin (1 + n)) :=
    fun y z =>
      (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin (1 + n))).symm
        ((Fin.appendIsometry 1 n)
          ((EuclideanSpace.equiv (𝕜 := Real) (ι := Fin 1)) y,
           (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin n)) z))
  let Cy : EuclideanSpace Real (Fin 1) → Set (EuclideanSpace Real (Fin n)) :=
    fun y => {z | append y z ∈ K}
  let D : Set (EuclideanSpace Real (Fin 1)) := {y | (Cy y).Nonempty}
  have hmain :
      euclideanRelativeInterior (1 + n) K =
        {v | 0 < first v ∧ tail v ∈ (first v) • euclideanRelativeInterior n C} := by
    have hKconv : Convex Real K := by
      simpa [K] using (ConvexCone.convex (C := ConvexCone.hull Real S))
    have hmem :
        ∀ v, v ∈ K ↔ 0 < first v ∧ tail v ∈ (first v) • C := by
      simpa [coords, first, tail, S, K] using
        (mem_K_iff_first_tail (n := n) (C := C) hC)
    have happend_first_tail :
        ∀ y z, first (append y z) = first1 y ∧ tail (append y z) = z := by
      intro y z
      simpa [coords, first, tail, append, first1] using
        (first_tail_append (n := n) (y := y) (z := z))
    have hCy :
        ∀ y, Cy y = {z | 0 < first1 y ∧ z ∈ first1 y • C} := by
      intro y
      ext z
      constructor
      · intro hz
        have hz' :
            0 < first (append y z) ∧ tail (append y z) ∈ (first (append y z)) • C :=
          (hmem (append y z)).1 hz
        rcases happend_first_tail y z with ⟨hfirst, htail⟩
        refine ⟨?_, ?_⟩
        · simpa [hfirst] using hz'.1
        · simpa [hfirst, htail] using hz'.2
      · intro hz
        rcases happend_first_tail y z with ⟨hfirst, htail⟩
        have hz' :
            0 < first (append y z) ∧ tail (append y z) ∈ (first (append y z)) • C := by
          refine ⟨?_, ?_⟩
          · simpa [hfirst] using hz.1
          · simpa [hfirst, htail] using hz.2
        exact (hmem (append y z)).2 hz'
    have hD : D = {y | 0 < first1 y} := by
      ext y; constructor
      · intro hy
        rcases hy with ⟨z, hz⟩
        have hz' : z ∈ {z | 0 < first1 y ∧ z ∈ first1 y • C} := by
          simpa [hCy y] using hz
        exact hz'.1
      · intro hy
        rcases hCne with ⟨x, hxC⟩
        have hz : first1 y • x ∈ {z | 0 < first1 y ∧ z ∈ first1 y • C} := by
          refine ⟨hy, ?_⟩
          exact ⟨x, hxC, rfl⟩
        have hz' : first1 y • x ∈ Cy y := by
          simpa [hCy y] using hz
        exact ⟨first1 y • x, hz'⟩
    have hD_open : IsOpen D := by
      have hcont : Continuous first1 := by
        exact
          (continuous_apply 0).comp
            (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin 1)).continuous
      simpa [hD, Set.preimage, Set.mem_setOf_eq] using (isOpen_Ioi.preimage hcont)
    have hD_nonempty : D.Nonempty := by
      let y0 : EuclideanSpace Real (Fin 1) :=
        (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin 1)).symm (fun _ => 1)
      refine ⟨y0, ?_⟩
      have : 0 < first1 y0 := by
        simp [first1, y0]
      simpa [hD] using this
    have hD_span : (affineSpan Real D : Set (EuclideanSpace Real (Fin 1))) = Set.univ := by
      have hspan := IsOpen.affineSpan_eq_top hD_open hD_nonempty
      ext x
      simp [hspan]
    have hriD : euclideanRelativeInterior 1 D = D := by
      calc
        euclideanRelativeInterior 1 D = interior D :=
          euclideanRelativeInterior_eq_interior_of_affineSpan_eq_univ 1 D hD_span
        _ = D := hD_open.interior_eq
    have hriCy :
        ∀ y, 0 < first1 y →
          euclideanRelativeInterior n (Cy y) = first1 y • euclideanRelativeInterior n C := by
      intro y hy
      have hCy_eq : Cy y = first1 y • C := by
        ext z
        simp [hCy y, hy]
      simpa [hCy_eq] using (euclideanRelativeInterior_smul n C hC (first1 y))
    have hsection :
        ∀ y z,
          append y z ∈ euclideanRelativeInterior (1 + n) K ↔
            y ∈ euclideanRelativeInterior 1 D ∧ z ∈ euclideanRelativeInterior n (Cy y) := by
      intro y z
      simpa [append, Cy, D] using
        (euclideanRelativeInterior_mem_iff_relativeInterior_section (m := 1) (p := n) (C := K)
          hKconv y z)
    ext v; constructor
    · intro hv
      let yz := (appendAffineEquiv 1 n).symm v
      let y := yz.1
      let z := yz.2
      have hv_append : append y z = v := by
        have h1 : append y z = appendAffineEquiv 1 n (y, z) := by
          simp [append, appendAffineEquiv_apply]
        have h2 : appendAffineEquiv 1 n (y, z) = v := by
          simp [y, z, yz]
        exact h1.trans h2
      have hfirst_tail : first v = first1 y ∧ tail v = z := by
        simpa [hv_append] using (happend_first_tail y z)
      have hv' : append y z ∈ euclideanRelativeInterior (1 + n) K := by
        simpa [hv_append] using hv
      rcases (hsection y z).1 hv' with ⟨hyD, hzCy⟩
      have hyD' : y ∈ D := by
        simpa [hriD] using hyD
      have hypos : 0 < first1 y := by
        have : y ∈ {y | 0 < first1 y} := by
          simpa [hD] using hyD'
        simpa using this
      have hzCy' : z ∈ first1 y • euclideanRelativeInterior n C := by
        have hri := hriCy y hypos
        simpa [hri] using hzCy
      have hpos : 0 < first v := by
        simpa [hfirst_tail.1] using hypos
      have htail : tail v ∈ first v • euclideanRelativeInterior n C := by
        simpa [hfirst_tail.1, hfirst_tail.2] using hzCy'
      exact ⟨hpos, htail⟩
    · rintro ⟨hpos, htail⟩
      let yz := (appendAffineEquiv 1 n).symm v
      let y := yz.1
      let z := yz.2
      have hv_append : append y z = v := by
        have h1 : append y z = appendAffineEquiv 1 n (y, z) := by
          simp [append, appendAffineEquiv_apply]
        have h2 : appendAffineEquiv 1 n (y, z) = v := by
          simp [y, z, yz]
        exact h1.trans h2
      have hfirst_tail : first v = first1 y ∧ tail v = z := by
        simpa [hv_append] using (happend_first_tail y z)
      have hypos : 0 < first1 y := by
        simpa [hfirst_tail.1] using hpos
      have hyD : y ∈ euclideanRelativeInterior 1 D := by
        have : y ∈ D := by
          have : y ∈ {y | 0 < first1 y} := by
            simpa using hypos
          simpa [hD] using this
        simpa [hriD] using this
      have hzCy : z ∈ euclideanRelativeInterior n (Cy y) := by
        have hz' : z ∈ first1 y • euclideanRelativeInterior n C := by
          simpa [hfirst_tail.1, hfirst_tail.2] using htail
        have hri := hriCy y hypos
        simpa [hri] using hz'
      have hv' : append y z ∈ euclideanRelativeInterior (1 + n) K := by
        exact (hsection y z).2 ⟨hyD, hzCy⟩
      simpa [hv_append] using hv'
  simpa [coords, first, tail, S, K] using hmain

namespace EuclideanSpace

/-- The convex cone generated by the slice at height one over `C`. -/
@[expose] def heightOneCone {n : ℕ} (C : Set (EuclideanSpace ℝ (Fin n))) :
    ConvexCone ℝ (EuclideanSpace ℝ (Fin (1 + n))) :=
  ConvexCone.hull ℝ {v | headCoord v = 1 ∧ tailCoords v ∈ C}

/-- Lifting a point to height one preserves relative interior membership from a nonempty
convex set to its generated cone. -/
lemma mem_relativeInterior_iff_liftHeightOne_mem (n : Nat)
    (C : Set (EuclideanSpace Real (Fin n))) (hC : Convex Real C) (hCne : C.Nonempty) :
    ∀ x, x ∈ euclideanRelativeInterior n C ↔
      liftHeightOne x ∈ euclideanRelativeInterior (1 + n)
        (heightOneCone C : Set (EuclideanSpace ℝ (Fin (1 + n)))) := by
  intro x
  have hri :
      euclideanRelativeInterior (1 + n) (heightOneCone C : Set _) =
        {v | 0 < headCoord v ∧ tailCoords v ∈ headCoord v • euclideanRelativeInterior n C} :=
    euclideanRelativeInterior_hull_heightOneSlice n C hC hCne
  rw [hri]
  simp [headCoord_liftHeightOne, tailCoords_liftHeightOne]

/-- A height-one vector belongs to the Minkowski sum of the relative interiors of the
cones over nonempty convex sets if and only if its tail is a convex combination of points
in their relative interiors with strictly positive weights. -/
lemma mem_sum_relativeInterior_heightOneCone_iff (n m : Nat)
    (C : Fin (Nat.succ m) → Set (EuclideanSpace Real (Fin n)))
    (hCne : ∀ i, (C i).Nonempty) (hCconv : ∀ i, Convex Real (C i)) :
    ∀ v, headCoord v = 1 →
      (v ∈ ∑ i, euclideanRelativeInterior (1 + n)
            (heightOneCone (C i) : Set (EuclideanSpace ℝ (Fin (1 + n)))) ↔
        ∃ (w : Fin (Nat.succ m) → ℝ) (x_i : Fin (Nat.succ m) → EuclideanSpace ℝ (Fin n)),
          (∀ i, 0 < w i) ∧ (Finset.univ.sum (fun i => w i) = 1) ∧
            (∀ i, x_i i ∈ euclideanRelativeInterior n (C i)) ∧
            tailCoords v = Finset.univ.sum (fun i => w i • x_i i)) := by
  classical
  intro v hvfirst
  let first := headCoord (n := n)
  let tail := tailCoords (n := n)
  let K : Fin (Nat.succ m) → Set (EuclideanSpace ℝ (Fin (1 + n))) :=
    fun i => heightOneCone (C i)
  have hriK :
      ∀ i,
        euclideanRelativeInterior (1 + n) (K i) =
          {v | 0 < first v ∧ tail v ∈ (first v) • euclideanRelativeInterior n (C i)} := by
    intro i
    exact euclideanRelativeInterior_hull_heightOneSlice n (C i) (hCconv i) (hCne i)
  constructor
  · intro hv
    rcases
        (Set.mem_finsetSum
            (t := (Finset.univ : Finset (Fin (Nat.succ m))))
            (f := fun i => euclideanRelativeInterior (1 + n) (K i)) v).1 hv with
      ⟨z, hzmem, rfl⟩
    have hzmem' : ∀ i, z i ∈ euclideanRelativeInterior (1 + n) (K i) := by
      intro i
      exact hzmem (i := i) (by simp)
    let w : Fin (Nat.succ m) → Real := fun i => first (z i)
    have hwpos : ∀ i, 0 < w i := by
      intro i
      have hz' :
          0 < first (z i) ∧
            tail (z i) ∈ (first (z i)) • euclideanRelativeInterior n (C i) := by
        simpa [hriK i] using hzmem' i
      simpa [w] using hz'.1
    have hx_i' :
        ∀ i,
          ∃ x, x ∈ euclideanRelativeInterior n (C i) ∧ tail (z i) = w i • x := by
      intro i
      have hz' :
          0 < first (z i) ∧
            tail (z i) ∈ (first (z i)) • euclideanRelativeInterior n (C i) := by
        simpa [hriK i] using hzmem' i
      rcases (Set.mem_smul_set.mp hz'.2) with ⟨x, hxri, hxeq⟩
      refine ⟨x, hxri, ?_⟩
      simpa [w] using hxeq.symm
    choose x_i hx_i_mem hx_i_eq using hx_i'
    have hfirst_sum :
        first (Finset.univ.sum (fun i => z i)) =
          Finset.univ.sum (fun i => first (z i)) := by
      simp [first, headCoord]
    have hsum : Finset.univ.sum (fun i => w i) = 1 := by
      have hfirst_eq :
          first (Finset.univ.sum (fun i => z i)) = Finset.univ.sum (fun i => w i) := by
        simpa [w] using hfirst_sum
      calc
        Finset.univ.sum (fun i => w i) =
            first (Finset.univ.sum (fun i => z i)) := by
          simpa using hfirst_eq.symm
        _ = 1 := hvfirst
    have htail_sum :
        tail (Finset.univ.sum (fun i => z i)) =
          Finset.univ.sum (fun i => tail (z i)) := by
      apply (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin n)).injective
      funext j
      simp [tail, tailCoords]
    have htail_eq :
        tail (Finset.univ.sum (fun i => z i)) =
          Finset.univ.sum (fun i => w i • x_i i) := by
      calc
        tail (Finset.univ.sum (fun i => z i)) =
            Finset.univ.sum (fun i => tail (z i)) := htail_sum
        _ = Finset.univ.sum (fun i => w i • x_i i) := by
          refine Finset.sum_congr rfl ?_
          intro i hi
          simp [hx_i_eq i]
    refine ⟨w, x_i, hwpos, hsum, hx_i_mem, ?_⟩
    simpa using htail_eq
  · intro hx
    rcases hx with ⟨w, x_i, hwpos, hsum, hx_i_mem, hxsum⟩
    let lift := liftHeightOne (n := n)
    let z : Fin (Nat.succ m) → EuclideanSpace Real (Fin (1 + n)) :=
      fun i => w i • lift (x_i i)
    have hzmem : ∀ i, z i ∈ euclideanRelativeInterior (1 + n) (K i) := by
      intro i
      have hfirst_lift : first (lift (x_i i)) = 1 := headCoord_liftHeightOne (x_i i)
      have htail_lift : tail (lift (x_i i)) = x_i i := tailCoords_liftHeightOne (x_i i)
      have hfirst_z : first (z i) = w i := by
        have h : first (w i • lift (x_i i)) = w i * first (lift (x_i i)) :=
          headCoord_smul n (w i) (lift (x_i i))
        simpa only [z, hfirst_lift, mul_one] using h
      have htail_z : tail (z i) = w i • x_i i := by
        have htail_smul :
            tail (w i • lift (x_i i)) = w i • tail (lift (x_i i)) := by
          exact tailCoords_smul n (w i) (lift (x_i i))
        simpa [z, htail_lift] using htail_smul
      have hmem :
          0 < first (z i) ∧ tail (z i) ∈ (first (z i)) • euclideanRelativeInterior n (C i) := by
        refine ⟨?_, ?_⟩
        · simpa [hfirst_z] using hwpos i
        · refine ⟨x_i i, hx_i_mem i, ?_⟩
          simp [hfirst_z, htail_z]
      simpa [hriK i] using hmem
    have hsum_z :
        Finset.univ.sum (fun i => z i) =
          lift (Finset.univ.sum (fun i => w i • x_i i)) := by
      exact sum_smul_liftHeightOne n m w x_i hsum
    have hfirst_tail_sum :
        first (lift (Finset.univ.sum (fun i => w i • x_i i))) = 1 ∧
          tail (lift (Finset.univ.sum (fun i => w i • x_i i))) =
            Finset.univ.sum (fun i => w i • x_i i) := by
      exact ⟨headCoord_liftHeightOne _, tailCoords_liftHeightOne _⟩
    have hv_eq :
        v = lift (Finset.univ.sum (fun i => w i • x_i i)) := by
      have hfirst_eq :
          first v = first (lift (Finset.univ.sum (fun i => w i • x_i i))) := by
        rw [hfirst_tail_sum.1]
        exact hvfirst
      have htail_eq :
          tail v = tail (lift (Finset.univ.sum (fun i => w i • x_i i))) := by
        simpa [hfirst_tail_sum.2] using hxsum
      exact eq_of_headCoord_tailCoords_eq n v _ hfirst_eq htail_eq
    have hv_eq' : v = Finset.univ.sum (fun i => z i) := by
      simpa [hsum_z.symm] using hv_eq
    refine
      (Set.mem_finsetSum
          (t := (Finset.univ : Finset (Fin (Nat.succ m))))
          (f := fun i => euclideanRelativeInterior (1 + n) (K i))
          (a := v)).2 ?_
    refine ⟨z, ?_, hv_eq'.symm⟩
    intro i hi
    exact hzmem i

end EuclideanSpace

section

open EuclideanSpace (headCoord tailCoords liftHeightOne heightOneCone tailLinearMap)

/-- The Minkowski sum of the height-one cones over a nonempty finite family of sets
is contained in the height-one cone over the convex hull of their union. -/
lemma sum_cones_subset_K0 (n m : Nat)
    (C : Fin (Nat.succ m) → Set (EuclideanSpace Real (Fin n))) :
    let C0 : Set (EuclideanSpace Real (Fin n)) := convexHull Real (⋃ i, C i)
    let coords : EuclideanSpace Real (Fin (1 + n)) → (Fin (1 + n) → Real) :=
      EuclideanSpace.equiv (𝕜 := Real) (ι := Fin (1 + n))
    let first : EuclideanSpace Real (Fin (1 + n)) → Real := fun v => coords v 0
    let tail : EuclideanSpace Real (Fin (1 + n)) → EuclideanSpace Real (Fin n) :=
      fun v =>
        (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin n)).symm
          (fun i => coords v (Fin.natAdd 1 i))
    let S0 : Set (EuclideanSpace Real (Fin (1 + n))) := {v | first v = 1 ∧ tail v ∈ C0}
    let K0 : Set (EuclideanSpace Real (Fin (1 + n))) :=
      (ConvexCone.hull Real S0 : Set (EuclideanSpace Real (Fin (1 + n))))
    let S : Fin (Nat.succ m) → Set (EuclideanSpace Real (Fin (1 + n))) :=
      fun i => {v | first v = 1 ∧ tail v ∈ C i}
    let K : Fin (Nat.succ m) → Set (EuclideanSpace Real (Fin (1 + n))) :=
      fun i => (ConvexCone.hull Real (S i) : Set (EuclideanSpace Real (Fin (1 + n))))
    (∑ i, K i) ⊆ K0 := by
  change
    let C0 := convexHull Real (⋃ i, C i)
    let K0 := (heightOneCone C0 : Set (EuclideanSpace Real (Fin (1 + n))))
    let K := fun i => (heightOneCone (C i) : Set (EuclideanSpace Real (Fin (1 + n))))
    (∑ i, K i) ⊆ K0
  classical
  intro C0 K0 K v hv
  have hKsub : ∀ i, K i ⊆ K0 := by
    intro i
    apply ConvexCone.hull_min
    intro x hx
    exact ConvexCone.subset_hull
      ⟨hx.1, subset_convexHull Real (⋃ i, C i) (Set.mem_iUnion.2 ⟨i, hx.2⟩)⟩
  rcases
      (Set.mem_finsetSum (t := (Finset.univ : Finset (Fin (Nat.succ m))))
          (f := fun i => K i) v).1 hv with ⟨z, hzmem, hsum⟩
  have hzmem' : ∀ i, z i ∈ K0 := by
    intro i
    exact hKsub i (hzmem (i := i) (by simp))
  have hsum_mem :
      (Finset.univ.sum (fun i => z i)) ∈ K0 := by
    have hsum_mem' :
        ∀ m : Nat,
          ∀ z : Fin (Nat.succ m) → EuclideanSpace Real (Fin (1 + n)),
            (∀ i, z i ∈ K0) →
              (Finset.univ.sum (fun i => z i)) ∈ K0 := by
      intro m
      induction m with
      | zero =>
          intro z hz
          simpa [Fin.sum_univ_one] using hz 0
      | succ m ih =>
          intro z hz
          have hz0 : z 0 ∈ K0 := hz 0
          have hz' : ∀ i : Fin (Nat.succ m), z (Fin.succ i) ∈ K0 := by
            intro i
            exact hz (Fin.succ i)
          have hsum' :
              (Finset.univ.sum (fun i : Fin (Nat.succ m) => z (Fin.succ i))) ∈ K0 :=
            ih _ hz'
          have hsum_eq :
              (Finset.univ.sum (fun i : Fin (Nat.succ (Nat.succ m)) => z i)) =
                z 0 +
                  Finset.univ.sum (fun i : Fin (Nat.succ m) => z (Fin.succ i)) := by
            simp [Fin.sum_univ_succ]
          have hsum_mem :
              z 0 +
                  Finset.univ.sum (fun i : Fin (Nat.succ m) => z (Fin.succ i)) ∈ K0 :=
            (heightOneCone C0).add_mem hz0 hsum'
          simpa [hsum_eq] using hsum_mem
    exact hsum_mem' m z hzmem'
  simpa [hsum] using hsum_mem

/-- The height-one slice over the convex hull of a nonempty finite family of nonempty
convex sets lies in the closure of the Minkowski sum of their height-one cones. -/
private lemma heightOneSlice_subset_closure_sum_cones (n m : Nat)
    (C : Fin (Nat.succ m) → Set (EuclideanSpace Real (Fin n)))
    (hCne : ∀ i, (C i).Nonempty) (hCconv : ∀ i, Convex Real (C i)) :
    let C0 := convexHull Real (⋃ i, C i)
    let K := fun i => (heightOneCone (C i) : Set (EuclideanSpace Real (Fin (1 + n))))
    {v | headCoord v = 1 ∧ tailCoords v ∈ C0} ⊆ closure (∑ i, K i) := by
  classical
  intro C0 K v hv
  obtain ⟨w, x_i, hw0, hsum, hx_i_mem, hxsum⟩ :=
    ReasLib.Analysis.Convex.exists_weights_points_of_mem_convexHull_iUnion
      m C hCne hCconv (tailCoords v) hv.2
  have hv_eq : v = liftHeightOne (tailCoords v) :=
    EuclideanSpace.eq_of_headCoord_tailCoords_eq n _ _
      (hv.1.trans (EuclideanSpace.headCoord_liftHeightOne _).symm)
      (EuclideanSpace.tailCoords_liftHeightOne _).symm
  refine (Metric.mem_closure_iff).2 ?_
  intro ε hε
  let M : Real :=
    ‖Finset.univ.sum (fun i => x_i i)‖ +
      (Nat.succ m : Real) * ‖Finset.univ.sum (fun i => w i • x_i i)‖
  have hMnonneg : 0 ≤ M := by
    have hm : 0 ≤ (Nat.succ m : Real) := by exact_mod_cast (Nat.zero_le _)
    have hsumw : 0 ≤ ‖Finset.univ.sum (fun i => w i • x_i i)‖ := norm_nonneg _
    have hsumx : 0 ≤ ‖Finset.univ.sum (fun i => x_i i)‖ := norm_nonneg _
    exact add_nonneg hsumx (mul_nonneg hm hsumw)
  let δ : Real := ε / (1 + M)
  have hδpos : 0 < δ := by
    have hden : 0 < 1 + M := by linarith
    exact div_pos hε hden
  have hδnonneg : 0 ≤ δ := le_of_lt hδpos
  let c : Real := 1 + (Nat.succ m : Real) * δ
  have hcpos : 0 < c := by
    have hm : 0 ≤ (Nat.succ m : Real) := by exact_mod_cast (Nat.zero_le _)
    have hmul : 0 ≤ (Nat.succ m : Real) * δ := mul_nonneg hm hδnonneg
    linarith
  let w' : Fin (Nat.succ m) → Real :=
    fun i => (w i + δ) / c
  have hw'pos : ∀ i, 0 < w' i := by
    intro i
    have hnum : 0 < w i + δ := by
      have hw0' : 0 ≤ w i := hw0 i
      linarith
    exact div_pos hnum hcpos
  let z : Fin (Nat.succ m) → EuclideanSpace Real (Fin (1 + n)) :=
    fun i => w' i • liftHeightOne (x_i i)
  have hzmem : ∀ i, z i ∈ K i := by
    intro i
    exact (heightOneCone (C i)).smul_mem (hw'pos i) (ConvexCone.subset_hull
      ⟨EuclideanSpace.headCoord_liftHeightOne _, by
        simpa only [EuclideanSpace.tailCoords_liftHeightOne] using hx_i_mem i⟩)
  have hsum_mem :
      Finset.univ.sum (fun i => z i) ∈ ∑ i, K i := by
    refine (Set.mem_finsetSum (t := (Finset.univ : Finset (Fin (Nat.succ m))))
      (f := fun i => K i) (a := Finset.univ.sum (fun i => z i))).2 ?_
    refine ⟨z, ?_, rfl⟩
    intro i hi
    exact hzmem i
  refine ⟨Finset.univ.sum (fun i => z i), hsum_mem, ?_⟩
  have hsum_w' : Finset.univ.sum (fun i => w' i) = 1 := by
    have hsum_add :
        Finset.univ.sum (fun i => w i + δ) =
          Finset.univ.sum (fun i => w i) +
            Finset.univ.sum (fun _ : Fin (Nat.succ m) => δ) := by
      simpa using
        (Finset.sum_add_distrib (s := (Finset.univ : Finset (Fin (Nat.succ m))))
          (f := fun i => w i) (g := fun _ : Fin (Nat.succ m) => δ))
    have hsum_const :
        Finset.univ.sum (fun _ : Fin (Nat.succ m) => (δ : Real)) =
          (Nat.succ m : Real) * δ := by
      simp
    calc
      Finset.univ.sum (fun i => w' i) =
          (Finset.univ.sum (fun i => w i + δ)) / c := by
        calc
          Finset.univ.sum (fun i => w' i) =
              Finset.univ.sum (fun i => (w i + δ) * c⁻¹) := by
            simp [w', div_eq_mul_inv]
          _ = (Finset.univ.sum (fun i => w i + δ)) * c⁻¹ := by
            simpa using
              (Finset.sum_mul (s := (Finset.univ : Finset (Fin (Nat.succ m))))
                (f := fun i => w i + δ) (a := c⁻¹)).symm
          _ = (Finset.univ.sum (fun i => w i + δ)) / c := by
            simp [div_eq_mul_inv]
      _ = (Finset.univ.sum (fun i => w i) + (Nat.succ m : Real) * δ) / c := by
        simp [hsum_add, hsum_const]
      _ = (1 + (Nat.succ m : Real) * δ) / c := by simp [hsum]
      _ = 1 := by
        have hne : (1 + (Nat.succ m : Real) * δ) ≠ 0 := by
          linarith [hcpos]
        calc
          (1 + (Nat.succ m : Real) * δ) / c =
              (1 + (Nat.succ m : Real) * δ) / (1 + (Nat.succ m : Real) * δ) := by
            simp [c]
          _ = 1 := by
            field_simp [hne]
  have hsum_z :
      Finset.univ.sum (fun i => z i) =
        liftHeightOne (Finset.univ.sum (fun i => w' i • x_i i)) := by
    exact EuclideanSpace.sum_smul_liftHeightOne n m w' x_i hsum_w'
  have hv_eq' : v = liftHeightOne (Finset.univ.sum (fun i => w i • x_i i)) := by
    simpa [hxsum] using hv_eq
  have hdist_eq :
      dist (Finset.univ.sum (fun i => z i)) v =
        ‖Finset.univ.sum (fun i => w' i • x_i i) -
          Finset.univ.sum (fun i => w i • x_i i)‖ := by
    calc
      dist (Finset.univ.sum (fun i => z i)) v =
          dist (liftHeightOne (Finset.univ.sum (fun i => w' i • x_i i)))
            (liftHeightOne (Finset.univ.sum (fun i => w i • x_i i))) := by
        simp [hsum_z, hv_eq']
      _ = dist (Finset.univ.sum (fun i => w' i • x_i i))
            (Finset.univ.sum (fun i => w i • x_i i)) := by
        exact EuclideanSpace.dist_liftHeightOne n
          (Finset.univ.sum (fun i => w' i • x_i i)) (Finset.univ.sum (fun i => w i • x_i i))
      _ = ‖Finset.univ.sum (fun i => w' i • x_i i) -
            Finset.univ.sum (fun i => w i • x_i i)‖ := by
        simpa using
          (dist_eq_norm (Finset.univ.sum (fun i => w' i • x_i i))
            (Finset.univ.sum (fun i => w i • x_i i)))
  have hperturb :
      ‖Finset.univ.sum (fun i => w' i • x_i i) -
          Finset.univ.sum (fun i => w i • x_i i)‖ ≤
        (δ / c) *
          (‖Finset.univ.sum (fun i => x_i i)‖ +
            (Nat.succ m : Real) * ‖Finset.univ.sum (fun i => w i • x_i i)‖) := by
    simpa [c, w'] using
      (ReasLib.Analysis.Convex.norm_weightedSum_perturb_le m w x_i hδnonneg)
  have hdist_le :
      dist (Finset.univ.sum (fun i => z i)) v ≤ (δ / c) * M := by
    simpa [hdist_eq, M] using hperturb
  have hcge : 1 ≤ c := by
    have hm : 0 ≤ (Nat.succ m : Real) := by exact_mod_cast (Nat.zero_le _)
    have hmul : 0 ≤ (Nat.succ m : Real) * δ := mul_nonneg hm hδnonneg
    linarith [c, hmul]
  have hδc_le : δ / c ≤ δ := by
    exact div_le_self hδnonneg hcge
  have hmul_le : (δ / c) * M ≤ δ * M :=
    mul_le_mul_of_nonneg_right hδc_le hMnonneg
  have hδM_lt : δ * M < ε := by
    have hden : 0 < 1 + M := by linarith [hMnonneg]
    have hMlt : M < 1 + M := by linarith
    have hmul : ε * M < ε * (1 + M) := by
      exact mul_lt_mul_of_pos_left hMlt hε
    have hdiv : (ε * M) / (1 + M) < ε :=
      (div_lt_iff₀ hden).2 hmul
    have hδM_eq : δ * M = (ε * M) / (1 + M) := by
      simp [δ, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]
    simpa [hδM_eq] using hdiv
  have hdist_lt : dist (Finset.univ.sum (fun i => z i)) v < ε :=
    lt_of_le_of_lt (le_trans hdist_le hmul_le) hδM_lt
  exact (by simpa [dist_comm] using hdist_lt)

/-- The height-one cone over the convex hull of a nonempty finite family of nonempty
convex sets lies in the closure of the Minkowski sum of their height-one cones. -/
lemma K0_subset_closure_sum_cones (n m : Nat)
    (C : Fin (Nat.succ m) → Set (EuclideanSpace Real (Fin n)))
    (hCne : ∀ i, (C i).Nonempty) (hCconv : ∀ i, Convex Real (C i)) :
    let C0 : Set (EuclideanSpace Real (Fin n)) := convexHull Real (⋃ i, C i)
    let coords : EuclideanSpace Real (Fin (1 + n)) → (Fin (1 + n) → Real) :=
      EuclideanSpace.equiv (𝕜 := Real) (ι := Fin (1 + n))
    let first : EuclideanSpace Real (Fin (1 + n)) → Real := fun v => coords v 0
    let tail : EuclideanSpace Real (Fin (1 + n)) → EuclideanSpace Real (Fin n) :=
      fun v =>
        (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin n)).symm
          (fun i => coords v (Fin.natAdd 1 i))
    let S0 : Set (EuclideanSpace Real (Fin (1 + n))) := {v | first v = 1 ∧ tail v ∈ C0}
    let K0 : Set (EuclideanSpace Real (Fin (1 + n))) :=
      (ConvexCone.hull Real S0 : Set (EuclideanSpace Real (Fin (1 + n))))
    let S : Fin (Nat.succ m) → Set (EuclideanSpace Real (Fin (1 + n))) :=
      fun i => {v | first v = 1 ∧ tail v ∈ C i}
    let K : Fin (Nat.succ m) → Set (EuclideanSpace Real (Fin (1 + n))) :=
      fun i => (ConvexCone.hull Real (S i) : Set (EuclideanSpace Real (Fin (1 + n))))
    K0 ⊆ closure (∑ i, K i) := by
  change
    let C0 := convexHull Real (⋃ i, C i)
    let K0 := (heightOneCone C0 : Set (EuclideanSpace Real (Fin (1 + n))))
    let K := fun i => (heightOneCone (C i) : Set (EuclideanSpace Real (Fin (1 + n))))
    K0 ⊆ closure (∑ i, K i)
  classical
  intro C0 K0 K
  let Ksum : ConvexCone Real (EuclideanSpace Real (Fin (1 + n))) :=
    { carrier := ∑ i, K i
      smul_mem' := by
        intro a ha x hx
        rcases
            (Set.mem_finsetSum
                (t := (Finset.univ : Finset (Fin (Nat.succ m))))
                (f := fun i => K i) x).1 hx with ⟨z, hzmem, rfl⟩
        refine
          (Set.mem_finsetSum
              (t := (Finset.univ : Finset (Fin (Nat.succ m))))
              (f := fun i => K i)
              (a • Finset.univ.sum (fun i => z i))).2 ?_
        refine ⟨fun i => a • z i, ?_, ?_⟩
        · intro i hi
          exact (heightOneCone (C i)).smul_mem ha (hzmem (i := i) hi)
        · have hsum :
              a • Finset.univ.sum (fun i => z i) =
                Finset.univ.sum (fun i => a • z i) := by
            simpa using
              (Finset.smul_sum (r := a) (f := fun i => z i)
                (s := (Finset.univ : Finset (Fin (Nat.succ m)))))
          simpa using hsum.symm
      add_mem' := by
        intro x hx y hy
        rcases
            (Set.mem_finsetSum
                (t := (Finset.univ : Finset (Fin (Nat.succ m))))
                (f := fun i => K i) x).1 hx with ⟨z1, hz1mem, rfl⟩
        rcases
            (Set.mem_finsetSum
                (t := (Finset.univ : Finset (Fin (Nat.succ m))))
                (f := fun i => K i) y).1 hy with ⟨z2, hz2mem, rfl⟩
        refine
          (Set.mem_finsetSum
              (t := (Finset.univ : Finset (Fin (Nat.succ m))))
              (f := fun i => K i)
              (Finset.univ.sum (fun i => z1 i) +
                Finset.univ.sum (fun i => z2 i))).2 ?_
        refine ⟨fun i => z1 i + z2 i, ?_, ?_⟩
        · intro i hi
          exact (heightOneCone (C i)).add_mem (hz1mem (i := i) hi) (hz2mem (i := i) hi)
        · simpa using
            (Finset.sum_add_distrib
              (s := (Finset.univ : Finset (Fin (Nat.succ m))))
              (f := fun i => z1 i) (g := fun i => z2 i)) }
  have hSlice : {v | headCoord v = 1 ∧ tailCoords v ∈ C0} ⊆
      (Ksum.closure : Set _) := by
    simpa only [ConvexCone.coe_closure, Ksum, ConvexCone.coe_mk, C0, K] using
      (heightOneSlice_subset_closure_sum_cones n m C hCne hCconv)
  have hK0 : K0 ⊆ (Ksum.closure : Set _) := ConvexCone.hull_min hSlice
  simpa only [ConvexCone.coe_closure, Ksum, ConvexCone.coe_mk] using hK0

/-- The relative interior of the convex hull of a finite family of nonempty convex
sets consists of convex combinations with strictly positive weights and one point
from the relative interior of each member. -/
theorem euclideanRelativeInterior_convexHull_iUnion_eq (n m : Nat)
    (C : Fin m → Set (EuclideanSpace Real (Fin n))) (hCne : ∀ i, (C i).Nonempty)
    (hCconv : ∀ i, Convex Real (C i)) :
    euclideanRelativeInterior n (convexHull Real (⋃ i, C i)) =
      {x | ∃ (w : Fin m → Real) (x_i : Fin m → EuclideanSpace Real (Fin n)),
          (∀ i, 0 < w i) ∧ (Finset.univ.sum (fun i => w i) = 1) ∧
            (∀ i, x_i i ∈ euclideanRelativeInterior n (C i)) ∧
            x = Finset.univ.sum (fun i => w i • x_i i)} := by
  classical
  cases m with
  | zero =>
      have hUnion :
          (⋃ i : Fin 0, C i) = (∅ : Set (EuclideanSpace Real (Fin n))) := by
        ext x; simp
      have hri_empty :
          euclideanRelativeInterior n (convexHull Real (⋃ i : Fin 0, C i)) =
            (∅ : Set (EuclideanSpace Real (Fin n))) := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro x hx
        have hx' :=
          (euclideanRelativeInterior_subset_closure n
              (convexHull Real (⋃ i : Fin 0, C i))).1 hx
        simp at hx'
      have hRHS :
          {x | ∃ (w : Fin 0 → Real) (x_i : Fin 0 → EuclideanSpace Real (Fin n)),
              (∀ i, 0 < w i) ∧ (Finset.univ.sum (fun i => w i) = 1) ∧
                (∀ i, x_i i ∈ euclideanRelativeInterior n (C i)) ∧
                x = Finset.univ.sum (fun i => w i • x_i i)} =
            (∅ : Set (EuclideanSpace Real (Fin n))) := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro x hx
        rcases hx with ⟨w, x_i, _hwpos, hsum, _hri, _hxsum⟩
        have : (0 : Real) = 1 := by
          simp at hsum
        linarith
      simpa [hRHS] using hri_empty
  | succ m =>
      let C0 : Set (EuclideanSpace Real (Fin n)) := convexHull Real (⋃ i, C i)
      have hC0conv : Convex Real C0 := by
        simpa [C0] using (convex_convexHull (s := ⋃ i, C i) (𝕜 := Real))
      have hUnion_ne : (⋃ i : Fin (Nat.succ m), C i).Nonempty := by
        rcases hCne 0 with ⟨x, hx⟩
        exact ⟨x, Set.mem_iUnion.2 ⟨0, hx⟩⟩
      have hC0ne : C0.Nonempty := by
        rcases hUnion_ne with ⟨x, hx⟩
        exact ⟨x, (subset_convexHull (𝕜 := Real) (s := ⋃ i, C i)) hx⟩
      let K0 := (heightOneCone C0 : Set (EuclideanSpace Real (Fin (1 + n))))
      let K := fun i => (heightOneCone (C i) : Set (EuclideanSpace Real (Fin (1 + n))))
      have hlift :
          ∀ x, x ∈ euclideanRelativeInterior n C0 ↔
            liftHeightOne x ∈ euclideanRelativeInterior (1 + n) K0 := by
        exact EuclideanSpace.mem_relativeInterior_iff_liftHeightOne_mem n C0 hC0conv hC0ne
      have hKconv : ∀ i, Convex Real (K i) := fun i => (heightOneCone (C i)).convex
      have hri_sum :
          euclideanRelativeInterior (1 + n) (∑ i, K i) =
            ∑ i, euclideanRelativeInterior (1 + n) (K i) := by
        simpa using
          (euclideanRelativeInterior_sum_eq (n := 1 + n) (m := m) (K := K) hKconv)
      have hri_eq :
          euclideanRelativeInterior (1 + n) K0 =
            euclideanRelativeInterior (1 + n) (∑ i, K i) := by
        have hK0conv : Convex Real K0 := (heightOneCone C0).convex
        have hsumconv : Convex Real (∑ i, K i) := by
          have hA :
              ∀ i ∈ (Finset.univ : Finset (Fin (Nat.succ m))),
                Convex Real (K i) := by
            intro i _hi
            exact hKconv i
          simpa using
            (convex_sum (s := Finset.univ) K hA)
        have hsum_subset : (∑ i, K i) ⊆ K0 := by
          exact sum_cones_subset_K0 n m C
        have hcl_subset : closure (∑ i, K i) ⊆ closure K0 :=
          closure_mono hsum_subset
        have hcl_subset' : closure K0 ⊆ closure (∑ i, K i) := by
          have hK0subset : K0 ⊆ closure (∑ i, K i) := by
            exact K0_subset_closure_sum_cones n m C hCne hCconv
          have h := closure_mono hK0subset
          simpa [closure_closure] using h
        have hcl_eq : closure K0 = closure (∑ i, K i) :=
          subset_antisymm hcl_subset' hcl_subset
        exact euclideanRelativeInterior_eq_of_closure_eq (1 + n) K0 (∑ i, K i)
          hK0conv hsumconv hcl_eq
      ext x; constructor
      · intro hx
        have hx' : liftHeightOne x ∈ euclideanRelativeInterior (1 + n) K0 := (hlift x).1 hx
        have hx'' : liftHeightOne x ∈ euclideanRelativeInterior (1 + n) (∑ i, K i) := by
          simpa [hri_eq] using hx'
        have hx''' :
            liftHeightOne x ∈ ∑ i, euclideanRelativeInterior (1 + n) (K i) := by
          simpa [hri_sum] using hx''
        have hfirst_tail :
            headCoord (liftHeightOne x) = 1 ∧ tailCoords (liftHeightOne x) = x := by
          exact ⟨EuclideanSpace.headCoord_liftHeightOne x, EuclideanSpace.tailCoords_liftHeightOne x⟩
        have hweights :
            ∃ (w : Fin (Nat.succ m) → Real)
              (x_i : Fin (Nat.succ m) → EuclideanSpace Real (Fin n)),
              (∀ i, 0 < w i) ∧ (Finset.univ.sum (fun i => w i) = 1) ∧
                (∀ i, x_i i ∈ euclideanRelativeInterior n (C i)) ∧
                tailCoords (liftHeightOne x) = Finset.univ.sum (fun i => w i • x_i i) := by
          have hmem' :
              ∀ v, headCoord v = 1 →
                (v ∈ ∑ i, euclideanRelativeInterior (1 + n) (K i) ↔
                  ∃ (w : Fin (Nat.succ m) → Real)
                    (x_i : Fin (Nat.succ m) → EuclideanSpace Real (Fin n)),
                    (∀ i, 0 < w i) ∧ (Finset.univ.sum (fun i => w i) = 1) ∧
                      (∀ i, x_i i ∈ euclideanRelativeInterior n (C i)) ∧
                      tailCoords v = Finset.univ.sum (fun i => w i • x_i i)) := by
            exact EuclideanSpace.mem_sum_relativeInterior_heightOneCone_iff n m C hCne hCconv
          have hmem_lift := hmem' (liftHeightOne x)
          have hmem_lift' := hmem_lift hfirst_tail.1
          exact (hmem_lift').1 hx'''
        rcases hweights with ⟨w, x_i, hwpos, hsum, hri, htail⟩
        refine ⟨w, x_i, hwpos, hsum, hri, ?_⟩
        simpa [hfirst_tail.2] using htail
      · intro hx
        rcases hx with ⟨w, x_i, hwpos, hsum, hri, hxsum⟩
        have hfirst_tail :
            headCoord (liftHeightOne x) = 1 ∧ tailCoords (liftHeightOne x) = x := by
          exact ⟨EuclideanSpace.headCoord_liftHeightOne x, EuclideanSpace.tailCoords_liftHeightOne x⟩
        have htail :
            tailCoords (liftHeightOne x) = Finset.univ.sum (fun i => w i • x_i i) := by
          calc
            tailCoords (liftHeightOne x) = x := hfirst_tail.2
            _ = Finset.univ.sum (fun i => w i • x_i i) := hxsum
        have hmem_sum :
            liftHeightOne x ∈ ∑ i, euclideanRelativeInterior (1 + n) (K i) := by
          have hmem' :
              ∀ v, headCoord v = 1 →
                (v ∈ ∑ i, euclideanRelativeInterior (1 + n) (K i) ↔
                  ∃ (w : Fin (Nat.succ m) → Real)
                    (x_i : Fin (Nat.succ m) → EuclideanSpace Real (Fin n)),
                    (∀ i, 0 < w i) ∧ (Finset.univ.sum (fun i => w i) = 1) ∧
                      (∀ i, x_i i ∈ euclideanRelativeInterior n (C i)) ∧
                      tailCoords v = Finset.univ.sum (fun i => w i • x_i i)) := by
            exact EuclideanSpace.mem_sum_relativeInterior_heightOneCone_iff n m C hCne hCconv
          have hweights :
              ∃ (w : Fin (Nat.succ m) → Real)
                (x_i : Fin (Nat.succ m) → EuclideanSpace Real (Fin n)),
                (∀ i, 0 < w i) ∧ (Finset.univ.sum (fun i => w i) = 1) ∧
                  (∀ i, x_i i ∈ euclideanRelativeInterior n (C i)) ∧
                  tailCoords (liftHeightOne x) = Finset.univ.sum (fun i => w i • x_i i) := by
            exact ⟨w, x_i, hwpos, hsum, hri, htail⟩
          have hmem_lift := hmem' (liftHeightOne x)
          have hmem_lift' := hmem_lift hfirst_tail.1
          exact (hmem_lift').2 hweights
        have hx'' : liftHeightOne x ∈ euclideanRelativeInterior (1 + n) (∑ i, K i) := by
          simpa [hri_sum] using hmem_sum
        have hx' : liftHeightOne x ∈ euclideanRelativeInterior (1 + n) K0 := by
          simpa [hri_eq] using hx''
        exact (hlift x).2 hx'

open scoped BigOperators in
/-- A convex combination with strictly positive weights lies in the relative interior of
the convex hull of the finite point family. -/
lemma mem_euclideanRelativeInterior_convexHull_of_strict_combination {n k : ℕ}
    (p : Fin k → Fin n → ℝ) (a : Fin k → ℝ) (ha : ∀ i, 0 < a i) (hsum : ∑ i, a i = 1) :
    (∑ i, a i • p i) ∈ euclideanRelativeInterior_fin n (convexHull ℝ (Set.range p)) := by
  classical
  let e := (EuclideanSpace.equiv (ι := Fin n) (𝕜 := ℝ))
  let pE : Fin k → EuclideanSpace ℝ (Fin n) := fun i => e.symm (p i)
  have hsumE :
      e.symm (∑ i, a i • p i) = ∑ i, a i • pE i := by
    classical
    calc
      e.symm (∑ i, a i • p i) = ∑ i, e.symm (a i • p i) := by
        change
          e.symm.toLinearMap (∑ i ∈ (Finset.univ : Finset (Fin k)), a i • p i) =
            ∑ i ∈ (Finset.univ : Finset (Fin k)), e.symm.toLinearMap (a i • p i)
        exact
          map_sum (g := e.symm.toLinearMap) (f := fun i => a i • p i)
            (s := (Finset.univ : Finset (Fin k)))
      _ = ∑ i, a i • pE i := by
        refine Finset.sum_congr rfl ?_
        intro i _hi
        have hterm : e.symm (a i • p i) = a i • e.symm (p i) := by
          exact e.symm.map_smul (a i) (p i)
        dsimp [pE]
        exact hterm
  have himage :
      e.symm '' convexHull ℝ (Set.range p) = convexHull ℝ (Set.range pE) := by
    have himage' :
        e.symm '' Set.range p = Set.range pE := by
      ext x
      constructor
      · rintro ⟨y, ⟨i, rfl⟩, rfl⟩
        exact ⟨i, rfl⟩
      · rintro ⟨i, rfl⟩
        exact ⟨p i, ⟨i, rfl⟩, rfl⟩
    simpa [himage'] using
      (LinearMap.image_convexHull (f := e.symm.toLinearMap) (s := Set.range p))
  have hxE :
      (∑ i, a i • pE i) ∈ euclideanRelativeInterior n (convexHull ℝ (Set.range pE)) := by
    let C : Fin k → Set (EuclideanSpace ℝ (Fin n)) := fun i => ({pE i} : Set _)
    have hCne : ∀ i, (C i).Nonempty := by
      intro i
      exact ⟨pE i, by simp [C]⟩
    have hCconv : ∀ i, Convex ℝ (C i) := by
      intro i
      change Convex ℝ ({pE i} : Set (EuclideanSpace ℝ (Fin n)))
      exact convex_singleton (pE i)
    have hri :
        euclideanRelativeInterior n (convexHull ℝ (⋃ i, C i)) =
          {x | ∃ (w : Fin k → ℝ) (x_i : Fin k → EuclideanSpace ℝ (Fin n)),
              (∀ i, 0 < w i) ∧ (∑ i, w i = 1) ∧
                (∀ i, x_i i ∈ euclideanRelativeInterior n (C i)) ∧
                x = ∑ i, w i • x_i i} := by
      simpa using
        (euclideanRelativeInterior_convexHull_iUnion_eq (n := n) (m := k) (C := C) hCne hCconv)
    have hUnion : (⋃ i, C i) = Set.range pE := by
      ext x
      constructor
      · intro hx
        rcases Set.mem_iUnion.1 hx with ⟨i, hi⟩
        refine ⟨i, ?_⟩
        simpa [C, Set.mem_singleton_iff, eq_comm] using hi
      · rintro ⟨i, rfl⟩
        exact Set.mem_iUnion.2 ⟨i, by simp [C]⟩
    have hx :
        (∑ i, a i • pE i) ∈
          {x | ∃ (w : Fin k → ℝ) (x_i : Fin k → EuclideanSpace ℝ (Fin n)),
              (∀ i, 0 < w i) ∧ (∑ i, w i = 1) ∧
                (∀ i, x_i i ∈ euclideanRelativeInterior n (C i)) ∧
                x = ∑ i, w i • x_i i} := by
      refine ⟨a, pE, ha, hsum, ?_, by simp⟩
      intro i
      have hri_singleton :
          euclideanRelativeInterior n (C i) = (C i) := by
        simpa [euclideanRelativelyOpen] using (euclideanRelativelyOpen_singleton n (pE i))
      rw [hri_singleton]
      simp [C]
    have hx' :
        (∑ i, a i • pE i) ∈ euclideanRelativeInterior n (convexHull ℝ (⋃ i, C i)) := by
      simpa [hri] using hx
    simpa [hUnion] using hx'
  have hxE' :
      e.symm (∑ i, a i • p i) ∈
        euclideanRelativeInterior n (e.symm '' convexHull ℝ (Set.range p)) := by
    simpa [himage, hsumE] using hxE
  exact (mem_euclideanRelativeInterior_fin_iff (n := n) (C := convexHull ℝ (Set.range p))
    (x := ∑ i, a i • p i)).2 hxE'

/-- The tail projection of the height-one cone over a convex set is the convex cone
generated by that set. -/
lemma tail_image_cone_eq_convexCone_hull (n : Nat)
    (C : Set (EuclideanSpace Real (Fin n))) (hC : Convex Real C) :
    let coords : EuclideanSpace Real (Fin (1 + n)) → (Fin (1 + n) → Real) :=
      EuclideanSpace.equiv (𝕜 := Real) (ι := Fin (1 + n))
    let first : EuclideanSpace Real (Fin (1 + n)) → Real := fun v => coords v 0
    let tail : EuclideanSpace Real (Fin (1 + n)) → EuclideanSpace Real (Fin n) :=
      fun v =>
        (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin n)).symm
          (fun i => coords v (Fin.natAdd 1 i))
    let S : Set (EuclideanSpace Real (Fin (1 + n))) := {v | first v = 1 ∧ tail v ∈ C}
    let K : Set (EuclideanSpace Real (Fin (1 + n))) :=
      (ConvexCone.hull Real S : Set (EuclideanSpace Real (Fin (1 + n))))
    let A : EuclideanSpace Real (Fin (1 + n)) →ₗ[Real] EuclideanSpace Real (Fin n) :=
      (LinearMap.snd (R := Real) (M := EuclideanSpace Real (Fin 1))
          (M₂ := EuclideanSpace Real (Fin n))).comp
        (appendAffineEquiv 1 n).symm.linear.toLinearMap
    A '' K = (ConvexCone.hull Real C : Set (EuclideanSpace Real (Fin n))) := by
  change
    tailLinearMap n '' (heightOneCone C : Set (EuclideanSpace Real (Fin (1 + n)))) =
      (ConvexCone.hull Real C : Set (EuclideanSpace Real (Fin n)))
  have htailMap : ∀ v, tailLinearMap n v = tailCoords v := tail_linearMap_apply n
  have hmem (v : EuclideanSpace Real (Fin (1 + n))) :
      v ∈ heightOneCone C ↔ 0 < headCoord v ∧ tailCoords v ∈ headCoord v • C :=
    mem_K_iff_first_tail n C hC (v := v)
  ext v
  constructor
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨hr, htail⟩ := (hmem u).1 hu
    exact (ConvexCone.mem_hull_of_convex hC).2
      ⟨headCoord u, hr, by simpa only [htailMap] using htail⟩
  · intro hv
    obtain ⟨r, hr, x, hx, rfl⟩ := (ConvexCone.mem_hull_of_convex hC).1 hv
    have hlift : liftHeightOne x ∈ heightOneCone C :=
      ConvexCone.subset_hull ⟨EuclideanSpace.headCoord_liftHeightOne x, by
        simpa only [EuclideanSpace.tailCoords_liftHeightOne] using hx⟩
    refine ⟨r • liftHeightOne x, (heightOneCone C).smul_mem hr hlift, ?_⟩
    rw [htailMap, EuclideanSpace.tailCoords_smul, EuclideanSpace.tailCoords_liftHeightOne]

/-- The tail projection of the relative interior of the height-one cone over a nonempty
convex set consists of positive dilations of its relative-interior points. -/
lemma EuclideanSpace.tail_image_ri_heightOneCone (n : Nat)
    (C : Set (EuclideanSpace Real (Fin n))) (hC : Convex Real C) (hCne : C.Nonempty) :
    tailLinearMap n '' euclideanRelativeInterior (1 + n)
        (heightOneCone C : Set (EuclideanSpace Real (Fin (1 + n)))) =
      {v | ∃ r : Real, 0 < r ∧ ∃ x : EuclideanSpace Real (Fin n),
          x ∈ euclideanRelativeInterior n C ∧ v = r • x} := by
  have hri :
      euclideanRelativeInterior (1 + n) (heightOneCone C : Set _) =
        {v | 0 < headCoord v ∧ tailCoords v ∈ headCoord v • euclideanRelativeInterior n C} :=
    euclideanRelativeInterior_hull_heightOneSlice n C hC hCne
  have htailMap : ∀ v, tailLinearMap n v = tailCoords v := tail_linearMap_apply n
  rw [hri]
  ext v
  constructor
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨hr, htail⟩ := hu
    obtain ⟨x, hx, heq⟩ := Set.mem_smul_set.mp htail
    exact ⟨headCoord u, hr, x, hx, (htailMap u).trans heq.symm⟩
  · rintro ⟨r, hr, x, hx, rfl⟩
    have hhead : headCoord (r • liftHeightOne x) = r := by
      rw [EuclideanSpace.headCoord_smul, EuclideanSpace.headCoord_liftHeightOne, mul_one]
    have htail : tailCoords (r • liftHeightOne x) = r • x := by
      rw [EuclideanSpace.tailCoords_smul, EuclideanSpace.tailCoords_liftHeightOne]
    refine ⟨r • liftHeightOne x, ⟨hhead.symm ▸ hr, ?_⟩, (htailMap _).trans htail⟩
    rw [hhead, htail]
    exact Set.smul_mem_smul_set hx

/-- The relative interior of the convex cone generated by a nonempty convex set `C`
consists of the vectors `r • x` with `r > 0` and `x` in the relative interior of `C`. -/
theorem euclideanRelativeInterior_convexConeGenerated_eq_smul (n : Nat)
    (C : Set (EuclideanSpace Real (Fin n))) (hC : Convex Real C) (hCne : C.Nonempty) :
    let K : Set (EuclideanSpace Real (Fin n)) :=
      (ConvexCone.hull Real C : Set (EuclideanSpace Real (Fin n)))
    euclideanRelativeInterior n K =
      {v | ∃ r : Real, 0 < r ∧ ∃ x : EuclideanSpace Real (Fin n),
          x ∈ euclideanRelativeInterior n C ∧ v = r • x} := by
  have hri := (euclideanRelativeInterior_image_linearMap_eq_and_image_closure_subset
    (n := 1 + n) (m := n) (C := (heightOneCone C : Set _))
    (heightOneCone C).convex (tailLinearMap n)).1
  have himage :
      tailLinearMap n '' (heightOneCone C : Set (EuclideanSpace Real (Fin (1 + n)))) =
        (ConvexCone.hull Real C : Set (EuclideanSpace Real (Fin n))) :=
    tail_image_cone_eq_convexCone_hull n C hC
  rw [himage, EuclideanSpace.tail_image_ri_heightOneCone n C hC hCne] at hri
  exact hri

end

namespace EuclideanSpace

/-- The height-one cone over a nonempty set is nonempty. -/
lemma heightOneCone_nonempty {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))}
    (hC : C.Nonempty) : (heightOneCone C : Set (EuclideanSpace ℝ (Fin (1 + n)))).Nonempty := by
  obtain ⟨x, hx⟩ := hC
  exact ⟨liftHeightOne x, ConvexCone.subset_hull
    ⟨headCoord_liftHeightOne x, by simpa only [tailCoords_liftHeightOne] using hx⟩⟩

/-- The coordinate image of the height-one cone is a convex cone. -/
lemma isConvexCone_image_heightOneCone {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))} :
    IsConvexCone (1 + n)
      (EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin (1 + n)) '' (heightOneCone C : Set _)) := by
  let e := EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin (1 + n))
  change IsConvexCone (1 + n) (e.toLinearMap '' (heightOneCone C : Set _))
  rw [← ConvexCone.coe_map]
  let K := (heightOneCone C).map e.toLinearMap
  exact ⟨fun _ hx _ ht => K.smul_mem ht hx, K.convex⟩

end EuclideanSpace
