/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Yunxi Duan, Zaiwen Wen, Xinyi Guo, Yijie Wang, Yuhao Jiang, Weiran Shi
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Affine.MazurUlam
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import ReasLib.LinearAlgebra.Pi
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.LinearAlgebra.Projection
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import ReasLib.Analysis.AffineSpace.Hyperplane

/-!
# Affine coordinates and coordinate blocks in Euclidean space

An affine automorphism can put an affine span of dimension `m` into the
coordinate subspace with all entries from index `m` onward zero. This
subspace is affinely equivalent to the space of the first `m` coordinates.

Appending coordinate blocks realizes products of sets and commutes with
affine span and closure. Block projections describe coordinate sections,
and projecting a suitable intersection with a graph describes a linear
preimage. The height-one lift prepends a coordinate of value one and
preserves distances and affine combinations.

A linear functional is given by the inner product with its vector of
values on the coordinate basis. In coordinates, the orthogonal complement
of a linear map's range is the kernel of its adjoint.

## References

* R. Tyrrell Rockafellar, *Convex Analysis*, Sections 6, 7, 14, and 16.
-/

@[expose] public section

noncomputable section

open scoped Pointwise

/-- Affine equivalences send affine spans to affine spans of the images. -/
lemma affineSpan_image_affineEquiv (n : Nat) (C : Set (EuclideanSpace Real (Fin n)))
    (e : EuclideanSpace Real (Fin n) ≃ᵃ[Real] EuclideanSpace Real (Fin n)) :
    e '' (affineSpan Real C : Set (EuclideanSpace Real (Fin n))) =
      (affineSpan Real (e '' C) : Set (EuclideanSpace Real (Fin n))) := by
  have h :=
    (AffineSubspace.map_span (k := Real) (f := e.toAffineMap) (s := C) :
      (affineSpan Real C).map e.toAffineMap = affineSpan Real (e '' C))
  ext y; constructor
  · intro hy
    have hy' : y ∈ ((affineSpan Real C).map e.toAffineMap : Set _) := by
      simpa [AffineSubspace.coe_map] using hy
    simpa [h] using hy'
  · intro hy
    have hy' : y ∈ ((affineSpan Real C).map e.toAffineMap : Set _) := by
      simpa [h] using hy
    simpa [AffineSubspace.coe_map] using hy'

/-- The coordinate subspace where coordinates `m, ..., n-1` vanish. -/
def coordinateSubspace (n m : Nat) : Set (EuclideanSpace Real (Fin n)) :=
  {x | ∀ i : Fin n, m ≤ (i : Nat) → x i = 0}

/-- If a nonempty set in `ℝⁿ` has an affine span of dimension `m`, an affine automorphism
carries that span onto the coordinate copy of `ℝᵐ` specified by vanishing coordinates
at indices at least `m`. -/
theorem exists_affineEquiv_affineSpan_eq_coordinateSubspace (n m : Nat)
    (C : Set (EuclideanSpace Real (Fin n))) (hCnonempty : C.Nonempty)
    (hCdim : Module.finrank Real (affineSpan Real C).direction = m) :
    ∃ T : EuclideanSpace Real (Fin n) ≃ᵃ[Real] EuclideanSpace Real (Fin n),
      T '' (affineSpan Real C : Set (EuclideanSpace Real (Fin n))) =
        coordinateSubspace n m := by
  classical
  let V := EuclideanSpace Real (Fin n)
  let S : AffineSubspace Real V := affineSpan Real C
  let W : Submodule Real V := S.direction
  obtain ⟨p, hpC⟩ := hCnonempty
  have hpS : p ∈ (S : Set V) := subset_affineSpan (k := Real) (s := C) hpC
  obtain ⟨W', hW'⟩ := Submodule.exists_isCompl W
  have hWdim : Module.finrank Real W = m := by
    simpa [W, S] using hCdim
  have hsum :
      Module.finrank Real W + Module.finrank Real W' = n := by
    have hsum' :
        Module.finrank Real W + Module.finrank Real W' =
          Module.finrank Real V := by
      simpa using
        (Submodule.finrank_add_eq_of_isCompl (K := Real) (V := V) (U := W) (W := W') hW')
    simpa [V, finrank_euclideanSpace_fin] using hsum'
  have hsum' : m + Module.finrank Real W' = n := by
    calc
      m + Module.finrank Real W' = Module.finrank Real W + Module.finrank Real W' := by
        simp [hWdim]
      _ = n := hsum
  have hmn : m ≤ n := by
    exact Nat.le.intro hsum'
  have hW'fin : Module.finrank Real W' = n - m := by
    apply Nat.add_left_cancel
    calc
      m + Module.finrank Real W' = n := hsum'
      _ = m + (n - m) := (Nat.add_sub_of_le hmn).symm
  have eW : W ≃ₗ[Real] EuclideanSpace Real (Fin m) :=
    LinearEquiv.ofFinrankEq _ _ (by
      calc
        Module.finrank Real W = m := hWdim
        _ = Module.finrank Real (EuclideanSpace Real (Fin m)) := by
          simp)
  have eW' : W' ≃ₗ[Real] EuclideanSpace Real (Fin (n - m)) :=
    LinearEquiv.ofFinrankEq _ _ (by
      calc
        Module.finrank Real W' = n - m := hW'fin
        _ = Module.finrank Real (EuclideanSpace Real (Fin (n - m))) := by
          simp)
  let e_split : V ≃ₗ[Real] W × W' :=
    (Submodule.prodEquivOfIsCompl W W' hW').symm
  let e_prod := LinearEquiv.prodCongr eW eW'
  let e_m : EuclideanSpace Real (Fin m) ≃ₗ[Real] (Fin m → ℝ) :=
    (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin m)).toLinearEquiv
  let e_p : EuclideanSpace Real (Fin (n - m)) ≃ₗ[Real] (Fin (n - m) → ℝ) :=
    (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin (n - m))).toLinearEquiv
  let e_n : EuclideanSpace Real (Fin n) ≃ₗ[Real] (Fin n → ℝ) :=
    (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin n)).toLinearEquiv
  have hmln : m + (n - m) = n := Nat.add_sub_of_le hmn
  let e_sum :
      ((Fin m → ℝ) × (Fin (n - m) → ℝ)) ≃ₗ[Real] (Fin m ⊕ Fin (n - m) → ℝ) :=
    (LinearEquiv.sumArrowLequivProdArrow (Fin m) (Fin (n - m)) ℝ ℝ).symm
  let e_reindex :
      (Fin m ⊕ Fin (n - m) → ℝ) ≃ₗ[Real] (Fin (m + (n - m)) → ℝ) :=
    LinearEquiv.piCongrLeft (R := ℝ) (φ := fun _ => ℝ) finSumFinEquiv
  let e_reindex' :
      (Fin (m + (n - m)) → ℝ) ≃ₗ[Real] (Fin n → ℝ) :=
    LinearEquiv.piCongrLeft (R := ℝ) (φ := fun _ => ℝ) (finCongr hmln)
  let e_append_fun' :
      ((Fin m → ℝ) × (Fin (n - m) → ℝ)) ≃ₗ[Real] (Fin n → ℝ) :=
    LinearEquiv.trans e_sum (LinearEquiv.trans e_reindex e_reindex')
  let e_append :
      (EuclideanSpace Real (Fin m) × EuclideanSpace Real (Fin (n - m)))
        ≃ₗ[Real] V := by
    exact (LinearEquiv.trans (LinearEquiv.prodCongr e_m e_p) e_append_fun').trans e_n.symm
  let A : V ≃ₗ[Real] V :=
    LinearEquiv.trans e_split (LinearEquiv.trans e_prod e_append)
  let T : V ≃ᵃ[Real] V := AffineEquiv.ofLinearEquiv A p 0
  refine ⟨T, ?_⟩
  have hTimage :
      T '' (S : Set V) = A '' (W : Set V) := by
    ext z; constructor
    · rintro ⟨x, hxS, rfl⟩
      refine ⟨x -ᵥ p, ?_, ?_⟩
      · exact (AffineSubspace.vsub_right_mem_direction_iff_mem (s := S) hpS x).2 hxS
      · simp [T, AffineEquiv.ofLinearEquiv_apply]
    · rintro ⟨v, hvW, rfl⟩
      refine ⟨v +ᵥ p, ?_, ?_⟩
      · exact AffineSubspace.vadd_mem_of_mem_direction hvW hpS
      · simp [T, AffineEquiv.ofLinearEquiv_apply]
  have hAimage :
      A '' (W : Set V) = coordinateSubspace n m := by
    ext z; constructor
    · rintro ⟨v, hvW, rfl⟩
      have hv' : e_split v = (⟨v, hvW⟩, 0) := by
        simpa [e_split] using
          (Submodule.prodEquivOfIsCompl_symm_apply_left (p := W) (q := W') hW' ⟨v, hvW⟩)
      let g : Fin n → ℝ :=
        (LinearEquiv.piCongrLeft (R := ℝ) (φ := fun _ : Fin n => ℝ) (finCongr hmln))
          ((LinearEquiv.piCongrLeft (R := ℝ) (φ := fun _ : Fin (m + (n - m)) => ℝ) finSumFinEquiv)
            ((LinearEquiv.sumArrowLequivProdArrow (Fin m) (Fin (n - m)) ℝ ℝ).symm
              (e_m (eW ⟨v, hvW⟩), 0)))
      -- show the coordinates past m vanish
      have hg : ∀ i : Fin n, m ≤ (i : Nat) → g i = 0 := by
        intro i hi
        have hi' : m ≤ ((finCongr hmln).symm i : Nat) := by
          simpa using hi
        have hj_lt : (i : Nat) - m < n - m := by
          exact Nat.sub_lt_sub_right (a := (i : Nat)) (b := n) (c := m) hi i.is_lt
        let j : Fin (n - m) := ⟨(i : Nat) - m, hj_lt⟩
        have hij : (finCongr hmln).symm i = Fin.natAdd m j := by
          ext
          simp [Fin.natAdd, j, Nat.add_sub_of_le hi]
        dsimp [g]
        rw [piCongrLeft_apply_const, piCongrLeft_apply_const, hij]
        simp
      intro i hi
      have hg' : g i = 0 := hg i hi
      have hfun : e_n (A v) = g := by
        have hA : A v = e_n.symm g := by
          simp [A, e_split, e_prod, e_append, e_append_fun', e_sum, e_reindex, e_reindex', hv', g]
        simp [hA]
      have hAv : (A v).ofLp i = g i := by
        simpa [e_n, EuclideanSpace.equiv, PiLp.coe_continuousLinearEquiv] using
          congrArg (fun f => f i) hfun
      simpa [hAv] using hg'
    · intro hz
      refine ⟨A.symm z, ?_, by simp⟩
      have hz' : ∀ i : Fin n, m ≤ (i : Nat) → (e_n z) i = 0 := by
        change ∀ i : Fin n, m ≤ (i : Nat) → z i = 0 at hz
        simpa [e_n, EuclideanSpace.equiv, PiLp.coe_continuousLinearEquiv] using hz
      have hzero : (e_append_fun'.symm (e_n z)).2 = 0 := by
        ext j
        have hj : m ≤ ((finCongr hmln) (Fin.natAdd m j) : Nat) := by
          simp [Fin.natAdd]
        have hzj : (e_n z) ((finCongr hmln) (Fin.natAdd m j)) = 0 := hz' _ hj
        simpa [e_append_fun', e_sum, e_reindex, e_reindex', LinearEquiv.symm_trans_apply, hzj]
      have hsplit : (e_split (A.symm z)).2 = 0 := by
        simpa [A, e_split, e_prod, e_append, LinearEquiv.symm_trans_apply, LinearEquiv.trans_apply,
          LinearEquiv.prodCongr_symm, LinearEquiv.prodCongr_apply] using hzero
      exact
        (Submodule.prodEquivOfIsCompl_symm_apply_snd_eq_zero (p := W) (q := W') hW').1 hsplit
  exact hTimage.trans hAimage

/-- The direct sum of two sets in finite Euclidean spaces is the image of their product
under coordinate concatenation. -/
def directSumSetEuclidean (m p : Nat)
    (C1 : Set (EuclideanSpace Real (Fin m))) (C2 : Set (EuclideanSpace Real (Fin p))) :
    Set (EuclideanSpace Real (Fin (m + p))) :=
  (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin (m + p))).symm ''
    ((Fin.appendIsometry m p) '' Set.prod
      ((EuclideanSpace.equiv (𝕜 := Real) (ι := Fin m)) '' C1)
      ((EuclideanSpace.equiv (𝕜 := Real) (ι := Fin p)) '' C2))

/-- The append map on Euclidean spaces is a homeomorphism. -/
noncomputable def EuclideanSpace.appendHomeomorph (m p : Nat) :
    (EuclideanSpace Real (Fin m) × EuclideanSpace Real (Fin p)) ≃ₜ
      EuclideanSpace Real (Fin (m + p)) :=
  (Homeomorph.prodCongr
      (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin m)).toHomeomorph
      (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin p)).toHomeomorph
    ).trans
    ((Fin.appendIsometry m p).toHomeomorph.trans
      (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin (m + p))).symm.toHomeomorph)

/-- The append map on Euclidean spaces is an affine equivalence. -/
noncomputable def appendAffineEquiv (m p : Nat) :
    (EuclideanSpace Real (Fin m) × EuclideanSpace Real (Fin p)) ≃ᵃ[Real]
      EuclideanSpace Real (Fin (m + p)) :=
by
  let e_m : EuclideanSpace Real (Fin m) ≃ᵃ[Real] (Fin m → ℝ) :=
    (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin m)).toLinearEquiv.toAffineEquiv
  let e_p : EuclideanSpace Real (Fin p) ≃ᵃ[Real] (Fin p → ℝ) :=
    (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin p)).toLinearEquiv.toAffineEquiv
  let e_mp : EuclideanSpace Real (Fin (m + p)) ≃ᵃ[Real] (Fin (m + p) → ℝ) :=
    (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin (m + p))).toLinearEquiv.toAffineEquiv
  let e_prod : (EuclideanSpace Real (Fin m) × EuclideanSpace Real (Fin p)) ≃ᵃ[Real]
      (Fin m → ℝ) × (Fin p → ℝ) := AffineEquiv.prodCongr e_m e_p
  let e_append : (Fin m → ℝ) × (Fin p → ℝ) ≃ᵃ[Real] (Fin (m + p) → ℝ) :=
    (Fin.appendIsometry m p).toRealAffineIsometryEquiv.toAffineEquiv
  exact (e_prod.trans e_append).trans e_mp.symm

/-- The append affine equivalence acts as the explicit append map on coordinates. -/
lemma appendAffineEquiv_apply (m p : Nat) (x : EuclideanSpace Real (Fin m))
    (y : EuclideanSpace Real (Fin p)) :
    appendAffineEquiv m p (x, y) =
      (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin (m + p))).symm
        ((Fin.appendIsometry m p)
          ((EuclideanSpace.equiv (𝕜 := Real) (ι := Fin m)) x,
           (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin p)) y)) := by
  rfl

/-- Express the direct-sum set as the image of the product under `appendAffineEquiv`. -/
lemma directSumSetEuclidean_eq_image_appendAffineEquiv (m p : Nat)
    (C1 : Set (EuclideanSpace Real (Fin m))) (C2 : Set (EuclideanSpace Real (Fin p))) :
    directSumSetEuclidean m p C1 C2 = (appendAffineEquiv m p) '' Set.prod C1 C2 := by
  unfold directSumSetEuclidean
  change _ '' (_ '' ((_ '' C1) ×ˢ (_ '' C2))) = _
  rw [Set.prod_image_image_eq, ← Set.image_comp, ← Set.image_comp]
  rfl

/-- The affine span of the direct-sum set factors as the direct sum of affine spans. -/
lemma affineSpan_directSumSetEuclidean_eq (m p : Nat)
    (C1 : Set (EuclideanSpace Real (Fin m))) (C2 : Set (EuclideanSpace Real (Fin p))) :
    (affineSpan Real (directSumSetEuclidean m p C1 C2) :
        Set (EuclideanSpace Real (Fin (m + p)))) =
      directSumSetEuclidean m p (affineSpan Real C1 : Set (EuclideanSpace Real (Fin m)))
        (affineSpan Real C2 : Set (EuclideanSpace Real (Fin p))) := by
  classical
  have hmap :
      (affineSpan Real ((appendAffineEquiv m p) '' Set.prod C1 C2) :
          Set (EuclideanSpace Real (Fin (m + p)))) =
        (appendAffineEquiv m p) '' (affineSpan Real (Set.prod C1 C2) : Set _) := by
    have h :=
      (AffineSubspace.map_span (k := Real)
        (f := (appendAffineEquiv m p).toAffineMap) (s := Set.prod C1 C2)).symm
    have h' :=
      congrArg
        (fun s : AffineSubspace Real (EuclideanSpace Real (Fin (m + p))) =>
          (s : Set (EuclideanSpace Real (Fin (m + p))))) h
    simpa [AffineSubspace.coe_map] using h'
  calc
    (affineSpan Real (directSumSetEuclidean m p C1 C2) :
        Set (EuclideanSpace Real (Fin (m + p)))) =
        (affineSpan Real ((appendAffineEquiv m p) '' Set.prod C1 C2) :
          Set (EuclideanSpace Real (Fin (m + p)))) := by
        simp [directSumSetEuclidean_eq_image_appendAffineEquiv]
    _ = (appendAffineEquiv m p) '' (affineSpan Real (Set.prod C1 C2) : Set _) := hmap
    _ =
        (appendAffineEquiv m p) '' Set.prod (affineSpan Real C1 : Set _)
          (affineSpan Real C2 : Set _) := by
        have hprodset :
            (affineSpan Real (Set.prod C1 C2) : Set _) =
              Set.prod (affineSpan Real C1 : Set (EuclideanSpace ℝ (Fin m)))
                (affineSpan Real C2 : Set (EuclideanSpace ℝ (Fin p))) := by
          change (affineSpan ℝ (C1 ×ˢ C2) : Set
            (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin p))) =
              (affineSpan ℝ C1 : Set (EuclideanSpace ℝ (Fin m))) ×ˢ
                (affineSpan ℝ C2 : Set (EuclideanSpace ℝ (Fin p)))
          rw [_root_.affineSpan_prod_eq, AffineSubspace.coe_prod]
        exact congrArg (fun s => (appendAffineEquiv m p) '' s) hprodset
    _ =
        directSumSetEuclidean m p (affineSpan Real C1 : Set _) (affineSpan Real C2 : Set _) := by
        symm
        simpa using
          (directSumSetEuclidean_eq_image_appendAffineEquiv m p
            (affineSpan Real C1 : Set _) (affineSpan Real C2 : Set _))

/-- The closure of the direct-sum set factors as the direct sum of closures. -/
lemma closure_directSumSetEuclidean_eq (m p : Nat)
    (C1 : Set (EuclideanSpace Real (Fin m))) (C2 : Set (EuclideanSpace Real (Fin p))) :
    closure (directSumSetEuclidean m p C1 C2) =
      directSumSetEuclidean m p (closure C1) (closure C2) := by
  classical
  have h1 :
      closure (directSumSetEuclidean m p C1 C2) =
        (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin (m + p))).symm ''
          closure ((Fin.appendIsometry m p) '' Set.prod
            ((EuclideanSpace.equiv (𝕜 := Real) (ι := Fin m)) '' C1)
            ((EuclideanSpace.equiv (𝕜 := Real) (ι := Fin p)) '' C2)) := by
    simpa [directSumSetEuclidean] using
      (Homeomorph.image_closure
        (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin (m + p))).symm.toHomeomorph
        ((Fin.appendIsometry m p) '' Set.prod
          ((EuclideanSpace.equiv (𝕜 := Real) (ι := Fin m)) '' C1)
          ((EuclideanSpace.equiv (𝕜 := Real) (ι := Fin p)) '' C2))).symm
  have h2 :
      closure ((Fin.appendIsometry m p) '' Set.prod
        ((EuclideanSpace.equiv (𝕜 := Real) (ι := Fin m)) '' C1)
        ((EuclideanSpace.equiv (𝕜 := Real) (ι := Fin p)) '' C2)) =
        (Fin.appendIsometry m p) '' closure (Set.prod
          ((EuclideanSpace.equiv (𝕜 := Real) (ι := Fin m)) '' C1)
          ((EuclideanSpace.equiv (𝕜 := Real) (ι := Fin p)) '' C2)) := by
    let S : Set ((Fin m → ℝ) × (Fin p → ℝ)) := Set.prod
      ((EuclideanSpace.equiv (𝕜 := Real) (ι := Fin m)) '' C1)
      ((EuclideanSpace.equiv (𝕜 := Real) (ι := Fin p)) '' C2)
    change closure ((Fin.appendIsometry m p) '' S) = (Fin.appendIsometry m p) '' closure S
    have hfun : (fun a : (Fin m → ℝ) × (Fin p → ℝ) => (Fin.appendIsometry m p) a) = (Fin.appendIsometry m p).toHomeomorph := by
      funext a
      rfl
    convert (Homeomorph.image_closure (Fin.appendIsometry m p).toHomeomorph S).symm using 1 <;> ext x <;> rfl
  have hprod :
      closure (Set.prod
        ((EuclideanSpace.equiv (𝕜 := Real) (ι := Fin m)) '' C1)
        ((EuclideanSpace.equiv (𝕜 := Real) (ι := Fin p)) '' C2)) =
        Set.prod (closure ((EuclideanSpace.equiv (𝕜 := Real) (ι := Fin m)) '' C1))
          (closure ((EuclideanSpace.equiv (𝕜 := Real) (ι := Fin p)) '' C2)) := by
    change closure (_ ×ˢ _) = _ ×ˢ _
    exact closure_prod_eq
  have hclC1 :
      closure ((EuclideanSpace.equiv (𝕜 := Real) (ι := Fin m)) '' C1) =
        (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin m)) '' closure C1 := by
    simpa using
      (Homeomorph.image_closure
        (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin m)).toHomeomorph C1).symm
  have hclC2 :
      closure ((EuclideanSpace.equiv (𝕜 := Real) (ι := Fin p)) '' C2) =
        (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin p)) '' closure C2 := by
    simpa using
      (Homeomorph.image_closure
        (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin p)).toHomeomorph C2).symm
  calc
    closure (directSumSetEuclidean m p C1 C2) =
        (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin (m + p))).symm ''
          closure ((Fin.appendIsometry m p) '' Set.prod
            ((EuclideanSpace.equiv (𝕜 := Real) (ι := Fin m)) '' C1)
            ((EuclideanSpace.equiv (𝕜 := Real) (ι := Fin p)) '' C2)) := h1
    _ =
        (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin (m + p))).symm ''
          ((Fin.appendIsometry m p) '' closure (Set.prod
            ((EuclideanSpace.equiv (𝕜 := Real) (ι := Fin m)) '' C1)
            ((EuclideanSpace.equiv (𝕜 := Real) (ι := Fin p)) '' C2))) := by
          simp [h2]
    _ =
        (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin (m + p))).symm ''
          ((Fin.appendIsometry m p) '' Set.prod
            (closure ((EuclideanSpace.equiv (𝕜 := Real) (ι := Fin m)) '' C1))
            (closure ((EuclideanSpace.equiv (𝕜 := Real) (ι := Fin p)) '' C2))) := by
          simp [hprod]
    _ =
        (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin (m + p))).symm ''
          ((Fin.appendIsometry m p) '' Set.prod
            ((EuclideanSpace.equiv (𝕜 := Real) (ι := Fin m)) '' closure C1)
            ((EuclideanSpace.equiv (𝕜 := Real) (ι := Fin p)) '' closure C2)) := by
          simp [hclC1, hclC2]
    _ = directSumSetEuclidean m p (closure C1) (closure C2) := by
          rfl

/-- The append affine equivalence fixes the origin, hence equals its linear part. -/
lemma appendAffineEquiv_eq_linear_toAffineEquiv (m p : Nat) :
    (appendAffineEquiv m p :
        (EuclideanSpace Real (Fin m) × EuclideanSpace Real (Fin p)) →ᵃ[Real]
          EuclideanSpace Real (Fin (m + p))) =
      (appendAffineEquiv m p).linear.toAffineEquiv := by
  apply (AffineMap.ext_linear_iff).2
  refine ⟨rfl, ?_⟩
  refine ⟨0, ?_⟩
  have happend : (Fin.appendIsometry m p) (0, 0) = (0 : Fin (m + p) → ℝ) := by
    funext i
    refine Fin.addCases (m := m) (n := p) ?_ ?_ i <;> intro i
    · simp [Fin.appendIsometry, Fin.appendEquiv, Fin.append_left]
    · simp [Fin.appendIsometry, Fin.appendEquiv, Fin.append_right]
  have h0 : appendAffineEquiv m p (0, 0) = 0 := by
    simp [appendAffineEquiv_apply, happend]
  change appendAffineEquiv m p 0 = (appendAffineEquiv m p).linear 0
  exact h0.trans (map_zero (appendAffineEquiv m p).linear).symm

/-- The addition linear map sends the direct-sum set to the Minkowski sum. -/
lemma image_directSumSet_add (n : Nat)
    (C1 C2 : Set (EuclideanSpace Real (Fin n))) :
    let A : EuclideanSpace Real (Fin (n + n)) →ₗ[Real] EuclideanSpace Real (Fin n) :=
      ((LinearMap.fst (R := Real) (M := EuclideanSpace Real (Fin n))
            (M₂ := EuclideanSpace Real (Fin n))) +
        (LinearMap.snd (R := Real) (M := EuclideanSpace Real (Fin n))
            (M₂ := EuclideanSpace Real (Fin n)))).comp
        (appendAffineEquiv n n).symm.linear.toLinearMap
    A '' directSumSetEuclidean n n C1 C2 = C1 + C2 := by
  classical
  intro A
  let e : (EuclideanSpace Real (Fin n) × EuclideanSpace Real (Fin n)) ≃ₗ[Real]
      EuclideanSpace Real (Fin (n + n)) := (appendAffineEquiv n n).linear
  let B : (EuclideanSpace Real (Fin n) × EuclideanSpace Real (Fin n)) →ₗ[Real]
      EuclideanSpace Real (Fin n) :=
    (LinearMap.fst (R := Real) (M := EuclideanSpace Real (Fin n))
          (M₂ := EuclideanSpace Real (Fin n))) +
      (LinearMap.snd (R := Real) (M := EuclideanSpace Real (Fin n))
          (M₂ := EuclideanSpace Real (Fin n)))
  have hfun : ∀ x, appendAffineEquiv n n x = e x := by
    intro x
    simpa [e] using
      congrArg (fun f => f x) (appendAffineEquiv_eq_linear_toAffineEquiv n n)
  have hdirect :
      directSumSetEuclidean n n C1 C2 = e '' Set.prod C1 C2 := by
    have hdirect' :=
      directSumSetEuclidean_eq_image_appendAffineEquiv (m := n) (p := n) (C1 := C1) (C2 := C2)
    refine hdirect'.trans ?_
    refine Set.image_congr' ?_
    intro x
    exact hfun x
  have himage : A '' directSumSetEuclidean n n C1 C2 = B '' Set.prod C1 C2 := by
    have hAe : ∀ x, A (e x) = B x := by
      intro x
      simp [A, B, e, LinearMap.comp_apply, AffineEquiv.linear_symm]
    calc
      A '' directSumSetEuclidean n n C1 C2 =
          A '' (e '' Set.prod C1 C2) := by simp [hdirect]
      _ = (fun x => A (e x)) '' Set.prod C1 C2 := by
          simp [Set.image_image]
      _ = B '' Set.prod C1 C2 := by
          refine Set.image_congr' ?_
          intro x
          exact hAe x
  have hB : B '' Set.prod C1 C2 = C1 + C2 := by
    exact Set.add_image_prod (s := C1) (t := C2)
  exact himage.trans hB

/-- Projection of a graph intersected with a direct-sum set recovers the preimage. -/
lemma preimage_eq_proj_graph_inter_directSum (n m : Nat)
    (A : EuclideanSpace Real (Fin n) →ₗ[Real] EuclideanSpace Real (Fin m))
    (S : Set (EuclideanSpace Real (Fin m))) :
    let e := appendAffineEquiv n m
    let P : EuclideanSpace Real (Fin (n + m)) →ₗ[Real] EuclideanSpace Real (Fin n) :=
      (LinearMap.fst (R := Real) (M := EuclideanSpace Real (Fin n))
          (M₂ := EuclideanSpace Real (Fin m))).comp e.symm.linear.toLinearMap
    let M : AffineSubspace Real (EuclideanSpace Real (Fin (n + m))) :=
      (A.graph).toAffineSubspace.map e.toAffineMap
    let D_S : Set (EuclideanSpace Real (Fin (n + m))) :=
      directSumSetEuclidean n m Set.univ S
    P '' ((M : Set _) ∩ D_S) = A ⁻¹' S := by
  classical
  intro e P M D_S
  have hP : ∀ x, P (e x) = x.1 := by
    intro x
    have hfun : e x = e.linear x := by
      simpa using
        congrArg (fun f => f x) (appendAffineEquiv_eq_linear_toAffineEquiv n m)
    simp [P, LinearMap.comp_apply, hfun, AffineEquiv.linear_symm]
  ext x; constructor
  · rintro ⟨z, ⟨hzM, hzD⟩, rfl⟩
    have hzD' : z ∈ e '' Set.prod Set.univ S := by
      simpa [D_S, directSumSetEuclidean_eq_image_appendAffineEquiv] using hzD
    rcases hzD' with ⟨xy, hxy, rfl⟩
    rcases hxy with ⟨-, hxyS⟩
    have hzM' : ∃ uv ∈ (A.graph : Set _), e uv = e xy := by
      simpa [M, AffineSubspace.coe_map] using hzM
    rcases hzM' with ⟨uv, huv, huvEq⟩
    have huv_eq : uv = xy := e.injective huvEq
    have hgraph : xy.2 = A xy.1 := by
      have huv' : uv.2 = A uv.1 := by
        exact (LinearMap.mem_graph_iff (f := A) (x := uv)).1 huv
      simpa [huv_eq] using huv'
    have hA : A (P (e xy)) = xy.2 := by
      simpa [hP] using hgraph.symm
    simpa [hA] using hxyS
  · intro hx
    have hxS : A x ∈ S := hx
    let z : EuclideanSpace Real (Fin (n + m)) := e (x, A x)
    have hxgraph : (x, A x) ∈ (A.graph : Set _) := by
      simp [LinearMap.mem_graph_iff]
    have hzM : z ∈ (M : Set _) := by
      have hzM' : z ∈ e '' ((A.graph).toAffineSubspace : Set _) := by
        refine ⟨(x, A x), ?_, rfl⟩
        simp
      simpa [M, AffineSubspace.coe_map] using hzM'
    have hzD : z ∈ D_S := by
      have hzD' : z ∈ e '' Set.prod Set.univ S := by
        refine ⟨(x, A x), ⟨by simp, hxS⟩, rfl⟩
      simpa [D_S, directSumSetEuclidean_eq_image_appendAffineEquiv] using hzD'
    refine ⟨z, ⟨hzM, hzD⟩, ?_⟩
    simp [z, hP]

/-- The domain of nonempty coordinate sections is the image under first-block projection,
which recovers the first block of each appended pair. -/
lemma section_D_eq_image_projection (m p : Nat)
    (C : Set (EuclideanSpace Real (Fin (m + p))))
    (y : EuclideanSpace Real (Fin m)) (z : EuclideanSpace Real (Fin p)) :
    let e := appendAffineEquiv m p
    let P : EuclideanSpace Real (Fin (m + p)) →ₗ[Real] EuclideanSpace Real (Fin m) :=
      (LinearMap.fst (R := Real) (M := EuclideanSpace Real (Fin m))
          (M₂ := EuclideanSpace Real (Fin p))).comp e.symm.linear.toLinearMap
    let Cy : EuclideanSpace Real (Fin m) → Set (EuclideanSpace Real (Fin p)) :=
      fun y => {z | e (y, z) ∈ C}
    let D : Set (EuclideanSpace Real (Fin m)) := {y | (Cy y).Nonempty}
    D = P '' C ∧ P (e (y, z)) = y := by
  classical
  intro e P Cy D
  have hP : ∀ x, P (e x) = x.1 := by
    intro x
    have hfun : e x = e.linear x := by
      simpa using
        congrArg (fun f => f x) (appendAffineEquiv_eq_linear_toAffineEquiv m p)
    simp [P, LinearMap.comp_apply, hfun, AffineEquiv.linear_symm]
  have hCy : ∀ y z, z ∈ Cy y ↔ e (y, z) ∈ C := by
    intro y z
    simp [Cy]
  have hD : ∀ y, y ∈ D ↔ ∃ z, e (y, z) ∈ C := by
    intro y
    constructor
    · intro hy
      rcases hy with ⟨z, hz⟩
      exact ⟨z, (hCy y z).1 hz⟩
    · rintro ⟨z, hz⟩
      exact ⟨z, (hCy y z).2 hz⟩
  have hD_image : D = P '' C := by
    ext y; constructor
    · intro hy
      rcases (hD y).1 hy with ⟨z, hz⟩
      refine ⟨e (y, z), hz, ?_⟩
      simpa using (hP (y, z))
    · rintro ⟨x, hxC, rfl⟩
      have : ∃ z, e (P x, z) ∈ C := by
        let yz := e.symm x
        have hx' : x = e yz := by
          simp [yz]
        have hPx : P x = yz.1 := by
          simp [hx', hP]
        refine ⟨yz.2, ?_⟩
        have hxeq : e (P x, yz.2) = x := by
          calc
            e (P x, yz.2) = e (yz.1, yz.2) := by simp [hPx]
            _ = e yz := rfl
            _ = x := by simp [yz]
        simpa [hxeq] using hxC
      exact (hD (P x)).2 this
  exact ⟨hD_image, by simpa using (hP (y, z))⟩

/-- A first-block projection fiber is the affine subspace through the appended pair
`(y, 0)` with direction the projection kernel. Its intersection with a set is the image of
the corresponding coordinate section. -/
lemma section_fiber_affineSubspace_eq (m p : Nat)
    (C : Set (EuclideanSpace Real (Fin (m + p))))
    (y : EuclideanSpace Real (Fin m)) :
    let e := appendAffineEquiv m p
    let P : EuclideanSpace Real (Fin (m + p)) →ₗ[Real] EuclideanSpace Real (Fin m) :=
      (LinearMap.fst (R := Real) (M := EuclideanSpace Real (Fin m))
          (M₂ := EuclideanSpace Real (Fin p))).comp e.symm.linear.toLinearMap
    let Cy : EuclideanSpace Real (Fin m) → Set (EuclideanSpace Real (Fin p)) :=
      fun y => {z | e (y, z) ∈ C}
    let M : AffineSubspace Real (EuclideanSpace Real (Fin (m + p))) :=
      AffineSubspace.mk' (e (y, 0)) (LinearMap.ker P)
    (M : Set _) = {w | P w = y} ∧
      (M : Set _) ∩ C = (fun z => e (y, z)) '' (Cy y) := by
  classical
  intro e P Cy M
  have hP : ∀ x, P (e x) = x.1 := by
    intro x
    have hfun : e x = e.linear x := by
      simpa using
        congrArg (fun f => f x) (appendAffineEquiv_eq_linear_toAffineEquiv m p)
    simp [P, LinearMap.comp_apply, hfun, AffineEquiv.linear_symm]
  have hP0 : P (e (y, 0)) = y := by
    simpa using (hP (y, 0))
  have hmap_sub : ∀ u v, P (u - v) = P u - P v := by
    intro u v
    simp [sub_eq_add_neg, map_add, map_neg]
  have hM : (M : Set _) = {w | P w = y} := by
    ext w; constructor
    · intro hw
      have hw' : w -ᵥ e (y, 0) ∈ LinearMap.ker P :=
        (AffineSubspace.mem_mk').1 hw
      have hw'' : P (w -ᵥ e (y, 0)) = 0 := by
        simpa using hw'
      have hw''' : P (w - e (y, 0)) = 0 := by
        simpa [vsub_eq_sub] using hw''
      have hw'''' : P w - P (e (y, 0)) = 0 := by
        simpa [hmap_sub] using hw'''
      have hw''''' : P w = P (e (y, 0)) := sub_eq_zero.mp hw''''
      have : P w = y := by
        simpa [hP0] using hw'''''
      simpa [Set.mem_ofPred_eq] using this
    · intro hw
      have hw' : P w = y := by
        simpa [Set.mem_ofPred_eq] using hw
      have hw'' : P w - P (e (y, 0)) = 0 := by
        simp [hw', hP0]
      have hw''' : P (w - e (y, 0)) = 0 := by
        simpa [hmap_sub] using hw''
      have hw'''' : P (w -ᵥ e (y, 0)) = 0 := by
        simpa [vsub_eq_sub] using hw'''
      have hw''''' : w -ᵥ e (y, 0) ∈ LinearMap.ker P := by
        simpa using hw''''
      exact (AffineSubspace.mem_mk').2 hw'''''
  have hCy : ∀ z, z ∈ Cy y ↔ e (y, z) ∈ C := by
    intro z
    simp [Cy]
  have hMC : (M : Set _) ∩ C = (fun z => e (y, z)) '' (Cy y) := by
    ext w; constructor
    · rintro ⟨hwM, hwC⟩
      have hwP : P w = y := by
        have : w ∈ {w | P w = y} := by
          simpa [hM] using hwM
        simpa [Set.mem_ofPred_eq] using this
      let yz := e.symm w
      have hw_eq : w = e yz := by
        simp [yz]
      have hyz1 : yz.1 = y := by
        have : P (e yz) = y := by
          simpa [hw_eq] using hwP
        simpa [hP yz] using this
      have hw' : e (y, yz.2) = w := by
        calc
          e (y, yz.2) = e (yz.1, yz.2) := by simp [hyz1]
          _ = e yz := rfl
          _ = w := by simp [yz]
      have hzC : e (y, yz.2) ∈ C := by
        simpa [hw'] using hwC
      refine ⟨yz.2, (hCy yz.2).2 hzC, hw'⟩
    · rintro ⟨z, hz, rfl⟩
      have hC' : e (y, z) ∈ C := (hCy z).1 hz
      have hM' : e (y, z) ∈ (M : Set _) := by
        have : e (y, z) ∈ {w | P w = y} := by
          simpa [Set.mem_ofPred_eq] using (hP (y, z))
        simpa [hM] using this
      exact ⟨hM', hC'⟩
  exact ⟨hM, hMC⟩

/-- First and tail coordinates of the append map for `m = 1`. -/
lemma first_tail_append (n : Nat) (y : EuclideanSpace Real (Fin 1))
    (z : EuclideanSpace Real (Fin n)) :
    let coords : EuclideanSpace Real (Fin (1 + n)) → (Fin (1 + n) → Real) :=
      EuclideanSpace.equiv (𝕜 := Real) (ι := Fin (1 + n))
    let first : EuclideanSpace Real (Fin (1 + n)) → Real := fun v => coords v 0
    let tail : EuclideanSpace Real (Fin (1 + n)) → EuclideanSpace Real (Fin n) :=
      fun v =>
        (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin n)).symm
          (fun i => coords v (Fin.natAdd 1 i))
    let append :
        EuclideanSpace Real (Fin 1) → EuclideanSpace Real (Fin n) →
          EuclideanSpace Real (Fin (1 + n)) :=
      fun y z =>
        (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin (1 + n))).symm
          ((Fin.appendIsometry 1 n)
            ((EuclideanSpace.equiv (𝕜 := Real) (ι := Fin 1)) y,
             (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin n)) z))
    first (append y z) = (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin 1) y) 0 ∧
      tail (append y z) = z := by
  classical
  intro coords first tail append
  have hcoords :
      coords (append y z) =
        (Fin.appendIsometry 1 n)
          ((EuclideanSpace.equiv (𝕜 := Real) (ι := Fin 1)) y,
           (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin n)) z) := by
    dsimp [coords, append]
    simpa using
      (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin (1 + n))).apply_symm_apply
        ((Fin.appendIsometry 1 n)
          ((EuclideanSpace.equiv (𝕜 := Real) (ι := Fin 1)) y,
           (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin n)) z))
  have hfirst :
      first (append y z) = (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin 1) y) 0 := by
    exact (congrFun hcoords (Fin.castAdd n (0 : Fin 1))).trans
      (Fin.append_left ((EuclideanSpace.equiv (𝕜 := Real) (ι := Fin 1)) y)
        ((EuclideanSpace.equiv (𝕜 := Real) (ι := Fin n)) z) 0)
  have htail : tail (append y z) = z := by
    apply (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin n)).injective
    funext i
    have := congrArg (fun f => f (Fin.natAdd 1 i)) hcoords
    simpa [tail] using this
  exact ⟨hfirst, htail⟩

namespace EuclideanSpace

/-- The first coordinate of a vector in `ℝ^(1 + n)`. -/
def headCoord {n : ℕ} (v : EuclideanSpace ℝ (Fin (1 + n))) : ℝ :=
  (EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin (1 + n)) v) 0

/-- The last `n` coordinates of a vector in `ℝ^(1 + n)`. -/
def tailCoords {n : ℕ} (v : EuclideanSpace ℝ (Fin (1 + n))) :
    EuclideanSpace ℝ (Fin n) :=
  (EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin n)).symm
    (fun i => (EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin (1 + n)) v) (Fin.natAdd 1 i))

/-- The linear map that projects onto the last `n` coordinates in `ℝ^(1 + n)`. -/
def tailLinearMap (n : ℕ) :
    EuclideanSpace ℝ (Fin (1 + n)) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
  (LinearMap.snd (R := ℝ) (M := EuclideanSpace ℝ (Fin 1))
      (M₂ := EuclideanSpace ℝ (Fin n))).comp
    (appendAffineEquiv 1 n).symm.linear.toLinearMap

/-- Embed a Euclidean vector at height one by prepending a coordinate of value `1`. -/
def liftHeightOne {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin (1 + n)) :=
  appendAffineEquiv 1 n
    ((EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin 1)).symm (fun _ => 1), x)

/-- The first coordinate of the height-one lift is `1`. -/
lemma headCoord_liftHeightOne {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    headCoord (liftHeightOne x) = 1 := by
  simpa [headCoord, liftHeightOne, appendAffineEquiv_apply] using
    (first_tail_append n ((EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin 1)).symm (fun _ => 1)) x).1

/-- The tail coordinates of the height-one lift recover the original vector. -/
lemma tailCoords_liftHeightOne {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    tailCoords (liftHeightOne x) = x := by
  simpa [tailCoords, liftHeightOne, appendAffineEquiv_apply] using
    (first_tail_append n ((EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin 1)).symm (fun _ => 1)) x).2

/-- A vector in `R^{n+1}` is determined by its first and tail coordinates. -/
lemma eq_of_headCoord_tailCoords_eq (n : ℕ) (u v : EuclideanSpace ℝ (Fin (1 + n)))
    (hfirst : headCoord u = headCoord v) (htail : tailCoords u = tailCoords v) : u = v := by
  classical
  let coords : EuclideanSpace ℝ (Fin (1 + n)) → (Fin (1 + n) → ℝ) :=
    EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin (1 + n))
  apply (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin (1 + n))).injective
  let e : Fin (1 + n) ≃ Fin (n + 1) :=
    (Fin.castOrderIso (Nat.add_comm 1 n)).toEquiv
  have hcoords :
      ∀ i : Fin (n + 1), coords u (e.symm i) = coords v (e.symm i) := by
    intro i
    refine Fin.cases ?h0 ?hrest i
    · have h0 : e.symm (0 : Fin (n + 1)) = 0 := by
        simp [e]
      simpa [h0, headCoord, coords] using hfirst
    · intro j
      have htail' :
          (fun i => coords u (Fin.natAdd 1 i)) =
            (fun i => coords v (Fin.natAdd 1 i)) := by
        have := congrArg (fun z =>
          (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin n)) z) htail
        simpa [tailCoords, coords] using this
      have := congrArg (fun f => f j) htail'
      have hsucc : e.symm (Fin.succ j) = Fin.natAdd 1 j := by
        apply Fin.ext
        simp [e, Fin.natAdd, Nat.add_comm]
      simpa [hsucc] using this
  funext i
  change coords u i = coords v i
  simpa only [Equiv.symm_apply_apply] using hcoords (e i)

/-- The first coordinate scales linearly under real scalar multiplication. -/
lemma headCoord_smul (n : ℕ) (a : ℝ)
    (v : EuclideanSpace ℝ (Fin (1 + n))) : headCoord (a • v) = a * headCoord v := by
  simp [headCoord]

/-- The tail coordinates scale linearly under real scalar multiplication. -/
lemma tailCoords_smul (n : ℕ) (a : ℝ)
    (v : EuclideanSpace ℝ (Fin (1 + n))) : tailCoords (a • v) = a • tailCoords v := by
  apply (EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin n)).injective
  funext j
  simp [tailCoords]

/-- Prepending a coordinate of value `1` preserves Euclidean distances. -/
lemma dist_liftHeightOne (n : ℕ) (x y : EuclideanSpace ℝ (Fin n)) :
    dist (liftHeightOne x) (liftHeightOne y) = dist x y := by
  classical
  let lift := liftHeightOne (n := n)
  have hcoord0_x : (lift x) 0 = 1 := headCoord_liftHeightOne x
  have hcoord0_y : (lift y) 0 = 1 := headCoord_liftHeightOne y
  have htail_coord (z : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
      lift z (Fin.natAdd 1 i) = z i := by
    simpa [tailCoords] using
      congrArg (fun t : EuclideanSpace ℝ (Fin n) => t i) (tailCoords_liftHeightOne z)
  have hsum :
      (∑ i : Fin (1 + n), dist ((lift x) i) ((lift y) i) ^ 2) =
        dist ((lift x) 0) ((lift y) 0) ^ 2 +
          ∑ i : Fin n, dist ((lift x) (Fin.natAdd 1 i)) ((lift y) (Fin.natAdd 1 i)) ^ 2 := by
    classical
    -- Reindex `Fin (1+n)` to `Fin (n+1)` to use `Fin.sum_univ_succ`.
    let e : Fin (1 + n) ≃ Fin (n + 1) :=
      (Fin.castOrderIso (Nat.add_comm 1 n)).toEquiv
    let f' : Fin (n + 1) → Real :=
      fun i => dist ((lift x) (e.symm i)) ((lift y) (e.symm i)) ^ 2
    have hsum' :
        (∑ i : Fin (n + 1), f' i) =
          f' 0 + ∑ i : Fin n, f' (Fin.succ i) := by
      simpa using (Fin.sum_univ_succ (f := f') (n := n))
    have hcast0 : e.symm (0 : Fin (n + 1)) = 0 := by
      simp [e]
    have hcast_succ : ∀ i, e.symm (Fin.succ i) = Fin.natAdd 1 i := by
      intro i
      apply Fin.ext
      simp [e, Fin.natAdd, Nat.add_comm]
    have hsum_cast :
        (∑ i : Fin (1 + n), dist ((lift x) i) ((lift y) i) ^ 2) =
          ∑ i : Fin (n + 1), f' i := by
      classical
      refine
        Fintype.sum_equiv e (fun i => dist ((lift x) i) ((lift y) i) ^ 2) f' ?_
      intro i
      simp [f']
    calc
      (∑ i : Fin (1 + n), dist ((lift x) i) ((lift y) i) ^ 2) =
          ∑ i : Fin (n + 1), f' i := hsum_cast
      _ = f' 0 + ∑ i : Fin n, f' (Fin.succ i) := hsum'
      _ = dist ((lift x) 0) ((lift y) 0) ^ 2 +
            ∑ i : Fin n,
              dist ((lift x) (Fin.natAdd 1 i)) ((lift y) (Fin.natAdd 1 i)) ^ 2 := by
        simp [f', hcast0, hcast_succ]
  have hdist_lift :
      dist (lift x) (lift y) =
        √(∑ i : Fin (1 + n), dist ((lift x) i) ((lift y) i) ^ 2) := by
    simpa using (EuclideanSpace.dist_eq (x := lift x) (y := lift y))
  have hdist_xy :
      dist x y = √(∑ i : Fin n, dist (x i) (y i) ^ 2) := by
    simpa using (EuclideanSpace.dist_eq (x := x) (y := y))
  have hsum' :
      (∑ i : Fin (1 + n), dist ((lift x) i) ((lift y) i) ^ 2) =
        ∑ i : Fin n, dist (x i) (y i) ^ 2 := by
    have hzero : dist ((lift x) 0) ((lift y) 0) ^ 2 = 0 := by
      have : dist ((lift x) 0) ((lift y) 0) = 0 := by
        simp [hcoord0_x, hcoord0_y]
      simp [this]
    calc
      (∑ i : Fin (1 + n), dist ((lift x) i) ((lift y) i) ^ 2) =
          dist ((lift x) 0) ((lift y) 0) ^ 2 +
            ∑ i : Fin n, dist ((lift x) (Fin.natAdd 1 i)) ((lift y) (Fin.natAdd 1 i)) ^ 2 := hsum
      _ = ∑ i : Fin n, dist ((lift x) (Fin.natAdd 1 i)) ((lift y) (Fin.natAdd 1 i)) ^ 2 := by
        simp [hzero]
      _ = ∑ i : Fin n, dist (x i) (y i) ^ 2 := by
        refine Finset.sum_congr rfl ?_
        intro i hi
        simp [htail_coord x i, htail_coord y i]
  calc
    dist (lift x) (lift y) =
        √(∑ i : Fin (1 + n), dist ((lift x) i) ((lift y) i) ^ 2) := hdist_lift
    _ = √(∑ i : Fin n, dist (x i) (y i) ^ 2) := by simp [hsum']
    _ = dist x y := by simp [hdist_xy]

/-- The height-one lift preserves finite weighted sums whose weights sum to `1`. -/
lemma sum_smul_liftHeightOne (n m : Nat)
    (w : Fin (Nat.succ m) → Real)
    (x_i : Fin (Nat.succ m) → EuclideanSpace Real (Fin n))
    (hsum : Finset.univ.sum (fun i => w i) = 1) :
    ∑ i, w i • liftHeightOne (x_i i) = liftHeightOne (∑ i, w i • x_i i) := by
  apply eq_of_headCoord_tailCoords_eq n
  · rw [headCoord_liftHeightOne]
    have hcoord (i : Fin (Nat.succ m)) : liftHeightOne (x_i i) 0 = 1 := headCoord_liftHeightOne (x_i i)
    simpa [headCoord, hcoord] using hsum
  · rw [tailCoords_liftHeightOne]
    apply (EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin n)).injective
    funext j
    have hcoord (i : Fin (Nat.succ m)) :
        liftHeightOne (x_i i) (Fin.natAdd 1 j) = x_i i j := by
      simpa [tailCoords] using congrArg (fun z : EuclideanSpace ℝ (Fin n) => z j) (tailCoords_liftHeightOne (x_i i))
    simp [tailCoords, hcoord]

end EuclideanSpace

/-- The linear tail projection obtained from the append equivalence gives the last
`n` coordinates of a Euclidean vector. -/
lemma tail_linearMap_apply (n : Nat) :
    let coords : EuclideanSpace Real (Fin (1 + n)) → (Fin (1 + n) → Real) :=
      EuclideanSpace.equiv (𝕜 := Real) (ι := Fin (1 + n))
    let tail : EuclideanSpace Real (Fin (1 + n)) → EuclideanSpace Real (Fin n) :=
      fun v =>
        (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin n)).symm
          (fun i => coords v (Fin.natAdd 1 i))
    let A : EuclideanSpace Real (Fin (1 + n)) →ₗ[Real] EuclideanSpace Real (Fin n) :=
      (LinearMap.snd (R := Real) (M := EuclideanSpace Real (Fin 1))
          (M₂ := EuclideanSpace Real (Fin n))).comp
        (appendAffineEquiv 1 n).symm.linear.toLinearMap
    ∀ v, A v = tail v := by
  change ∀ v, EuclideanSpace.tailLinearMap n v = EuclideanSpace.tailCoords v
  intro v
  let e := (appendAffineEquiv 1 n).linear
  let yz := e.symm v
  have hAppend : appendAffineEquiv 1 n yz = v := by
    have h : appendAffineEquiv 1 n yz = e yz := by
      simpa [e] using congrArg (fun f => f yz) (appendAffineEquiv_eq_linear_toAffineEquiv 1 n)
    exact h.trans (e.apply_symm_apply v)
  have hTail : EuclideanSpace.tailCoords v = yz.2 := by
    rw [← hAppend]
    change EuclideanSpace.tailCoords (appendAffineEquiv 1 n (yz.1, yz.2)) = yz.2
    simpa only [EuclideanSpace.tailCoords, appendAffineEquiv_apply] using
      (first_tail_append n yz.1 yz.2).2
  calc
    EuclideanSpace.tailLinearMap n v = yz.2 := by
      simp [EuclideanSpace.tailLinearMap, yz, e, AffineEquiv.linear_symm]
    _ = EuclideanSpace.tailCoords v := hTail.symm

/-- A linear functional on `ℝ^n` is determined by its values on the coordinate vectors. -/
lemma EuclideanSpace.dual_apply_eq_sum_mul_single {n : ℕ}
    (φ : Module.Dual ℝ (EuclideanSpace ℝ (Fin n))) (x : EuclideanSpace ℝ (Fin n)) :
    φ x =
      Finset.univ.sum (fun i : Fin n => x i * φ (EuclideanSpace.single i (1 : ℝ))) := by
  classical
  have hx :
      (Finset.univ.sum fun i : Fin n => (x i) • EuclideanSpace.single i (1 : ℝ)) = x := by
    ext j
    simp [smul_eq_mul, Pi.single_apply, Finset.sum_ite_eq, mul_ite]
  calc
    φ x = φ (Finset.univ.sum fun i : Fin n => (x i) • EuclideanSpace.single i (1 : ℝ)) := by
      simp [hx]
    _ =
        Finset.univ.sum fun i : Fin n => φ ((x i) • EuclideanSpace.single i (1 : ℝ)) := by
      simp [map_sum]
    _ = Finset.univ.sum (fun i : Fin n => x i * φ (EuclideanSpace.single i (1 : ℝ))) := by
      refine Finset.sum_congr rfl ?_
      intro i hi
      simp [smul_eq_mul]

/-- The coefficient vector of a linear functional on `ℝ^n` is the sum of
the coordinate vectors weighted by the functional's values on them. -/
def EuclideanSpace.dualCoeffVector {n : ℕ}
    (φ : Module.Dual ℝ (EuclideanSpace ℝ (Fin n))) : EuclideanSpace ℝ (Fin n) :=
  Finset.univ.sum fun i : Fin n =>
    (φ (EuclideanSpace.single i (1 : ℝ))) • EuclideanSpace.single i (1 : ℝ)

/-- A linear functional on finite-dimensional Euclidean space acts by inner
product with its coefficient vector. -/
theorem EuclideanSpace.dual_apply_eq_inner_dualCoeffVector {n : ℕ}
    (φ : Module.Dual ℝ (EuclideanSpace ℝ (Fin n))) (x : EuclideanSpace ℝ (Fin n)) :
    φ x = inner ℝ x (EuclideanSpace.dualCoeffVector φ) := by
  rw [EuclideanSpace.dualCoeffVector, inner_sum]
  calc
    φ x = Finset.univ.sum (fun i => x i * φ (EuclideanSpace.single i (1 : ℝ))) :=
      EuclideanSpace.dual_apply_eq_sum_mul_single φ x
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      simp [inner_smul_right, EuclideanSpace.inner_single_right, mul_comm]

/-- The submodule of Euclidean space consisting of vectors whose coordinates at indices
`i` with `m ≤ i.val` vanish. -/
def coordinateSubmodule (n m : Nat) : Submodule Real (EuclideanSpace Real (Fin n)) :=
  { carrier := coordinateSubspace n m
    zero_mem' := by
      intro i hi
      simp
    add_mem' := by
      intro x y hx hy i hi
      have hx' := hx i hi
      have hy' := hy i hi
      simp [hx', hy']
    smul_mem' := by
      intro r x hx i hi
      have hx' := hx i hi
      simp [hx'] }

/-- For m ≤ n, extension by zero along Fin.castLE hmn identifies ℝ^m with the
coordinate submodule of ℝ^n. Its inverse restricts to the first m coordinates. -/
noncomputable def coordinateSubspace_affineEquiv {n m : Nat} (hmn : m ≤ n) :
    EuclideanSpace Real (Fin m) ≃ᵃ[Real] (coordinateSubmodule n m) := by
  classical
  let e_m : EuclideanSpace Real (Fin m) ≃L[Real] (Fin m → Real) :=
    EuclideanSpace.equiv (𝕜 := Real) (ι := Fin m)
  let e_n : EuclideanSpace Real (Fin n) ≃L[Real] (Fin n → Real) :=
    EuclideanSpace.equiv (𝕜 := Real) (ι := Fin n)
  let A' : (Fin m → Real) →ₗ[Real] (Fin n → Real) :=
    Function.ExtendByZero.linearMap Real Real (Fin.castLE hmn)
  let g' : (Fin n → Real) →ₗ[Real] (Fin m → Real) :=
    LinearMap.funLeft Real Real (Fin.castLE hmn)
  let A : EuclideanSpace Real (Fin m) →ₗ[Real] EuclideanSpace Real (Fin n) :=
    e_n.symm.toLinearMap.comp (A'.comp e_m.toLinearMap)
  let g : EuclideanSpace Real (Fin n) →ₗ[Real] EuclideanSpace Real (Fin m) :=
    e_m.symm.toLinearMap.comp (g'.comp e_n.toLinearMap)
  have hleft' : Function.LeftInverse g' A' := by
    intro x
    ext i
    have hcomp :=
      Function.extend_comp (f := Fin.castLE hmn) (g := x) (e' := fun _ => (0 : Real))
        (hf := Fin.castLE_injective hmn)
    have hcomp' := congrArg (fun h => h i) hcomp
    simpa [A', g', LinearMap.funLeft_apply] using! hcomp'
  have hleft : Function.LeftInverse g A := by
    intro x
    apply e_m.injective
    have hcomp : e_m (g (A x)) = g' (A' (e_m x)) := by
      have h1 : e_m (g (A x)) = g' (e_n (A x)) := by
        simp [g, LinearMap.comp_apply]
      have h2 : e_n (A x) = A' (e_m x) := by
        simp [A, LinearMap.comp_apply]
      simpa [h2] using h1
    simpa [hcomp] using (hleft' (e_m x))
  have hrange : LinearMap.range A = coordinateSubmodule n m := by
    ext x; constructor
    · rintro ⟨y, rfl⟩
      intro i hi
      have hi' : ¬ ∃ j : Fin m, Fin.castLE hmn j = i := by
        intro h
        rcases h with ⟨j, hj⟩
        have hval : (j : Nat) = (i : Nat) := by
          simpa using congrArg Fin.val hj
        have hjlt : (i : Nat) < m := by
          simpa [hval] using j.is_lt
        exact (not_lt_of_ge hi) hjlt
      have hAy :
          (e_n (A y)) i = 0 := by
        have hAy' : e_n (A y) = A' (e_m y) := by
          simp [A, LinearMap.comp_apply]
        have hAy'' := congrArg (fun f => f i) hAy'
        simpa [A', Function.extend_apply', hi'] using hAy''
      simpa [e_n, EuclideanSpace.equiv, PiLp.coe_continuousLinearEquiv] using hAy
    · intro hx
      refine ⟨g x, ?_⟩
      apply e_n.injective
      have hAg : e_n (A (g x)) = A' (g' (e_n x)) := by
        have h1 : e_n (A (g x)) = A' (e_m (g x)) := by
          simp [A, LinearMap.comp_apply]
        have h2 : e_m (g x) = g' (e_n x) := by
          simp [g, LinearMap.comp_apply]
        simpa [h2] using h1
      apply funext
      intro i
      by_cases hi : (i : Nat) < m
      · let j : Fin m := ⟨i, hi⟩
        have hij : Fin.castLE hmn j = i := by
          ext
          rfl
        have hA' :
            (A' (g' (e_n x))) i = (e_n x) i := by
          have hA'' :
              (A' (g' (e_n x))) (Fin.castLE hmn j) =
                (e_n x) (Fin.castLE hmn j) := by
            simp [A', g', LinearMap.funLeft_apply, Fin.castLE_injective hmn]
          simpa [hij] using hA''
        simpa [hAg] using hA'
      · have hi' : m ≤ (i : Nat) := le_of_not_gt hi
        have hnot : ¬ ∃ j : Fin m, Fin.castLE hmn j = i := by
          intro h
          rcases h with ⟨j, hj⟩
          have hval : (j : Nat) = (i : Nat) := by
            simpa using congrArg Fin.val hj
          have hjlt : (i : Nat) < m := by
            simpa [hval] using j.is_lt
          exact hi hjlt
        have hx' : (e_n x) i = 0 := by
          have hx'' : x i = 0 := hx i hi'
          simpa [e_n, EuclideanSpace.equiv, PiLp.coe_continuousLinearEquiv] using hx''
        have hA' :
            (A' (g' (e_n x))) i = 0 := by
          simp [A', g', Function.extend_apply', hnot]
        simpa [hAg, hx'] using hA'
  let e0 : EuclideanSpace Real (Fin m) ≃ₗ[Real] LinearMap.range A :=
    LinearEquiv.ofLeftInverse (f := A) (g := g) hleft
  let e1 : LinearMap.range A ≃ₗ[Real] coordinateSubmodule n m :=
    LinearEquiv.ofEq _ _ hrange
  exact (e0.trans e1).toAffineEquiv

/-- The coordinate affine equivalence extends a vector by zero along Fin.castLE hmn. -/
theorem coordinateSubspace_affineEquiv_apply {n m : Nat} (hmn : m ≤ n)
    (x : EuclideanSpace Real (Fin m)) :
    ((coordinateSubspace_affineEquiv hmn x : EuclideanSpace Real (Fin n)) : Fin n → Real) =
      Function.extend (Fin.castLE hmn) (x : Fin m → Real) 0 := by
  rfl

/-- The inverse of the coordinate affine equivalence reads the first m coordinates. -/
theorem coordinateSubspace_affineEquiv_symm_apply {n m : Nat} (hmn : m ≤ n)
    (x : coordinateSubmodule n m) (i : Fin m) :
    (coordinateSubspace_affineEquiv hmn).symm x i =
      (x : EuclideanSpace Real (Fin n)) (Fin.castLE hmn i) := by
  rfl

/-- Pulling back a full-dimensional set from the coordinate subspace gives full affine span. -/
lemma affineSpan_preimage_eq_univ {n m : Nat} (hmn : m ≤ n)
    {C : Set (EuclideanSpace Real (Fin n))}
    (hspan :
      (affineSpan Real C : Set (EuclideanSpace Real (Fin n))) = coordinateSubspace n m) :
    (affineSpan Real
        ((coordinateSubspace_affineEquiv (n := n) (m := m) hmn).symm ''
          (Subtype.val ⁻¹' C)) : Set (EuclideanSpace Real (Fin m))) = Set.univ := by
  classical
  let e := coordinateSubspace_affineEquiv (n := n) (m := m) hmn
  let Csub : Set (coordinateSubmodule n m) := Subtype.val ⁻¹' C
  have hCsub : C ⊆ coordinateSubspace n m := by
    intro x hx
    have hx' : x ∈ (affineSpan Real C : Set (EuclideanSpace Real (Fin n))) :=
      subset_affineSpan (k := Real) (s := C) hx
    simpa [hspan] using hx'
  have himage :
      (fun x : coordinateSubmodule n m => (x : EuclideanSpace Real (Fin n))) '' Csub = C := by
    ext x; constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro hx
      exact ⟨⟨x, hCsub hx⟩, hx, rfl⟩
  have hmap :
      (affineSpan Real Csub).map ((coordinateSubmodule n m).subtype.toAffineMap) =
        affineSpan Real C := by
    simpa [himage] using
      (AffineSubspace.map_span (k := Real)
        (f := (coordinateSubmodule n m).subtype.toAffineMap) (s := Csub))
  have hmap_set :
      (fun x : coordinateSubmodule n m => (x : EuclideanSpace Real (Fin n))) ''
        (affineSpan Real Csub : Set (coordinateSubmodule n m)) =
        coordinateSubspace n m := by
    have hmap_set' :
        (fun x : coordinateSubmodule n m => (x : EuclideanSpace Real (Fin n))) ''
          (affineSpan Real Csub : Set (coordinateSubmodule n m)) =
          (affineSpan Real C : Set (EuclideanSpace Real (Fin n))) := by
      simpa [AffineSubspace.coe_map] using
        congrArg (fun (S : AffineSubspace Real (EuclideanSpace Real (Fin n))) =>
          (S : Set (EuclideanSpace Real (Fin n)))) hmap
    simpa [hspan] using hmap_set'
  have hspan_sub :
      (affineSpan Real Csub : Set (coordinateSubmodule n m)) = Set.univ := by
    ext x; constructor
    · intro _; exact Set.mem_univ _
    · intro _
      have hxval : (x : EuclideanSpace Real (Fin n)) ∈ coordinateSubspace n m := x.property
      have hximage :
          (x : EuclideanSpace Real (Fin n)) ∈
            (fun y : coordinateSubmodule n m => (y : EuclideanSpace Real (Fin n))) ''
              (affineSpan Real Csub : Set (coordinateSubmodule n m)) := by
        simp [hmap_set, hxval]
      rcases hximage with ⟨y, hy, hyval⟩
      have hyx : y = x := by
        apply Subtype.ext
        simpa using hyval
      simpa [hyx] using hy
  have hspan_sub' :
      affineSpan Real Csub = (⊤ : AffineSubspace Real (coordinateSubmodule n m)) := by
    ext x; constructor
    · intro _; exact Set.mem_univ _
    · intro _
      change x ∈ (affineSpan Real Csub : Set (coordinateSubmodule n m))
      simp [hspan_sub]
  have hspan_e :
      affineSpan Real (e.symm '' Csub) =
        (⊤ : AffineSubspace Real (EuclideanSpace Real (Fin m))) :=
    (AffineEquiv.span_eq_top_iff (e := e.symm) (s := Csub)).1 hspan_sub'
  have hspan_e_set :
      (affineSpan Real (e.symm '' Csub) : Set (EuclideanSpace Real (Fin m))) = Set.univ := by
    simpa using
      congrArg
        (fun (S : AffineSubspace Real (EuclideanSpace Real (Fin m))) =>
          (S : Set (EuclideanSpace Real (Fin m)))) hspan_e
  simpa using hspan_e_set

namespace EuclideanSpace

open scoped Matrix

/-- The coordinate form of a Euclidean linear map is its composition with the
Euclidean coordinate equivalence on the codomain. -/
noncomputable def coordLinearMap {n m : Nat}
    (A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin n) →ₗ[ℝ] (Fin m → ℝ) :=
  (EuclideanSpace.equiv (ι := Fin m) (𝕜 := ℝ)).toLinearMap ∘ₗ A

/-- Evaluating the coordinate form of `A` gives the coordinates of `A x`. -/
@[simp] theorem coordLinearMap_apply {n m : Nat}
    (A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    coordLinearMap A x = (A x : Fin m → ℝ) := rfl

/-- A vector is orthogonal to the coordinate range of `A` exactly when it is in the kernel
of the Euclidean adjoint of `A`. -/
lemma mem_coordRange_orthogonal_iff {n m : Nat}
    (A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
    (yStar : EuclideanSpace ℝ (Fin m)) :
    (yStar : Fin m → ℝ) ∈
        orthogonalComplement m (LinearMap.range (coordLinearMap A)) ↔
      ((LinearMap.adjoint :
              (EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m)) ≃ₗ⋆[ℝ]
                (EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)))
            A)
          yStar = 0 := by
  classical
  let Aadj :
      EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    ((LinearMap.adjoint :
            (EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m)) ≃ₗ⋆[ℝ]
              (EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)))
          A)
  constructor
  · intro hy
    change Aadj yStar = 0
    apply (ext_inner_left ℝ)
    intro x
    have hx :
        (coordLinearMap A x : Fin m → ℝ) ∈
          LinearMap.range (coordLinearMap A) := ⟨x, rfl⟩
    have hdot :
        (yStar : Fin m → ℝ) ⬝ᵥ (coordLinearMap A x : Fin m → ℝ) = 0 := hy _ hx
    calc
      inner ℝ x (Aadj yStar) = inner ℝ (A x) yStar := by
        simpa [Aadj] using
          (LinearMap.adjoint_inner_right (A := A) (x := x) (y := yStar))
      _ = ((yStar : Fin m → ℝ) ⬝ᵥ (A x : Fin m → ℝ) : ℝ) := by
        simp [EuclideanSpace.inner_eq_star_dotProduct]
      _ = 0 := hdot
      _ = inner ℝ x 0 := by simp
  · intro hAadj
    have hAadj' : Aadj yStar = 0 := by simpa [Aadj] using hAadj
    intro y hy
    rcases hy with ⟨x, rfl⟩
    have hinner :
        inner ℝ (A x) yStar = inner ℝ x (Aadj yStar) := by
      simpa [Aadj] using
        (LinearMap.adjoint_inner_right (A := A) (x := x) (y := yStar)).symm
    have hzero : inner ℝ (A x) yStar = 0 := by
      calc
        inner ℝ (A x) yStar = inner ℝ x (Aadj yStar) := hinner
        _ = inner ℝ x 0 := by simp [hAadj']
        _ = 0 := by simp
    rw [EuclideanSpace.inner_eq_star_dotProduct] at hzero
    exact hzero

end EuclideanSpace
