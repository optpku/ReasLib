module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Affine.MazurUlam
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import ReasLib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Projection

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
