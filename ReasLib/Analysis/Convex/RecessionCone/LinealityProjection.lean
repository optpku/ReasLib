/-
Copyright (c) 2026 Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Xinyi Guo, Siyuan Shao, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.LinearAlgebra.Projection
public import ReasLib.Analysis.Convex.Face.Direction
public import ReasLib.Analysis.Convex.RecessionCone.Lineality
public import ReasLib.Analysis.Convex.RecessionCone.LinearImage
import Mathlib.Tactic

/-!
# Projection along the lineality space

A nonempty convex set in a finite-dimensional real coordinate space is the
inverse image of its projection onto a complement of its lineality space.
Faces of the image pull back to faces. For a closed convex set with finitely
many faces, the projected set is closed, has finitely many faces, and has no
nonzero direction in which it recedes both ways.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 19.
-/

@[expose] public section

open scoped BigOperators Pointwise Topology

local notation "coordLineality" => (fun {n : ℕ} (C : Set (Fin n → ℝ)) => (-Set.rayRecessionCone ℝ C) ∩ Set.rayRecessionCone ℝ C)

private lemma exists_submodule_eq_coordinateLineality {n : ℕ} {C : Set (Fin n → ℝ)}
    (_hc : Convex ℝ C) : ∃ L : Submodule ℝ (Fin n → ℝ), (L : Set _) = coordLineality C := by
  refine ⟨linealitySubmodule ℝ C, ?_⟩
  rw [coe_linealitySubmodule, linealitySpace_eq_recessionCone_inter_neg, Set.inter_comm]
  rfl

private lemma add_sub_mem_of_coordinateLineality {n : ℕ} {C : Set (Fin n → ℝ)}
    {x v : Fin n → ℝ} (_hc : Convex ℝ C) (hv : v ∈ coordLineality C) (hx : x ∈ C) :
    x + v ∈ C ∧ x - v ∈ C := by
  constructor
  · simpa only [one_smul] using (hv.2 hx 1 (show (0:ℝ) ≤ 1 by norm_num))
  · have hn : -v ∈ Set.rayRecessionCone ℝ C := hv.1
    simpa only [one_smul, sub_eq_add_neg] using (hn hx 1 (show (0:ℝ) ≤ 1 by norm_num))

/-- Split off lineality using a complementary projection. -/
lemma exists_projection_complement_lineality
    {n : ℕ} {C : Set (Fin n → ℝ)} (hc : Convex ℝ C) (hCne : C.Nonempty) :
    ∃ L : Submodule ℝ (Fin n → ℝ), (L : Set _) = coordLineality C ∧
      ∃ W : Submodule ℝ (Fin n → ℝ), IsCompl W L ∧
        ∃ π : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ),
          LinearMap.ker π = L ∧ LinearMap.range π = W ∧
            (∀ w ∈ W, π w = w) ∧ (∀ l ∈ L, π l = 0) := by
  classical
  rcases exists_submodule_eq_coordinateLineality (n := n) (C := C) hc with ⟨L, hL⟩
  obtain ⟨W, hLW⟩ := L.exists_isCompl
  have hWL : IsCompl W L := hLW.symm
  let π : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) := W.projection L hWL
  have hker : LinearMap.ker π = L := Submodule.ker_projection hWL
  have hrange : LinearMap.range π = W := Submodule.range_projection hWL
  have hprojW : ∀ w ∈ W, π w = w := by
    intro w hw
    exact Submodule.projection_apply_of_mem_left hWL hw
  have hprojL : ∀ l ∈ L, π l = 0 := by
    intro l hl
    exact (Submodule.projection_apply_eq_zero_iff hWL).2 hl
  refine ⟨L, hL, W, hWL, π, ?_⟩
  refine ⟨hker, ?_⟩
  refine ⟨hrange, ?_⟩
  exact ⟨hprojW, hprojL⟩

/-- Lineality-kernel projection gives preimage/image decomposition. -/
lemma preimage_image_eq_of_ker_eq_coordinateLineality
    {n : ℕ} {C : Set (Fin n → ℝ)} (hc : Convex ℝ C) (hCne : C.Nonempty)
    {L W : Submodule ℝ (Fin n → ℝ)} (hWL : IsCompl W L)
    {π : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)} (hker : LinearMap.ker π = L)
    (hrange : LinearMap.range π = W) (hL : (L : Set _) = coordLineality C) :
    let K := π '' C;
      (C = π ⁻¹' K) ∧ (K ⊆ (W : Set _)) ∧ K.Nonempty := by
  classical
  intro K
  have hsubset : C ⊆ π ⁻¹' K := by
    intro x hx
    refine ⟨x, hx, rfl⟩
  have hsup : π ⁻¹' K ⊆ C := by
    intro x hx
    have hxK : π x ∈ K := by
      simpa using hx
    rcases (by simpa [K] using hxK) with ⟨y, hyC, hy⟩
    have hkerxy : x - y ∈ LinearMap.ker π := by
      apply (LinearMap.mem_ker).2
      calc
        π (x - y) = π x - π y := by simp
        _ = 0 := by
          have hxy : π x = π y := by simpa [hy] using rfl
          simp [hxy]
    have hxL : x - y ∈ L := by
      simpa [hker] using hkerxy
    have hxLineal : x - y ∈ coordLineality C := by
      rw [← hL]
      exact hxL
    have hmem := add_sub_mem_of_coordinateLineality
      (n := n) (C := C) hc hxLineal hyC
    have hxC' : y + (x - y) ∈ C := hmem.1
    simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using hxC'
  have hEq : C = π ⁻¹' K := Set.Subset.antisymm hsubset hsup
  have hKsubset : K ⊆ (W : Set _) := by
    intro z hz
    rcases hz with ⟨x, hxC, rfl⟩
    have hz' : π x ∈ (LinearMap.range π : Set (Fin n → ℝ)) := by
      exact ⟨x, rfl⟩
    simpa [hrange] using hz'
  have hKne : K.Nonempty := by
    rcases hCne with ⟨x, hx⟩
    exact ⟨π x, ⟨x, hx, rfl⟩⟩
  exact ⟨hEq, hKsubset, hKne⟩

/-- Pull back faces along a projection. -/
lemma isFace_preimage_of_linear_projection
    {n : ℕ} {C K F : Set (Fin n → ℝ)} (hc : Convex ℝ C)
    {π : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)} (hK : K = π '' C) (hCpre : C = π ⁻¹' K)
    (hF : IsFace (𝕜 := ℝ) K F) :
    IsFace (𝕜 := ℝ) C (C ∩ π ⁻¹' F) := by
  classical
  refine ⟨hc, ?_⟩
  refine ⟨Set.inter_subset_left, ?_⟩
  intro x hxC y hyC z hz hzseg
  have hzC : z ∈ C := hz.1
  have hzF : π z ∈ F := by
    have : z ∈ π ⁻¹' F := hz.2
    simpa using this
  have hxK : π x ∈ K := by
    have : π x ∈ π '' C := ⟨x, hxC, rfl⟩
    simpa [hK] using this
  have hyK : π y ∈ K := by
    have : π y ∈ π '' C := ⟨y, hyC, rfl⟩
    simpa [hK] using this
  have hzseg' : π z ∈ openSegment ℝ (π x) (π y) := by
    rcases hzseg with ⟨a, b, ha, hb, hab, hzEq⟩
    refine ⟨a, b, ha, hb, hab, ?_⟩
    rw [hzEq.symm]
    simp [map_add, map_smul]
  have hxF : π x ∈ F :=
    hF.2.left_mem_of_mem_openSegment hxK hyK hzF hzseg'
  have hxpre : x ∈ π ⁻¹' F := by
    simpa using hxF
  exact ⟨hxC, hxpre⟩

/-- Properties of the projection along lineality. -/
lemma projection_closed_finiteFaces_noLines
    {n : ℕ} {C : Set (Fin n → ℝ)} (hc : Convex ℝ C) (hclosed : IsClosed C)
    (hfaces : {F : Set (Fin n → ℝ) | IsFace (𝕜 := ℝ) C F}.Finite) (hCne : C.Nonempty)
    {L W : Submodule ℝ (Fin n → ℝ)} (hWL : IsCompl W L)
    {π : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)} (hker : LinearMap.ker π = L)
    (hrange : LinearMap.range π = W) (hprojW : ∀ w ∈ W, π w = w)
    (hL : (L : Set _) = coordLineality C) :
    let K := π '' C;
      IsClosed K ∧
        {F : Set (Fin n → ℝ) | IsFace (𝕜 := ℝ) K F}.Finite ∧
          (¬ ∃ y : Fin n → ℝ, y ≠ 0 ∧ y ∈ (-Set.rayRecessionCone ℝ K) ∩ Set.rayRecessionCone ℝ K) := by
  classical
  intro K
  have hpre :
      (C = π ⁻¹' K) ∧ (K ⊆ (W : Set _)) ∧ K.Nonempty := by
    simpa [K] using
      (preimage_image_eq_of_ker_eq_coordinateLineality
        (n := n) (C := C) hc hCne (L := L) (W := W) hWL (π := π) hker hrange hL)
  have hCpre : C = π ⁻¹' K := hpre.1
  have hKsubsetW : K ⊆ (W : Set _) := hpre.2.1
  have hKne : K.Nonempty := hpre.2.2
  have hclosedK : IsClosed K := by
    let e := EuclideanSpace.equiv (ι := Fin n) (𝕜 := ℝ)
    let C' : Set (EuclideanSpace ℝ (Fin n)) := e.symm '' C
    let A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
      (e.symm.toLinearMap).comp (π.comp e.toLinearMap)
    have hCne' : C'.Nonempty := by
      rcases hCne with ⟨x, hx⟩
      refine ⟨e.symm x, ?_⟩
      refine ⟨x, hx, ?_⟩
      simp
    have hCconv' : Convex ℝ C' := hc.linear_image e.symm.toLinearMap
    let hhome := (e.symm.toAffineEquiv).toHomeomorphOfFiniteDimensional
    have hCclosed' : IsClosed C' := by
      have hclosed' :
          IsClosed ((hhome : _ → _) '' C) :=
        (hhome.isClosed_image (s := C)).2 hclosed
      simpa [C', hhome, AffineEquiv.coe_toHomeomorphOfFiniteDimensional] using hclosed'
    have hCcl : closure C' = C' := hCclosed'.closure_eq
    have hlineal :
        ∀ z, z ≠ 0 → z ∈ Set.rayRecessionCone ℝ (closure C') → A z = 0 →
          z ∈ Set.linealitySpace (closure C') := by
      intro z _hz0 _hzrec hzA
      have hzAeq : e (A z) = π (e z) := by
        simp [A]
      have hzA0 : e (A z) = 0 := by
        have hzA' := congrArg e hzA
        simpa using hzA'
      have hzAker : π (e z) = 0 := by
        simpa [hzAeq] using hzA0
      have hzker : e z ∈ LinearMap.ker π := by
        exact (LinearMap.mem_ker).2 hzAker
      have hzL : e z ∈ L := by
        simpa [hker] using hzker
      have hzlinealC : e z ∈ coordLineality C := by
        rw [← hL]
        exact hzL
      have hzrecC : e z ∈ Set.rayRecessionCone ℝ C := hzlinealC.2
      have hznegC : -e z ∈ Set.rayRecessionCone ℝ C := by
        simpa using hzlinealC.1
      have hrecC' :
          Set.rayRecessionCone ℝ C' = e.symm '' Set.rayRecessionCone ℝ C := by
        simpa [C'] using
          (Set.rayRecessionCone_image_linearEquiv (e := e.symm.toLinearEquiv) (C := C))
      have hzrecC' : z ∈ Set.rayRecessionCone ℝ C' := by
        have hzmem : z ∈ e.symm '' Set.rayRecessionCone ℝ C := by
          refine ⟨e z, hzrecC, ?_⟩
          simp
        simpa [hrecC'] using hzmem
      have hznegC' : -z ∈ Set.rayRecessionCone ℝ C' := by
        have hzmem : -z ∈ e.symm '' Set.rayRecessionCone ℝ C := by
          refine ⟨-e z, hznegC, ?_⟩
          simp
        simpa [hrecC'] using hzmem
      have hzneg' : z ∈ -Set.rayRecessionCone ℝ C' := by
        simpa using hznegC'
      have hzlinealC' :
          z ∈ Set.linealitySpace C' := by
        have : z ∈ (-Set.rayRecessionCone ℝ C') ∩ Set.rayRecessionCone ℝ C' :=
          ⟨hzneg', hzrecC'⟩
        simpa [Set.linealitySpace] using this
      simpa [hCcl] using hzlinealC'
    have hclosure :
        closure (A '' C') = A '' closure C' :=
      closure_image_eq_image_closure_of_kernel_lineality
        (hCne := hCne') (hCconv := hCconv') A hlineal
    have hclosedA : IsClosed (A '' C') := by
      have hcl' : closure (A '' C') = A '' C' := by
        simpa [hCcl] using hclosure
      exact (closure_eq_iff_isClosed).1 hcl'
    have hAeq : A '' C' = e.symm '' K := by
      ext y
      constructor
      · rintro ⟨x, hxC', rfl⟩
        rcases hxC' with ⟨x0, hx0C, hx0eq⟩
        have hx0 : x = e.symm x0 := hx0eq.symm
        have hAx : A x = e.symm (π x0) := by
          simp [A, hx0]
        have hxK : π x0 ∈ K := by
          exact ⟨x0, hx0C, rfl⟩
        refine ⟨π x0, hxK, ?_⟩
        exact hAx.symm
      · rintro ⟨y0, hy0K, rfl⟩
        rcases hy0K with ⟨x0, hx0C, rfl⟩
        refine ⟨e.symm x0, ?_, ?_⟩
        · exact ⟨x0, hx0C, rfl⟩
        · simp [A]
    have hclosedK' : IsClosed (e.symm '' K) := by
      simpa [hAeq] using hclosedA
    let hhome' := (e.toAffineEquiv).toHomeomorphOfFiniteDimensional
    have hclosedK'' :
        IsClosed ((hhome' : _ → _) '' (e.symm '' K)) :=
      (hhome'.isClosed_image (s := e.symm '' K)).2 hclosedK'
    have hKeq : (e '' (e.symm '' K)) = K := by
      ext x
      constructor
      · rintro ⟨y, ⟨x0, hx0K, hx0eq⟩, rfl⟩
        have hy : y = e.symm x0 := hx0eq.symm
        simpa [hy] using hx0K
      · intro hx
        refine ⟨e.symm x, ?_, ?_⟩
        ·
          refine ⟨x, hx, ?_⟩
          simp
        · simp
    simpa [hKeq, hhome', AffineEquiv.coe_toHomeomorphOfFiniteDimensional] using hclosedK''
  have hfacesK : {F : Set (Fin n → ℝ) | IsFace (𝕜 := ℝ) K F}.Finite := by
    let f : Set (Fin n → ℝ) → Set (Fin n → ℝ) := fun F => C ∩ π ⁻¹' F
    have hK : K = π '' C := rfl
    have hMaps :
        Set.MapsTo f
          {F : Set (Fin n → ℝ) | IsFace (𝕜 := ℝ) K F}
          {F : Set (Fin n → ℝ) | IsFace (𝕜 := ℝ) C F} := by
      intro F hF
      have hface :
          IsFace (𝕜 := ℝ) C (C ∩ π ⁻¹' F) :=
        isFace_preimage_of_linear_projection
          (n := n) (C := C) (K := K) (F := F) hc hK hCpre hF
      simpa [f] using hface
    have hInj :
        Set.InjOn f {F : Set (Fin n → ℝ) | IsFace (𝕜 := ℝ) K F} := by
      intro F₁ hF₁ F₂ hF₂ hEq
      have hF₁subset : F₁ ⊆ K := hF₁.2.subset
      have hF₂subset : F₂ ⊆ K := hF₂.2.subset
      have hEq' : C ∩ π ⁻¹' F₁ = C ∩ π ⁻¹' F₂ := by
        simpa [f] using hEq
      ext y
      constructor
      · intro hy
        have hyK : y ∈ K := hF₁subset hy
        have hyK' : y ∈ π '' C := by
          simpa [hK] using hyK
        rcases hyK' with ⟨x, hxC, hxy⟩
        have hxpre₁ : x ∈ C ∩ π ⁻¹' F₁ := by
          refine ⟨hxC, ?_⟩
          have hpx : π x ∈ F₁ := by
            have hy' : y ∈ F₁ := hy
            simpa [hxy] using hy'
          simpa using hpx
        have hxpre₂ : x ∈ C ∩ π ⁻¹' F₂ := by
          simpa [hEq'] using hxpre₁
        have hpx : π x ∈ F₂ := by
          exact hxpre₂.2
        simpa [hxy] using hpx
      · intro hy
        have hyK : y ∈ K := hF₂subset hy
        have hyK' : y ∈ π '' C := by
          simpa [hK] using hyK
        rcases hyK' with ⟨x, hxC, hxy⟩
        have hxpre₂ : x ∈ C ∩ π ⁻¹' F₂ := by
          refine ⟨hxC, ?_⟩
          have hpx : π x ∈ F₂ := by
            have hy' : y ∈ F₂ := hy
            simpa [hxy] using hy'
          simpa using hpx
        have hxpre₁ : x ∈ C ∩ π ⁻¹' F₁ := by
          have hEq'' : C ∩ π ⁻¹' F₂ = C ∩ π ⁻¹' F₁ := by
            symm
            exact hEq'
          simpa [hEq''] using hxpre₂
        have hpx : π x ∈ F₁ := by
          exact hxpre₁.2
        simpa [hxy] using hpx
    exact Set.Finite.of_injOn hMaps hInj hfaces
  have hNoLinesK :
      ¬ ∃ y : Fin n → ℝ, y ≠ 0 ∧
        y ∈ (-Set.rayRecessionCone ℝ K) ∩ Set.rayRecessionCone ℝ K := by
    intro hbad
    rcases hbad with ⟨y, hyne, hylineal⟩
    have hyrec : y ∈ Set.rayRecessionCone ℝ K := hylineal.2
    have hyneg : -y ∈ Set.rayRecessionCone ℝ K := by
      simpa using hylineal.1
    rcases hKne with ⟨x0, hx0⟩
    have hx0W : x0 ∈ W := hKsubsetW hx0
    have hyrec' :
        ∀ x ∈ K, ∀ t : ℝ, 0 ≤ t → x + t • y ∈ K := by
      simpa [Set.rayRecessionCone] using hyrec
    have h1 : (0 : ℝ) ≤ 1 := by
      norm_num
    have hx0y : x0 + (1 : ℝ) • y ∈ K := hyrec' x0 hx0 1 h1
    have hx0y' : x0 + y ∈ K := by
      simpa using hx0y
    have hx0yW : x0 + y ∈ W := hKsubsetW hx0y'
    have hyW : y ∈ W := by
      have hsub : x0 + y - x0 ∈ W := by
        exact Submodule.sub_mem W hx0yW hx0W
      simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using hsub
    have hpy : π y = y := hprojW y hyW
    have hyrecC :
        y ∈ Set.rayRecessionCone ℝ C := by
      have hyrec'' :
          ∀ x ∈ C, ∀ t : ℝ, 0 ≤ t → x + t • y ∈ C := by
        intro x hx t ht
        have hxK : π x ∈ K := by
          refine ⟨x, hx, rfl⟩
        have hxK' : π x + t • y ∈ K := hyrec' (π x) hxK t ht
        have hπ : π (x + t • y) = π x + t • y := by
          calc
            π (x + t • y) = π x + π (t • y) := by simp
            _ = π x + t • π y := by simp
            _ = π x + t • y := by simpa [hpy]
        have hxpre' : x + t • y ∈ π ⁻¹' K := by
          have : π (x + t • y) ∈ K := by
            simpa [hπ] using hxK'
          simpa using this
        simpa [hCpre] using hxpre'
      simpa [Set.rayRecessionCone] using hyrec''
    have hynegC :
        -y ∈ Set.rayRecessionCone ℝ C := by
      have hyrec'neg :
          ∀ x ∈ K, ∀ t : ℝ, 0 ≤ t → x + t • (-y) ∈ K := by
        simpa [Set.rayRecessionCone] using hyneg
      have hyrec'' :
          ∀ x ∈ C, ∀ t : ℝ, 0 ≤ t → x + t • (-y) ∈ C := by
        intro x hx t ht
        have hxK : π x ∈ K := by
          refine ⟨x, hx, rfl⟩
        have hxK' : π x + t • (-y) ∈ K := hyrec'neg (π x) hxK t ht
        have hπ : π (x + t • (-y)) = π x + -(t • π y) := by
          simp [map_add, map_smul, map_neg, smul_neg]
        have hxK'' : π x + -(t • π y) ∈ K := by
          have hxK''' : π x + -(t • y) ∈ K := by
            simpa [smul_neg] using hxK'
          simpa [hpy] using hxK'''
        have hxpre' : x + t • (-y) ∈ π ⁻¹' K := by
          have : π (x + t • (-y)) ∈ K := by
            simpa [hπ] using hxK''
          simpa using this
        simpa [hCpre] using hxpre'
      simpa [Set.rayRecessionCone] using hyrec''
    have hylinealC : y ∈ coordLineality C := by
      have hyneg' : y ∈ -Set.rayRecessionCone ℝ C := by
        simpa using hynegC
      exact ⟨hyneg', hyrecC⟩
    have hyL : y ∈ L := by
      change y ∈ (L : Set _)
      rw [hL]
      exact hylinealC
    have hyWL : y ∈ (W ⊓ L : Submodule ℝ (Fin n → ℝ)) :=
      Submodule.mem_inf.mpr ⟨hyW, hyL⟩
    have hbot : (W ⊓ L : Submodule ℝ (Fin n → ℝ)) = ⊥ := by
      simpa using hWL.inf_eq_bot
    have hy0 : y ∈ (⊥ : Submodule ℝ (Fin n → ℝ)) := by
      simpa [hbot] using hyWL
    have hy0' : y = 0 := by
      simpa using hy0
    exact (hyne hy0').elim
  exact ⟨hclosedK, hfacesK, hNoLinesK⟩

/-- Recession directions of a subset of a submodule lie in it. -/
lemma rayRecessionCone_subset_submodule
    {E : Type*} [AddCommGroup E] [Module ℝ E] {K : Set E} {W : Submodule ℝ E}
    (hKsubset : K ⊆ (W : Set _)) (hKne : K.Nonempty) :
    Set.rayRecessionCone ℝ K ⊆ (W : Set _) := by
  intro y hy
  rcases hKne with ⟨x0, hx0⟩
  have hx0W : x0 ∈ W := hKsubset hx0
  have hyrec :
      ∀ x ∈ K, ∀ t : ℝ, 0 ≤ t → x + t • y ∈ K := by
    simpa [Set.rayRecessionCone] using hy
  have h1 : (0 : ℝ) ≤ 1 := by norm_num
  have hx0y : x0 + (1 : ℝ) • y ∈ K := hyrec x0 hx0 1 h1
  have hx0yW : x0 + y ∈ W := by
    have hx0y' : x0 + (1 : ℝ) • y ∈ K := hx0y
    have hx0y'' : x0 + y ∈ K := by
      simpa using hx0y'
    exact hKsubset hx0y''
  have hyW : y ∈ W := by
    have hsub : x0 + y - x0 ∈ W := Submodule.sub_mem W hx0yW hx0W
    simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using hsub
  exact hyW
