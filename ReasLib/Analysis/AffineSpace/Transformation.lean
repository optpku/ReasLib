/-
Project repository: https://github.com/optpku/ReasLib
-/

module

/-
Copyright (c) 2026 Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Pengfei Hao, Zaiwen Wen
-/

public import ReasLib.Analysis.AffineSpace.Coordinates
public import ReasLib.LinearAlgebra.AffineMap
import ReasLib.LinearAlgebra.Basis.Extension
import ReasLib.LinearAlgebra.AffineIndependent
import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Affine transformations of real coordinate spaces

A bijective affine transformation of `ℝ^n` can match any two equally sized
affinely independent indexed families point by point. When each family has
`n + 1` points, the transformation is unique.

Affine transformations preserve affine sets under images and preimages, and taking
an image commutes with taking the affine hull. Any two affine sets of equal signed
dimension in the same coordinate space are related by an ambient affine bijection.
-/

public section

namespace ReasLib

/-- Construct a linear equivalence sending the difference vectors of two affinely independent
families to each other. -/
private lemma exists_linearEquiv_map_tail_differences (m n : Nat)
    (b b' : Fin (m + 1) → Fin n → Real) :
    ReasLib.IsAffinelyIndependent m n b → ReasLib.IsAffinelyIndependent m n b' →
      ∃ A : (Fin n → Real) ≃ₗ[Real] (Fin n → Real),
        ∀ i : Fin m, A (b (Fin.succ i) - b 0) = b' (Fin.succ i) - b' 0 := by
  intro hb hb'
  have hv := (affineIndependent_iff_linearIndependent_tail_sub b).1
    ((isAffinelyIndependent_iff_affineIndependent m n b).1 hb)
  have hw := (affineIndependent_iff_linearIndependent_tail_sub b').1
    ((isAffinelyIndependent_iff_affineIndependent m n b').1 hb')
  exact hv.exists_linearEquiv_map hw rfl

/-- The affine map defined by a linear equivalence and a translation is affine and bijective. -/
private lemma isAffineTransformation_bijective_linearEquiv_shift (n : Nat)
    (A : (Fin n → Real) ≃ₗ[Real] (Fin n → Real)) (b0 b0' : Fin n → Real) :
    IsAffineTransformation n n (fun x => A (x - b0) + b0') ∧
      Function.Bijective (fun x => A (x - b0) + b0') := by
  let e : (Fin n → ℝ) ≃ᵃ[ℝ] (Fin n → ℝ) :=
    ((AffineEquiv.constVAdd ℝ (Fin n → ℝ) (-b0)).trans A.toAffineEquiv).trans
      (AffineEquiv.constVAdd ℝ (Fin n → ℝ) b0')
  have he : (e : (Fin n → ℝ) → (Fin n → ℝ)) = fun x => A (x - b0) + b0' := by
    funext x
    simp [e, vadd_eq_add, sub_eq_add_neg, add_comm]
  rw [← he]
  exact ⟨(affine_combination_iff_exists_affineMap _).2 ⟨e.toAffineMap, rfl⟩, e.bijective⟩

/-- Affinely independent families of size `n + 1` in `Real^n` span the whole space. -/
private lemma affineSpan_range_eq_top_of_full_independence (n : Nat)
    (b : Fin (n + 1) → Fin n → Real) :
    ReasLib.IsAffinelyIndependent n n b → affineSpan Real (Set.range b) = ⊤ := by
  intro hb
  have hAI : AffineIndependent Real b :=
    (ReasLib.isAffinelyIndependent_iff_affineIndependent n n b).1 hb
  have hcard : Fintype.card (Fin (n + 1)) =
      Module.finrank Real (Fin n → Real) + 1 := by
    simp
  exact
    (AffineIndependent.affineSpan_eq_top_iff_card_eq_finrank_add_one
        (k:=Real) (V:=Fin n → Real) (p:=b) hAI).2 hcard

/-- Two affinely independent families of the same size in a real coordinate space
are matched by a bijective affine transformation. In full dimension this transformation
is unique among affine bijections matching the families. -/
theorem exists_bijective_affineTransformation_of_independent (m n : Nat)
    (b b' : Fin (m + 1) → Fin n → Real) :
    ReasLib.IsAffinelyIndependent m n b → ReasLib.IsAffinelyIndependent m n b' →
      ∃ T : (Fin n → Real) → (Fin n → Real),
        IsAffineTransformation n n T ∧ Function.Bijective T ∧
          (∀ i : Fin (m + 1), T (b i) = b' i) ∧
          (m = n → ∀ T' : (Fin n → Real) → (Fin n → Real),
            IsAffineTransformation n n T' → Function.Bijective T' →
              (∀ i : Fin (m + 1), T' (b i) = b' i) → T' = T) := by
  intro hb hb'
  rcases exists_linearEquiv_map_tail_differences (m:=m) (n:=n) b b' hb hb' with ⟨A, hA⟩
  let T : (Fin n → Real) → (Fin n → Real) := fun x => A (x - b 0) + b' 0
  have hAffBij :
      IsAffineTransformation n n T ∧ Function.Bijective T := by
    simpa [T] using
      (isAffineTransformation_bijective_linearEquiv_shift n A (b 0) (b' 0))
  have hTpoints : ∀ i : Fin (m + 1), T (b i) = b' i := by
    intro i
    refine Fin.cases ?_ ?_ i
    · simp [T]
    · intro i
      calc
        T (b (Fin.succ i)) = A (b (Fin.succ i) - b 0) + b' 0 := by rfl
        _ = b' (Fin.succ i) - b' 0 + b' 0 := by simp [hA i]
        _ = b' (Fin.succ i) := by simp
  refine ⟨T, hAffBij.1, hAffBij.2, hTpoints, ?_⟩
  intro hm T' hAff' _ hT'points
  subst m
  have hbspan : affineSpan Real (Set.range b) = ⊤ := by
    simpa using
      (affineSpan_range_eq_top_of_full_independence (n:=n) (b:=b) hb)
  rcases (affine_combination_iff_exists_affineMap T).1 hAffBij.1 with ⟨f, hf⟩
  rcases (affine_combination_iff_exists_affineMap T').1 hAff' with ⟨f', hf'⟩
  have hEq : f' = f := by
    apply AffineMap.ext_on (k:=Real) (s:=Set.range b) hbspan
    intro x hx
    rcases hx with ⟨i, rfl⟩
    change (f' : (Fin n → ℝ) → (Fin n → ℝ)) (b i) =
      (f : (Fin n → ℝ) → (Fin n → ℝ)) (b i)
    rw [hf', hf, hT'points, hTpoints]
  have hEqfun :
      (f' : (Fin n → Real) → (Fin n → Real)) =
        (f : (Fin n → Real) → (Fin n → Real)) := by
    exact congrArg (fun g : (Fin n → Real) →ᵃ[Real] (Fin n → Real) =>
      (g : (Fin n → Real) → (Fin n → Real))) hEq
  calc
    T' = (f' : (Fin n → Real) → (Fin n → Real)) := hf'.symm
    _ = (f : (Fin n → Real) → (Fin n → Real)) := hEqfun
    _ = T := by simp [hf]

/-- The image of an affine set under an affine transformation is affine. -/
lemma IsAffineTransformation.image_affineSet (n m : Nat)
    (T : (Fin n → Real) → (Fin m → Real)) :
    IsAffineTransformation n m T →
      ∀ M : Set (Fin n → Real), IsAffineSet n M → IsAffineSet m (T '' M) := by
  intro hT M hM y1 y2 hy1 hy2 r
  rcases hy1 with ⟨x1, hx1, rfl⟩
  rcases hy2 with ⟨x2, hx2, rfl⟩
  refine ⟨(1 - r) • x1 + r • x2, hM x1 x2 hx1 hx2 r, ?_⟩
  exact hT x1 x2 r

/-- The preimage of an affine set under an affine transformation is affine. -/
lemma IsAffineTransformation.preimage_affineSet (n m : Nat)
    (T : (Fin n → Real) → (Fin m → Real)) :
    IsAffineTransformation n m T →
      ∀ N : Set (Fin m → Real), IsAffineSet m N → IsAffineSet n (T ⁻¹' N) := by
  intro hT N hN x y hx hy r
  have hx' : T x ∈ N := by simpa using hx
  have hy' : T y ∈ N := by simpa using hy
  have hcomb : (1 - r) • T x + r • T y ∈ N := hN (T x) (T y) hx' hy' r
  simpa [hT x y r] using hcomb

/-- An affine transformation sends affine sets to affine sets and commutes with affine hulls. -/
theorem IsAffineTransformation.image_affineSet_and_affineHull (n m : Nat)
    (T : (Fin n → Real) → (Fin m → Real)) :
    IsAffineTransformation n m T →
      (∀ M : Set (Fin n → Real), IsAffineSet n M → IsAffineSet m (T '' M)) ∧
      (∀ S : Set (Fin n → Real),
        affineHull m (T '' S) = T '' affineHull n S) := by
  intro hT
  refine ⟨IsAffineTransformation.image_affineSet n m T hT, ?_⟩
  obtain ⟨f, rfl⟩ := (affine_combination_iff_exists_affineMap T).1 hT
  intro S
  unfold affineHull
  rw [← AffineSubspace.coe_map, AffineSubspace.map_span]

/-- Affine sets of equal signed dimension in a real coordinate space are related by
a bijective affine transformation of the ambient space. -/
theorem exists_bijective_affineTransformation_image_eq_of_dim_eq (n : Nat)
    (M1 M2 : Set (Fin n → Real)) (hM1 : IsAffineSet n M1) (hM2 : IsAffineSet n M2)
    (hDim : affineSetDim n M1 hM1 = affineSetDim n M2 hM2) :
    ∃ T : (Fin n → Real) → (Fin n → Real),
      IsAffineTransformation n n T ∧ Function.Bijective T ∧ T '' M1 = M2 := by
  classical
  by_cases hne1 : Set.Nonempty M1
  · have hne2 : Set.Nonempty M2 := by
      by_contra hne2
      have hM2empty : M2 = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.2
        intro x hx
        exact hne2 ⟨x, hx⟩
      have hdim1_ne : affineSetDim n M1 hM1 ≠ -1 := by
        intro hdim1
        have hM1empty : M1 = ∅ :=
          (affineSetDim_eq_neg_one_iff_empty n M1 hM1).1 hdim1
        exact (Set.nonempty_iff_ne_empty.mp hne1) hM1empty
      have hdim2 : affineSetDim n M2 hM2 = -1 :=
        (affineSetDim_eq_neg_one_iff_empty n M2 hM2).2 hM2empty
      exact hdim1_ne (by simpa [hdim2] using hDim)
    obtain ⟨L1, b01, hM1trans⟩ := affineSet_exists_translate_submodule n M1 hM1 hne1
    obtain ⟨L2, b02, hM2trans⟩ := affineSet_exists_translate_submodule n M2 hM2 hne2
    have hdim1 : affineSetDim n M1 hM1 = Int.ofNat (Module.finrank Real L1) :=
      affineSetDim_eq_finrank_of_parallel n M1 hM1 hne1 L1 ⟨b01, hM1trans⟩
    have hdim2 : affineSetDim n M2 hM2 = Int.ofNat (Module.finrank Real L2) :=
      affineSetDim_eq_finrank_of_parallel n M2 hM2 hne2 L2 ⟨b02, hM2trans⟩
    have hfin : Module.finrank Real L2 = Module.finrank Real L1 := by
      have hInt :
          (Int.ofNat (Module.finrank Real L1)) =
            (Int.ofNat (Module.finrank Real L2)) := by
        calc
          Int.ofNat (Module.finrank Real L1) = affineSetDim n M1 hM1 := hdim1.symm
          _ = affineSetDim n M2 hM2 := hDim
          _ = Int.ofNat (Module.finrank Real L2) := hdim2
      exact (Int.ofNat_inj.mp hInt).symm
    let m : Nat := Module.finrank Real L1
    have hfin' : Module.finrank Real L2 = m := by
      simpa [m] using hfin
    let v1 : Module.Basis (Fin m) Real L1 := Module.finBasis Real L1
    let v2 : Module.Basis (Fin m) Real L2 := Module.finBasisOfFinrankEq Real L2 hfin'
    rcases
        exists_affinelyIndependent_family_of_basis (n:=n) (m:=m) (L:=L1) (v:=v1) (b0:=b01)
      with ⟨b, hAIb, hHullb⟩
    rcases
        exists_affinelyIndependent_family_of_basis (n:=n) (m:=m) (L:=L2) (v:=v2) (b0:=b02)
      with ⟨b', hAIb', hHullb'⟩
    rcases
        exists_bijective_affineTransformation_of_independent (m:=m) (n:=n) b b' hAIb hAIb'
      with ⟨T, hTaff, hTbij, hTpoints, hTunique⟩
    have hHullM1 : affineHull n (Set.range b) = M1 := by
      simpa [hM1trans] using hHullb
    have hHullM2 : affineHull n (Set.range b') = M2 := by
      simpa [hM2trans] using hHullb'
    refine ⟨T, hTaff, hTbij, ?_⟩
    have hRange : T '' Set.range b = Set.range b' := by
      rw [← Set.range_comp']
      exact congrArg Set.range (funext hTpoints)
    calc
      T '' M1 = T '' affineHull n (Set.range b) := by rw [hHullM1]
      _ = affineHull n (T '' Set.range b) :=
        ((IsAffineTransformation.image_affineSet_and_affineHull n n T hTaff).2 _).symm
      _ = M2 := by rw [hRange, hHullM2]
  · have hM1empty : M1 = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.2
      intro x hx
      exact hne1 ⟨x, hx⟩
    have hdim1 : affineSetDim n M1 hM1 = -1 :=
      (affineSetDim_eq_neg_one_iff_empty n M1 hM1).2 hM1empty
    have hdim2 : affineSetDim n M2 hM2 = -1 := by
      simpa [hdim1] using hDim.symm
    have hM2empty : M2 = ∅ :=
      (affineSetDim_eq_neg_one_iff_empty n M2 hM2).1 hdim2
    refine ⟨id, ?_, ?_, ?_⟩
    · intro x y r
      simp
    · exact Function.bijective_id
    · simp [hM1empty, hM2empty]

end ReasLib
