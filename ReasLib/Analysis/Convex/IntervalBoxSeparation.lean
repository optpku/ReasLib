module

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Changyu Zou, Chenyi Li, Guangxuan Pan, Pengfei Hao, Qiming Dai, Shu Miao, Siyuan Shao, Suwu Wu, Wanli Ma, Weiran Shi, Xinyi Guo, Xuran Sun, Yifan Bai, Yijie Wang, Yunfei Zhang, Yunxi Duan, Yuhao Jiang, Zebo Liu, Zhiyan Wang, Zichen Wang, xdedlhqhw
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@2ae8a0b0a2013b5f0bdd6a482d1872d2aa1a5462:ReasBook/Books/ConvexAnalysis_Rockafellar_1970/README.md (Contributors).
-/

public import ReasLib.Analysis.AffineSpace.Hyperplane
public import Mathlib.Analysis.Convex.Intrinsic
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import ReasLib.Analysis.Convex.HyperplaneSeparation
import ReasLib.Analysis.Convex.IntrinsicInterior.Euclidean
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Cases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Separation of interval boxes from subspaces

A nonempty product of real intervals disjoint from a subspace of a finite
real coordinate space admits a linear functional that vanishes on the
subspace and is strictly positive throughout the box. The proof first
obtains a weak separator from disjointness with the intrinsic interior.
On its zero face, nonzero coefficients pin the corresponding coordinates.
Induction on the remaining free coordinates and a perturbation then
give strict positivity on the whole box.

## References

* R. Tyrrell Rockafellar, *Convex Analysis*, Section 22.
-/

public section

/-- The coordinate orthogonal complement is the orthogonal submodule for the dot product. -/
theorem orthogonalComplement_eq_bilinOrthogonal {n : ℕ} (L : Submodule ℝ (Fin n → ℝ)) :
    orthogonalComplement n L =
      LinearMap.BilinForm.orthogonal
        (dotProductBilin (R := ℝ) (S := ℝ) (A := ℝ) (m := Fin n)) L := by
  ext x
  change (∀ y ∈ L, dotProduct x y = 0) ↔ _
  rw [LinearMap.BilinForm.mem_orthogonal_iff]
  change (∀ y ∈ L, dotProduct x y = 0) ↔ ∀ y ∈ L, dotProduct y x = 0
  simp only [dotProduct_comm x]

/-- Taking the coordinate orthogonal complement twice recovers the submodule. -/
theorem orthogonalComplement_orthogonalComplement {n : ℕ} (L : Submodule ℝ (Fin n → ℝ)) :
    orthogonalComplement n (orthogonalComplement n L) = L := by
  rw [orthogonalComplement_eq_bilinOrthogonal, orthogonalComplement_eq_bilinOrthogonal]
  apply LinearMap.BilinForm.orthogonal_orthogonal
  · exact ⟨fun x hx ↦ dotProduct_self_eq_zero.mp (hx x),
      fun x hx ↦ dotProduct_self_eq_zero.mp (hx x)⟩
  · intro x y hxy
    change dotProduct y x = 0
    rw [dotProduct_comm]
    exact hxy

/-- If a submodule misses the intrinsic interior of a nonempty convex set, an orthogonal
linear functional is nonnegative throughout the set and positive at some point. -/
theorem Submodule.exists_nonneg_dotProduct_of_disjoint_intrinsicInterior
    {n : ℕ} (L : Submodule ℝ (Fin n → ℝ)) (C : Set (Fin n → ℝ))
    (hne : C.Nonempty) (hconv : Convex ℝ C)
    (hdisj : Disjoint (L : Set (Fin n → ℝ)) (intrinsicInterior ℝ C)) :
    ∃ b ∈ orthogonalComplement n L,
      (∀ z ∈ C, 0 ≤ dotProduct b z) ∧ ∃ z ∈ C, 0 < dotProduct b z := by
  obtain ⟨H, hH⟩ :=
    (exists_hyperplaneSeparatesProperly_iff_disjoint_intrinsicInterior n
      (L : Set (Fin n → ℝ)) C ⟨0, L.zero_mem⟩ hne L.convex hconv).mpr
      (by simpa only [intrinsicInterior_coordinateSubmodule_eq] using hdisj)
  obtain ⟨b, β, _, rfl, hL, hC, hproper⟩ :=
    hyperplaneSeparatesProperly_oriented n H (L : Set (Fin n → ℝ)) C hH
  have hβ : β ≤ 0 := by simpa using hL 0 L.zero_mem
  have horth (x : Fin n → ℝ) (hx : x ∈ L) : dotProduct x b = 0 := by
    by_contra h
    let t := (β - 1) / dotProduct x b
    have ht := hL (t • x) (L.smul_mem t hx)
    have ht' : dotProduct (t • x) b = β - 1 := by
      rw [smul_dotProduct, smul_eq_mul, div_mul_cancel₀ _ h]
    linarith
  refine ⟨-b, ?_, ?_, ?_⟩
  · intro x hx
    rw [dotProduct_comm, dotProduct_neg, horth x hx, neg_zero]
  · intro x hx
    rw [dotProduct_comm, dotProduct_neg]
    exact neg_nonneg.mpr ((hC x hx).trans hβ)
  by_contra hnone
  have hzero (x : Fin n → ℝ) (hx : x ∈ C) : dotProduct x b = 0 := by
    have hnonneg : 0 ≤ dotProduct x b := by
      by_contra! hlt
      apply hnone
      exact ⟨x, hx, by rw [dotProduct_comm, dotProduct_neg]; exact neg_pos.mpr hlt⟩
    exact le_antisymm ((hC x hx).trans hβ) hnonneg
  obtain ⟨x, hx⟩ := hne
  have hβzero : β = 0 := le_antisymm hβ (hzero x hx ▸ hC x hx)
  exact hproper ⟨fun x hx ↦ (horth x hx).trans hβzero.symm,
    fun x hx ↦ (hzero x hx).trans hβzero.symm⟩

/-- a point on the zero face of a box-nonnegative functional is pinned
to the lower endpoint along positive coordinates and to the upper endpoint along negative
coordinates. -/
private lemma zeroFaceCoordinateSignControl
    {N : ℕ} (I : Fin N → Set ℝ)
    {c xF : Fin N → ℝ}
    (hNonnegOnBox : ∀ z : Fin N → ℝ, (∀ j, z j ∈ I j) → 0 ≤ dotProduct c z)
    (hxF : (∀ j, xF j ∈ I j) ∧ dotProduct c xF = 0) :
    (∀ j, 0 < c j → ∀ z : Fin N → ℝ, (∀ k, z k ∈ I k) → xF j ≤ z j) ∧
      (∀ j, c j < 0 → ∀ z : Fin N → ℝ, (∀ k, z k ∈ I k) → z j ≤ xF j) ∧
      (∀ j, ∀ z : Fin N → ℝ, (∀ k, z k ∈ I k) → 0 ≤ c j * (z j - xF j)) := by
  have hPosCoord :
      ∀ j, 0 < c j → ∀ z : Fin N → ℝ, (∀ k, z k ∈ I k) → xF j ≤ z j := by
    intro j hjPos z hzI
    by_contra hlt
    let z' : Fin N → ℝ := Function.update xF j (z j)
    have hz'I : ∀ k, z' k ∈ I k := by
      intro k
      by_cases hk : k = j
      · have hz'k : z' k = z j := by
          simp [z', hk]
        rw [hz'k]
        simpa [hk] using hzI j
      · simpa [z', Function.update, hk] using hxF.1 k
    have hz'decomp : z' = xF + Pi.single j (z j - xF j) := by
      ext k
      by_cases hk : k = j
      · simp [z', Function.update, hk, Pi.single, sub_eq_add_neg]
      · simp [z', Function.update, hk, Pi.single, sub_eq_add_neg]
    have hz'nonneg : 0 ≤ dotProduct c z' := hNonnegOnBox z' hz'I
    have hz'eq : dotProduct c z' = c j * (z j - xF j) := by
      calc
        dotProduct c z' = dotProduct c (xF + Pi.single j (z j - xF j)) := by
          rw [hz'decomp]
        _ = dotProduct c xF + c j * (z j - xF j) := by
          rw [dotProduct_add, dotProduct_single]
        _ = c j * (z j - xF j) := by simp [hxF.2]
    have hz'prod_nonneg : 0 ≤ c j * (z j - xF j) := by
      simpa [hz'eq] using hz'nonneg
    have hz'prod_neg : c j * (z j - xF j) < 0 := by
      exact mul_neg_of_pos_of_neg hjPos (sub_neg.mpr (lt_of_not_ge hlt))
    linarith
  have hNegCoord :
      ∀ j, c j < 0 → ∀ z : Fin N → ℝ, (∀ k, z k ∈ I k) → z j ≤ xF j := by
    intro j hjNeg z hzI
    by_contra hgt
    let z' : Fin N → ℝ := Function.update xF j (z j)
    have hz'I : ∀ k, z' k ∈ I k := by
      intro k
      by_cases hk : k = j
      · have hz'k : z' k = z j := by
          simp [z', hk]
        rw [hz'k]
        simpa [hk] using hzI j
      · simpa [z', Function.update, hk] using hxF.1 k
    have hz'decomp : z' = xF + Pi.single j (z j - xF j) := by
      ext k
      by_cases hk : k = j
      · simp [z', Function.update, hk, Pi.single, sub_eq_add_neg]
      · simp [z', Function.update, hk, Pi.single, sub_eq_add_neg]
    have hz'nonneg : 0 ≤ dotProduct c z' := hNonnegOnBox z' hz'I
    have hz'eq : dotProduct c z' = c j * (z j - xF j) := by
      calc
        dotProduct c z' = dotProduct c (xF + Pi.single j (z j - xF j)) := by
          rw [hz'decomp]
        _ = dotProduct c xF + c j * (z j - xF j) := by
          rw [dotProduct_add, dotProduct_single]
        _ = c j * (z j - xF j) := by simp [hxF.2]
    have hz'prod_nonneg : 0 ≤ c j * (z j - xF j) := by
      simpa [hz'eq] using hz'nonneg
    have hz'prod_neg : c j * (z j - xF j) < 0 := by
      exact mul_neg_of_neg_of_pos hjNeg (sub_pos.mpr (lt_of_not_ge hgt))
    linarith
  refine ⟨hPosCoord, hNegCoord, ?_⟩
  intro j z hzI
  by_cases hjPos : 0 < c j
  · -- Positive coordinates can only move upward away from a zero-face point.
    exact mul_nonneg (le_of_lt hjPos) (sub_nonneg.mpr (hPosCoord j hjPos z hzI))
  · by_cases hjNeg : c j < 0
    · -- Negative coordinates can only move downward away from a zero-face point.
      exact mul_nonneg_of_nonpos_of_nonpos
        (le_of_lt hjNeg) (sub_nonpos.mpr (hNegCoord j hjNeg z hzI))
    · -- The zero coefficient contributes nothing.
      have hjZero : c j = 0 := by linarith
      simp [hjZero]

/-- replacing every active coordinate of a box point by the
corresponding coordinate of a zero-face point lands back in the zero face, and the discarded
active-coordinate part has nonnegative `c`-pairing. -/
private lemma zeroFaceProjectionToPinnedFace
    {N : ℕ} (I : Fin N → Set ℝ)
    {c xF z : Fin N → ℝ}
    (hNonnegOnBox : ∀ w : Fin N → ℝ, (∀ j, w j ∈ I j) → 0 ≤ dotProduct c w)
    (hxF : (∀ j, xF j ∈ I j) ∧ dotProduct c xF = 0)
    (hzI : ∀ j, z j ∈ I j) :
    let π : Fin N → ℝ := fun j ↦ if c j = 0 then z j else xF j
    (∀ j, π j ∈ I j) ∧ dotProduct c π = 0 ∧ 0 ≤ dotProduct c (z - π) := by
  classical
  let π : Fin N → ℝ := fun j ↦ if c j = 0 then z j else xF j
  have hCoordSignControl :
      (∀ j, 0 < c j → ∀ w : Fin N → ℝ, (∀ k, w k ∈ I k) → xF j ≤ w j) ∧
        (∀ j, c j < 0 → ∀ w : Fin N → ℝ, (∀ k, w k ∈ I k) → w j ≤ xF j) ∧
        (∀ j, ∀ w : Fin N → ℝ, (∀ k, w k ∈ I k) → 0 ≤ c j * (w j - xF j)) :=
    zeroFaceCoordinateSignControl
      (I := I) (c := c) (xF := xF) hNonnegOnBox hxF
  refine ⟨?_, ?_, ?_⟩
  · -- The projection only swaps coordinates between two known points of the interval box.
    intro j
    by_cases hj : c j = 0
    · simp [hj, hzI j]
    · simp [hj, hxF.1 j]
  · -- Zero coordinates keep the old value, while active coordinates are pinned to `xF`.
    calc
      dotProduct c π = ∑ j : Fin N, c j * π j := by
        rfl
      _ = ∑ j : Fin N, c j * xF j := by
        refine Finset.sum_congr rfl ?_
        intro j hj
        by_cases hjc : c j = 0
        · simp [π, hjc]
        · simp [π, hjc]
      _ = dotProduct c xF := by
        rfl
      _ = 0 := hxF.2
  · -- Each coordinate contribution to the discarded active part is nonnegative.
    have hTermNonneg :
        ∀ j : Fin N, 0 ≤ c j * ((z - π) j) := by
      intro j
      by_cases hj : c j = 0
      · simp [π, hj]
      · have hzCoord : 0 ≤ c j * (z j - xF j) := hCoordSignControl.2.2 j z hzI
        simpa [π, hj, sub_eq_add_neg] using hzCoord
    calc
      0 ≤ ∑ j : Fin N, c j * ((z - π) j) := by
        exact Finset.sum_nonneg (by intro j hj; exact hTermNonneg j)
      _ = dotProduct c (z - π) := by
        rfl

/-- pin the active coordinates of `c` to the chosen zero-face point
`xF` and leave the inactive coordinates equal to the original interval family. -/
def zeroFacePinnedIntervalFamily
    {N : ℕ} (I : Fin N → Set ℝ) (c xF : Fin N → ℝ) : Fin N → Set ℝ :=
  fun j ↦ if c j = 0 then I j else {xF j}

/-- the zero face through `xF` is exactly the interval box obtained by
pinning the active coordinates of `c` to `xF`. -/
private lemma zeroFaceAsPinnedIntervalBox
    {N : ℕ} (I : Fin N → Set ℝ)
    (hI_interval : ∀ j, Set.OrdConnected (I j))
    {c xF : Fin N → ℝ}
    (hNonnegOnBox : ∀ z : Fin N → ℝ, (∀ j, z j ∈ I j) → 0 ≤ dotProduct c z)
    (hxF : (∀ j, xF j ∈ I j) ∧ dotProduct c xF = 0) :
    let IFace := zeroFacePinnedIntervalFamily I c xF
    (∀ j, Set.OrdConnected (IFace j)) ∧
      (∀ j, (IFace j).Nonempty) ∧
      ({z : Fin N → ℝ | ∀ j, z j ∈ IFace j} =
        ({z : Fin N → ℝ | ∀ j, z j ∈ I j} ∩
          {z : Fin N → ℝ | dotProduct c z = 0})) := by
  classical
  let IFace := zeroFacePinnedIntervalFamily I c xF
  have hCoordSignControl :
      (∀ j, 0 < c j → ∀ z : Fin N → ℝ, (∀ k, z k ∈ I k) → xF j ≤ z j) ∧
        (∀ j, c j < 0 → ∀ z : Fin N → ℝ, (∀ k, z k ∈ I k) → z j ≤ xF j) ∧
        (∀ j, ∀ z : Fin N → ℝ, (∀ k, z k ∈ I k) → 0 ≤ c j * (z j - xF j)) :=
    zeroFaceCoordinateSignControl
      (I := I) (c := c) (xF := xF) hNonnegOnBox hxF
  refine ⟨?_, ?_, ?_⟩
  · intro j
    -- The pinned family is either the original interval or a singleton coordinate slice.
    by_cases hj : c j = 0
    · simpa [IFace, zeroFacePinnedIntervalFamily, hj] using hI_interval j
    · simpa [IFace, zeroFacePinnedIntervalFamily, hj] using
        (Set.ordConnected_singleton : Set.OrdConnected ({xF j} : Set ℝ))
  · intro j
    -- Nonemptiness comes from either the original interval or the pinned face point itself.
    by_cases hj : c j = 0
    · exact ⟨xF j, by simpa [IFace, zeroFacePinnedIntervalFamily, hj] using hxF.1 j⟩
    · exact ⟨xF j, by simp [zeroFacePinnedIntervalFamily, hj]⟩
  · -- Compare the pinned box with the literal zero face in both directions.
    ext z
    constructor
    · intro hz
      refine ⟨?_, ?_⟩
      · intro j
        by_cases hj : c j = 0
        · simpa [IFace, zeroFacePinnedIntervalFamily, hj] using hz j
        · have hzj : z j = xF j := by
            simpa [IFace, zeroFacePinnedIntervalFamily, hj] using hz j
          rw [hzj]
          exact hxF.1 j
      · calc
          dotProduct c z = ∑ j : Fin N, c j * z j := by
            rfl
          _ = ∑ j : Fin N, c j * xF j := by
            refine Finset.sum_congr rfl ?_
            intro j hj
            by_cases hjc : c j = 0
            · simp [hjc]
            · have hzj : z j = xF j := by
                simpa [IFace, zeroFacePinnedIntervalFamily, hjc] using hz j
              simp [hzj]
          _ = dotProduct c xF := by
            rfl
          _ = 0 := hxF.2
    · rintro ⟨hzI, hzZero⟩
      intro j
      by_cases hj : c j = 0
      · simpa [IFace, zeroFacePinnedIntervalFamily, hj] using hzI j
      · have hTermsNonneg :
          ∀ k : Fin N, 0 ≤ c k * (z k - xF k) := by
            intro k
            exact hCoordSignControl.2.2 k z hzI
        have hSumZero :
            ∑ k : Fin N, c k * (z k - xF k) = 0 := by
          have hDiffZero : dotProduct c (z - xF) = 0 := by
            have hzZeroEq : dotProduct c z = 0 := hzZero
            calc
              dotProduct c (z - xF) = dotProduct c z - dotProduct c xF := by
                simp [dotProduct, Finset.sum_sub_distrib, mul_sub]
              _ = 0 := by simp [hzZeroEq, hxF.2]
          simpa [dotProduct] using hDiffZero
        have hAllZero :
            ∀ k ∈ Finset.univ, c k * (z k - xF k) = 0 := by
          exact
            (Finset.sum_eq_zero_iff_of_nonneg
              (s := Finset.univ)
              (f := fun k : Fin N ↦ c k * (z k - xF k))
              (by intro k hk; exact hTermsNonneg k)).1 hSumZero
        have hTermZero : c j * (z j - xF j) = 0 := hAllZero j (by simp)
        have hzj : z j = xF j := by
          have hDiffZero : z j - xF j = 0 := by
            exact (mul_eq_zero.mp hTermZero).resolve_left hj
          linarith
        simpa [IFace, zeroFacePinnedIntervalFamily, hj, hzj]

/-- if a weak separator is strictly positive somewhere on the box,
then some active coordinate was not already forced to a singleton interval. -/
private lemma zeroFaceHasActiveNonSubsingletonCoordinate
    {N : ℕ} (I : Fin N → Set ℝ)
    {c xF : Fin N → ℝ}
    (hxF : (∀ j, xF j ∈ I j) ∧ dotProduct c xF = 0)
    (hStrictSome : ∃ z : Fin N → ℝ, (∀ j, z j ∈ I j) ∧ 0 < dotProduct c z) :
    ∃ j : Fin N, c j ≠ 0 ∧ ¬ Set.Subsingleton (I j) := by
  rcases hStrictSome with ⟨z, hzI, hzPos⟩
  by_contra hNoCoord
  have hPinnedActive :
      ∀ j : Fin N, c j ≠ 0 → z j = xF j := by
    intro j hj
    by_contra hzjxF
    have hNotSub : ¬ Set.Subsingleton (I j) := by
      intro hSub
      exact hzjxF (hSub (hzI j) (hxF.1 j))
    exact hNoCoord ⟨j, hj, hNotSub⟩
  have hDotEq :
      dotProduct c z = dotProduct c xF := by
    calc
      dotProduct c z = ∑ j : Fin N, c j * z j := by
        rfl
      _ = ∑ j : Fin N, c j * xF j := by
        refine Finset.sum_congr rfl ?_
        intro j hj
        by_cases hjc : c j = 0
        · simp [hjc]
        · simp [hPinnedActive j hjc]
      _ = dotProduct c xF := by
        rfl
  have : 0 < dotProduct c xF := by simpa [hDotEq] using hzPos
  linarith [hxF.2]

/-- count the coordinates whose interval is not already forced to a
singleton. -/
private noncomputable def freeCoordCount {N : ℕ} (I : Fin N → Set ℝ) : ℕ :=
  (@Finset.filter (Fin N) (fun j ↦ ¬ Set.Subsingleton (I j)) (Classical.decPred _)
    Finset.univ).card

/-- pinning an active coordinate to the zero-face point strictly lowers
the number of non-singleton coordinates. -/
private lemma pinnedIntervalFamilyFreeCoordCountLt
    {N : ℕ} (I : Fin N → Set ℝ) {c xF : Fin N → ℝ}
    {j : Fin N} (hjc : c j ≠ 0) (hjfree : ¬ Set.Subsingleton (I j)) :
    freeCoordCount
        (zeroFacePinnedIntervalFamily I c xF) <
      freeCoordCount I := by
  classical
  let IFace := zeroFacePinnedIntervalFamily I c xF
  let s : Finset (Fin N) := Finset.univ.filter fun k ↦ ¬ Set.Subsingleton (I k)
  let sFace : Finset (Fin N) := Finset.univ.filter fun k ↦ ¬ Set.Subsingleton (IFace k)
  have hsFace_subset : sFace ⊆ s := by
    intro k hk
    have hkFace : ¬ Set.Subsingleton (IFace k) := (Finset.mem_filter.mp hk).2
    by_cases hkc : c k = 0
    · have hkI : ¬ Set.Subsingleton (I k) := by
        simpa [IFace, zeroFacePinnedIntervalFamily, hkc] using hkFace
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkI⟩
    · have hkSingleton : Set.Subsingleton (IFace k) := by
        simpa [IFace, zeroFacePinnedIntervalFamily, hkc] using
          (Set.subsingleton_singleton : Set.Subsingleton ({xF k} : Set ℝ))
      exact (hkFace hkSingleton).elim
  have hj_mem_s : j ∈ s := by
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjfree⟩
  have hj_not_mem_sFace : j ∉ sFace := by
    have hjSingleton : Set.Subsingleton (IFace j) := by
      simpa [IFace, zeroFacePinnedIntervalFamily, hjc] using
        (Set.subsingleton_singleton : Set.Subsingleton ({xF j} : Set ℝ))
    intro hjMem
    exact (Finset.mem_filter.mp hjMem).2 hjSingleton
  have hsFace_ssubset : sFace ⊂ s := by
    refine ⟨hsFace_subset, ?_⟩
    intro hsSubset
    exact hj_not_mem_sFace (hsSubset hj_mem_s)
  simpa [freeCoordCount, IFace, s, sFace] using
    Finset.card_lt_card hsFace_ssubset

/-- if a box-nonnegative separator never vanishes on the box, then it
is already strictly positive on every box point. -/
private lemma weakSeparatorWithoutZeroFaceIsStrict
    {N : ℕ} (I : Fin N → Set ℝ) {c : Fin N → ℝ}
    (hNonnegOnBox : ∀ z : Fin N → ℝ, (∀ j, z j ∈ I j) → 0 ≤ dotProduct c z)
    (hNoZeroFace : ¬ ∃ z : Fin N → ℝ, (∀ j, z j ∈ I j) ∧ dotProduct c z = 0) :
    ∀ z : Fin N → ℝ, (∀ j, z j ∈ I j) → 0 < dotProduct c z := by
  intro z hzI
  -- Nonnegativity is given; the only excluded case is equality to zero on the box.
  have hNonneg : 0 ≤ dotProduct c z := hNonnegOnBox z hzI
  have hNe : dotProduct c z ≠ 0 := by
    intro hzZero
    exact hNoZeroFace ⟨z, hzI, hzZero⟩
  exact lt_of_le_of_ne hNonneg (Ne.symm hNe)

/-- a strict separator on the pinned zero face can be perturbed back to
the original box by keeping the active coefficients of `c` dominant. -/
private lemma smallPerturbationFromPinnedFaceStrictSeparator
    {N : ℕ} (I : Fin N → Set ℝ)
    {c xF d : Fin N → ℝ}
    (hNonnegOnBox : ∀ z : Fin N → ℝ, (∀ j, z j ∈ I j) → 0 ≤ dotProduct c z)
    (hxF : (∀ j, xF j ∈ I j) ∧ dotProduct c xF = 0)
    (hSepFace : ∀ z : Fin N → ℝ, (∀ j, z j ∈ zeroFacePinnedIntervalFamily I c xF j) →
      0 < dotProduct d z) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ z : Fin N → ℝ, (∀ j, z j ∈ I j) → 0 < dotProduct (c + ε • d) z := by
  classical
  let R : ℝ := ∑ j : Fin N, |if c j = 0 then 0 else d j / c j|
  have hRnonneg : 0 ≤ R := by
    -- Every summand is an absolute value, so the whole finite sum is nonnegative.
    exact Finset.sum_nonneg (by
      intro j hj
      exact abs_nonneg _)
  let ε : ℝ := (R + 1)⁻¹
  have hεpos : 0 < ε := by
    -- The denominator is strictly positive because `R ≥ 0`.
    exact inv_pos.mpr (by linarith [hRnonneg])
  refine ⟨ε, hεpos, ?_⟩
  intro z hzI
  let π : Fin N → ℝ := fun j ↦ if c j = 0 then z j else xF j
  have hProj :
      (∀ j, π j ∈ I j) ∧ dotProduct c π = 0 ∧ 0 ≤ dotProduct c (z - π) :=
    zeroFaceProjectionToPinnedFace
      (I := I) (c := c) (xF := xF) (z := z) hNonnegOnBox hxF hzI
  have hπI : ∀ j, π j ∈ I j := hProj.1
  have hπZero : dotProduct c π = 0 := hProj.2.1
  have hDiffCoordNonneg : ∀ j : Fin N, 0 ≤ c j * ((z - π) j) := by
    intro j
    by_cases hj : c j = 0
    · -- Inactive coordinates are unchanged by the projection, so their contribution vanishes.
      simp [π, hj]
    · -- Active coordinates keep the same sign pattern as `c` by the zero-face pinning lemma.
      have hCoord :
          (∀ j, 0 < c j → ∀ w : Fin N → ℝ, (∀ k, w k ∈ I k) → xF j ≤ w j) ∧
            (∀ j, c j < 0 → ∀ w : Fin N → ℝ, (∀ k, w k ∈ I k) → w j ≤ xF j) ∧
            (∀ j, ∀ w : Fin N → ℝ, (∀ k, w k ∈ I k) → 0 ≤ c j * (w j - xF j)) :=
        zeroFaceCoordinateSignControl
          (I := I) (c := c) (xF := xF) hNonnegOnBox hxF
      simpa [π, hj, sub_eq_add_neg] using hCoord.2.2 j z hzI
  have hDiffLowerBound :
      -R * dotProduct c (z - π) ≤ dotProduct d (z - π) := by
    have hTermBound :
        ∀ j : Fin N, -R * (c j * ((z - π) j)) ≤ d j * ((z - π) j) := by
      intro j
      by_cases hj : c j = 0
      · -- Zero coordinates contribute nothing to either side.
        simp [π, hj]
      · have hAbsLe :
          |d j / c j| ≤ R := by
          have hSingle :
              |if c j = 0 then 0 else d j / c j| ≤
                ∑ k : Fin N, |if c k = 0 then 0 else d k / c k| := by
            simpa [R] using
              (Finset.single_le_sum
                (fun k hk ↦ abs_nonneg (if c k = 0 then 0 else d k / c k))
                (by simp : j ∈ (Finset.univ : Finset (Fin N))))
          simpa [hj, R] using hSingle
        have hRatioLe : -(d j / c j) ≤ R := by
          exact le_trans (neg_le_abs (d j / c j)) hAbsLe
        have hMulLe :
            (-(d j / c j)) * (c j * ((z - π) j)) ≤
              R * (c j * ((z - π) j)) := by
          exact mul_le_mul_of_nonneg_right hRatioLe (hDiffCoordNonneg j)
        have hCancel :
            (-(d j / c j)) * (c j * ((z - π) j)) = -(d j * ((z - π) j)) := by
          field_simp [hj]
        have hTarget :
            -(d j * ((z - π) j)) ≤ R * (c j * ((z - π) j)) := by
          rw [← hCancel]
          exact hMulLe
        linarith
    have hSumLe :
        ∑ j : Fin N, (-R * (c j * ((z - π) j))) ≤
          ∑ j : Fin N, d j * ((z - π) j) := by
      exact Finset.sum_le_sum (by
        intro j hj
        exact hTermBound j)
    have hLeft :
        ∑ j : Fin N, (-R * (c j * ((z - π) j))) = -R * dotProduct c (z - π) := by
      rw [dotProduct, ← Finset.mul_sum]
    have hRight :
        ∑ j : Fin N, d j * ((z - π) j) = dotProduct d (z - π) := by
      rfl
    rw [hLeft, hRight] at hSumLe
    simpa using hSumLe
  have hπFace :
      ∀ j, π j ∈ zeroFacePinnedIntervalFamily I c xF j := by
    intro j
    by_cases hj : c j = 0
    · simpa [π, zeroFacePinnedIntervalFamily, hj] using hzI j
    · simp [π, zeroFacePinnedIntervalFamily, hj]
  have hπPos : 0 < dotProduct d π := hSepFace π hπFace
  have hCoeffNonneg : 0 ≤ 1 - ε * R := by
    have hEq : 1 - ε * R = ε := by
      have hDenom : R + 1 ≠ 0 := by linarith [hRnonneg]
      calc
        1 - ε * R = 1 - (R + 1)⁻¹ * R := by rfl
        _ = (R + 1)⁻¹ := by
          field_simp [hDenom]
          ring
    simpa [hEq] using le_of_lt hεpos
  have hExpand :
      dotProduct (c + ε • d) z =
        dotProduct c (z - π) + ε * dotProduct d (z - π) + ε * dotProduct d π := by
    -- Split `z` into the pinned face point plus its active deviation.
    have hzDecomp : z = (z - π) + π := by
      ext j
      simp [sub_eq_add_neg]
    have hSplit :
        dotProduct (c + ε • d) z =
          dotProduct (c + ε • d) (z - π) + dotProduct (c + ε • d) π := by
      have hArg :
          dotProduct (c + ε • d) z =
            dotProduct (c + ε • d) ((z - π) + π) := by
        exact congrArg (fun w ↦ dotProduct (c + ε • d) w) hzDecomp
      calc
        dotProduct (c + ε • d) z = dotProduct (c + ε • d) ((z - π) + π) := hArg
        _ = dotProduct (c + ε • d) (z - π) + dotProduct (c + ε • d) π := by
          rw [dotProduct_add]
    calc
      dotProduct (c + ε • d) z
          = dotProduct (c + ε • d) (z - π) + dotProduct (c + ε • d) π := hSplit
      _ = (dotProduct c (z - π) + dotProduct (ε • d) (z - π)) +
            (dotProduct c π + dotProduct (ε • d) π) := by
            rw [add_dotProduct, add_dotProduct]
      _ = dotProduct c (z - π) + ε • (dotProduct d (z - π)) + ε • (dotProduct d π) := by
            rw [smul_dotProduct, smul_dotProduct, hπZero]
            ring
      _ = dotProduct c (z - π) + ε * dotProduct d (z - π) + ε * dotProduct d π := by
            simp [smul_eq_mul]
  have hNonnegPart :
      0 ≤ dotProduct c (z - π) + ε * dotProduct d (z - π) := by
    have hMain :
        0 ≤ (1 - ε * R) * dotProduct c (z - π) := by
      exact mul_nonneg hCoeffNonneg hProj.2.2
    have hLower :
        (1 - ε * R) * dotProduct c (z - π) ≤
          dotProduct c (z - π) + ε * dotProduct d (z - π) := by
      have hScaled := mul_le_mul_of_nonneg_left hDiffLowerBound (le_of_lt hεpos)
      linarith
    exact le_trans hMain hLower
  -- The dominant `c`-part is nonnegative, while `d` is strictly positive on the pinned face.
  rw [hExpand]
  linarith [hNonnegPart, mul_pos hεpos hπPos]

/-- recurse on the number of non-singleton coordinates to upgrade a
weak interval-box separator to a strict one. -/
private lemma intervalBoxNonnegativeSeparatorUpgradeAux
    {N : ℕ} (n : ℕ) :
    ∀ (L : Submodule ℝ (Fin N → ℝ)) (I : Fin N → Set ℝ),
      freeCoordCount I ≤ n →
      (∀ j, Set.OrdConnected (I j)) →
      (∀ j, (I j).Nonempty) →
      ∀ {c : Fin N → ℝ},
        c ∈ orthogonalComplement N L →
        (¬ ∃ z : Fin N → ℝ, z ∈ L ∧ ∀ j, z j ∈ I j) →
        (∀ z : Fin N → ℝ, (∀ j, z j ∈ I j) → 0 ≤ dotProduct c z) →
        (∃ z : Fin N → ℝ, (∀ j, z j ∈ I j) ∧ 0 < dotProduct c z) →
        ∃ c' : Fin N → ℝ,
          c' ∈ orthogonalComplement N L ∧ ∀ z : Fin N → ℝ, (∀ j, z j ∈ I j) → 0 < dotProduct c' z := by
  induction n with
  | zero =>
    intro L I hCount hI_interval hI_nonempty c hcOrth hNoPrimal hNonnegOnBox hStrictSome
    by_cases hNoZeroFace : ¬ ∃ xF : Fin N → ℝ, (∀ j, xF j ∈ I j) ∧ dotProduct c xF = 0
    · -- If the weak separator never vanishes on the box, it is already strict.
      exact ⟨c, hcOrth,
        weakSeparatorWithoutZeroFaceIsStrict
          (I := I) hNonnegOnBox hNoZeroFace⟩
    · exfalso
      rcases not_not.mp hNoZeroFace with ⟨xF, hxFI, hxFZero⟩
      have hActive :
          ∃ j : Fin N, c j ≠ 0 ∧ ¬ Set.Subsingleton (I j) := by
        exact zeroFaceHasActiveNonSubsingletonCoordinate
          (I := I) (c := c) (xF := xF) ⟨hxFI, hxFZero⟩ hStrictSome
      rcases hActive with ⟨j, hjc, hjfree⟩
      have hCountLt :
          freeCoordCount
              (zeroFacePinnedIntervalFamily I c xF) <
            freeCoordCount I :=
        pinnedIntervalFamilyFreeCoordCountLt
          (I := I) (c := c) (xF := xF) hjc hjfree
      have hCountFaceLe :
          freeCoordCount
              (zeroFacePinnedIntervalFamily I c xF) < 0 := by
        exact lt_of_lt_of_le hCountLt hCount
      exact (Nat.not_lt_zero _ hCountFaceLe).elim
  | succ n ih =>
    intro L I hCount hI_interval hI_nonempty c hcOrth hNoPrimal hNonnegOnBox hStrictSome
    by_cases hNoZeroFace : ¬ ∃ xF : Fin N → ℝ, (∀ j, xF j ∈ I j) ∧ dotProduct c xF = 0
    · -- Once the zero face is empty, the current weak separator is already strictly positive.
      exact ⟨c, hcOrth,
        weakSeparatorWithoutZeroFaceIsStrict
          (I := I) hNonnegOnBox hNoZeroFace⟩
    · rcases not_not.mp hNoZeroFace with ⟨xF, hxFI, hxFZero⟩
      let IFace := zeroFacePinnedIntervalFamily I c xF
      have hFaceEqData :
          (∀ j, Set.OrdConnected (IFace j)) ∧
            (∀ j, (IFace j).Nonempty) ∧
            ({z : Fin N → ℝ | ∀ j, z j ∈ IFace j} =
              ({z : Fin N → ℝ | ∀ j, z j ∈ I j} ∩
                {z : Fin N → ℝ | dotProduct c z = 0})) :=
        zeroFaceAsPinnedIntervalBox
          (I := I) (c := c) (xF := xF) hI_interval hNonnegOnBox ⟨hxFI, hxFZero⟩
      have hIFace_interval : ∀ j, Set.OrdConnected (IFace j) := hFaceEqData.1
      have hIFace_nonempty : ∀ j, (IFace j).Nonempty := hFaceEqData.2.1
      have hFaceEq :
          {z : Fin N → ℝ | ∀ j, z j ∈ IFace j} =
            ({z : Fin N → ℝ | ∀ j, z j ∈ I j} ∩
              {z : Fin N → ℝ | dotProduct c z = 0}) := hFaceEqData.2.2
      have hNoPrimalFace : ¬ ∃ z : Fin N → ℝ, z ∈ L ∧ ∀ j, z j ∈ IFace j := by
        intro hFacePoint
        rcases hFacePoint with ⟨z, hzL, hzIFace⟩
        have hzFace : z ∈ ({z : Fin N → ℝ | ∀ j, z j ∈ I j} ∩
            {z : Fin N → ℝ | dotProduct c z = 0}) := by
          rw [← hFaceEq]
          exact hzIFace
        exact hNoPrimal ⟨z, hzL, hzFace.1⟩
      have hIFace : (Set.univ.pi IFace).Nonempty :=
        Set.univ_pi_nonempty_iff.mpr hIFace_nonempty
      have hConvFace : Convex ℝ (Set.univ.pi IFace) :=
        convex_pi fun {j} _ ↦ (hIFace_interval j).convex
      have hDisjoint : Disjoint (L : Set (Fin N → ℝ)) (intrinsicInterior ℝ (Set.univ.pi IFace)) := by
        rw [Set.disjoint_left]
        exact fun _ hzL hz ↦ hNoPrimalFace ⟨_, hzL, Set.mem_univ_pi.mp (intrinsicInterior_subset hz)⟩
      obtain ⟨d, hdOrth, hNonnegFace, z, hzFace, hzPos⟩ :=
        L.exists_nonneg_dotProduct_of_disjoint_intrinsicInterior (Set.univ.pi IFace)
          hIFace hConvFace hDisjoint
      have hNonnegOnIFace (z : Fin N → ℝ) (hz : ∀ j, z j ∈ IFace j) : 0 ≤ dotProduct d z :=
        hNonnegFace z (Set.mem_univ_pi.mpr hz)
      have hStrictSomeIFace :
          ∃ z : Fin N → ℝ, (∀ j, z j ∈ IFace j) ∧ 0 < dotProduct d z :=
        ⟨z, Set.mem_univ_pi.mp hzFace, hzPos⟩
      have hActive :
          ∃ j : Fin N, c j ≠ 0 ∧ ¬ Set.Subsingleton (I j) := by
        exact zeroFaceHasActiveNonSubsingletonCoordinate
          (I := I) (c := c) (xF := xF) ⟨hxFI, hxFZero⟩ hStrictSome
      rcases hActive with ⟨j, hjc, hjfree⟩
      have hCountFaceLt :
          freeCoordCount IFace <
            freeCoordCount I := by
        simpa [IFace] using
          pinnedIntervalFamilyFreeCoordCountLt
            (I := I) (c := c) (xF := xF) hjc hjfree
      have hCountFaceLe :
          freeCoordCount IFace ≤ n := by
        exact Nat.lt_succ_iff.mp (lt_of_lt_of_le hCountFaceLt hCount)
      rcases ih L IFace hCountFaceLe hIFace_interval hIFace_nonempty hdOrth
          hNoPrimalFace hNonnegOnIFace hStrictSomeIFace with
        ⟨d', hd'Orth, hd'Pos⟩
      rcases smallPerturbationFromPinnedFaceStrictSeparator
          (I := I) (c := c) (xF := xF) (d := d')
          hNonnegOnBox ⟨hxFI, hxFZero⟩ hd'Pos with
        ⟨ε, hεpos, hPos⟩
      -- The perturbed separator stays in the orthogonal complement because that space is a
      -- submodule closed under addition and scalar multiplication.
      refine ⟨c + ε • d', ?_, hPos⟩
      exact (orthogonalComplement N L).add_mem hcOrth
        ((orthogonalComplement N L).smul_mem ε hd'Orth)

/-- if the interval box misses the subspace, one still needs a direct
separator in the orthogonal complement. -/
private lemma intervalBoxNonnegativeSeparatorUpgrade
    {N : ℕ} (L : Submodule ℝ (Fin N → ℝ)) (I : Fin N → Set ℝ)
    (hI_interval : ∀ j, Set.OrdConnected (I j))
    (hI_nonempty : ∀ j, (I j).Nonempty)
    {c : Fin N → ℝ}
    (hcOrth : c ∈ orthogonalComplement N L)
    (hNoPrimal : ¬ ∃ z : Fin N → ℝ, z ∈ L ∧ ∀ j, z j ∈ I j)
    (hNonnegOnBox : ∀ z : Fin N → ℝ, (∀ j, z j ∈ I j) → 0 ≤ dotProduct c z)
    (hStrictSome : ∃ z : Fin N → ℝ, (∀ j, z j ∈ I j) ∧ 0 < dotProduct c z) :
    ∃ c' : Fin N → ℝ,
      c' ∈ orthogonalComplement N L ∧ ∀ z : Fin N → ℝ, (∀ j, z j ∈ I j) → 0 < dotProduct c' z := by
  exact
    intervalBoxNonnegativeSeparatorUpgradeAux
      (n := freeCoordCount I)
      L I (le_rfl : freeCoordCount I ≤ freeCoordCount I)
      hI_interval hI_nonempty hcOrth hNoPrimal hNonnegOnBox hStrictSome

/-- A nonempty box of real intervals disjoint from a submodule admits an orthogonal linear
functional strictly positive at every point of the box. -/
theorem Submodule.exists_pos_dotProduct_of_disjoint_pi
    {N : ℕ} (L : Submodule ℝ (Fin N → ℝ)) (I : Fin N → Set ℝ)
    (hI_interval : ∀ j, Set.OrdConnected (I j))
    (hI_nonempty : ∀ j, (I j).Nonempty)
    (hdisjoint : Disjoint (L : Set (Fin N → ℝ)) (Set.univ.pi I)) :
    ∃ b ∈ orthogonalComplement N L, ∀ z ∈ Set.univ.pi I, 0 < dotProduct b z := by
  have hNoPrimal : ¬ ∃ z : Fin N → ℝ, z ∈ L ∧ ∀ j, z j ∈ I j := by
    rintro ⟨z, hzL, hzI⟩
    exact Set.disjoint_left.mp hdisjoint hzL (Set.mem_univ_pi.mpr hzI)
  obtain ⟨b, hb, hnonneg, z, hz, hpos⟩ :=
    L.exists_nonneg_dotProduct_of_disjoint_intrinsicInterior (Set.univ.pi I)
      (Set.univ_pi_nonempty_iff.mpr hI_nonempty)
      (convex_pi fun {j} _ ↦ (hI_interval j).convex)
      (hdisjoint.mono_right intrinsicInterior_subset)
  obtain ⟨c, hc, hpos⟩ := intervalBoxNonnegativeSeparatorUpgrade
    (L := L) (I := I) (c := b) hI_interval hI_nonempty hb hNoPrimal
    (fun z hz ↦ hnonneg z (Set.mem_univ_pi.mpr hz)) ⟨z, Set.mem_univ_pi.mp hz, hpos⟩
  exact ⟨c, hc, fun z hz ↦ hpos z (Set.mem_univ_pi.mp hz)⟩
