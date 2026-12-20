/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.AffineSpace.Combination
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Data.Fintype.EquivFin
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
public import Mathlib.Analysis.Convex.Basic

/-!
# Affine subsets of real coordinate space

`IsAffineSet` expresses closure under two-point affine combinations in `ℝ^n`.
This condition characterizes carriers of affine subspaces. Every nonempty affine set
is a translate of a unique linear subspace, whose dimension gives the signed affine
dimension. The empty affine set has dimension `-1`.

The affine hull consists of all finite affine combinations of points of the set,
with coefficients summing to one. The module also shows that affine sets are convex
and that solution sets of real matrix equations are affine.
-/

public section

/-- A subset `M` of `Real^n` is affine if for all `x, y ∈ M` and all `r : Real`,
`(1 - r) • x + r • y` is in `M`. -/
@[expose] def IsAffineSet (n : Nat) (M : Set (Fin n -> Real)) : Prop :=
  ∀ x y : Fin n -> Real, x ∈ M -> y ∈ M -> ∀ r : Real, (1 - r) • x + r • y ∈ M

/-- Affine combinations of two points in an affine set are in the set, written as a line map. -/
lemma IsAffineSet.lineMap_mem {n : Nat} {M : Set (Fin n → Real)}
    (hM : IsAffineSet n M) {x y : Fin n → Real} (hx : x ∈ M) (hy : y ∈ M) (r : Real) :
    AffineMap.lineMap x y r ∈ M := by
  simpa [AffineMap.lineMap_apply_module] using hM x y hx hy r

/-- A three-point affine combination as a line map of two line maps. -/
lemma AffineMap.smul_sub_add_eq_lineMap_lineMap {n : Nat} (c : Real) (x y z : Fin n → Real) :
    c • (x - y) + z =
      AffineMap.lineMap (AffineMap.lineMap z x (2 * c))
        (AffineMap.lineMap z y (-2 * c)) (1 / 2 : Real) := by
  ext i
  simp [AffineMap.lineMap_apply_module, sub_eq_add_neg, smul_add, add_smul, smul_smul, add_assoc,
    add_left_comm, add_comm, mul_add, mul_comm, mul_left_comm]
  ring

/-- An affine set is closed under expressions of the form `c • (x - y) + z`. -/
lemma IsAffineSet.smul_sub_add_mem {n : Nat} {M : Set (Fin n → Real)}
    (hM : IsAffineSet n M) {x y z : Fin n → Real} (hx : x ∈ M) (hy : y ∈ M) (hz : z ∈ M)
    (c : Real) : c • (x - y) + z ∈ M := by
  have hx' : AffineMap.lineMap z x (2 * c) ∈ M :=
    IsAffineSet.lineMap_mem (n:=n) (M:=M) hM hz hx (2 * c)
  have hy' : AffineMap.lineMap z y (-2 * c) ∈ M :=
    IsAffineSet.lineMap_mem (n:=n) (M:=M) hM hz hy (-2 * c)
  have h := IsAffineSet.lineMap_mem (n:=n) (M:=M) hM hx' hy' (1 / 2 : Real)
  simpa [AffineMap.smul_sub_add_eq_lineMap_lineMap (n:=n) (c:=c) (x:=x) (y:=y) (z:=z)] using h

/-- An affine set is the carrier of some affine subspace. -/
theorem isAffineSet_iff_affineSubspace (n : Nat) (M : Set (Fin n -> Real)) :
    IsAffineSet n M ↔ ∃ s : AffineSubspace Real (Fin n -> Real), (s : Set (Fin n -> Real)) = M := by
  constructor
  · intro hM
    refine ⟨{ carrier := M, smul_vsub_vadd_mem' := ?_ }, rfl⟩
    intro c p₁ p₂ p₃ hp₁ hp₂ hp₃
    simpa [vsub_eq_sub, vadd_eq_add] using
      (IsAffineSet.smul_sub_add_mem (n:=n) (M:=M) hM hp₁ hp₂ hp₃ c)
  · rintro ⟨s, rfl⟩
    intro x y hx hy r
    have h := AffineMap.lineMap_mem (Q:=s) r hx hy
    simpa [AffineMap.lineMap_apply_module] using h

/-- Submodules are affine sets. -/
lemma isAffineSet_of_submodule (n : Nat) (S : Submodule Real (Fin n → Real)) :
    IsAffineSet n (S : Set (Fin n → Real)) := by
  intro x y hx hy r
  have hx' : x ∈ S := hx
  have hy' : y ∈ S := hy
  exact S.add_mem (S.smul_mem (1 - r) hx') (S.smul_mem r hy')

/-- An affine set containing the origin is closed under scalar multiplication. -/
lemma IsAffineSet.smul_mem_of_zero_mem {n : Nat} {M : Set (Fin n → Real)}
    (hM : IsAffineSet n M) (h0 : (0 : Fin n → Real) ∈ M) :
    ∀ x ∈ M, ∀ r : Real, r • x ∈ M := by
  intro x hx r
  have h := hM 0 x h0 hx r
  simpa using h

/-- An affine set containing the origin is closed under addition. -/
lemma IsAffineSet.add_mem_of_zero_mem {n : Nat} {M : Set (Fin n → Real)}
    (hM : IsAffineSet n M) (h0 : (0 : Fin n → Real) ∈ M) :
    ∀ x ∈ M, ∀ y ∈ M, x + y ∈ M := by
  intro x hx y hy
  have hmid : (1 - (1 / 2 : Real)) • x + (1 / 2 : Real) • y ∈ M :=
    hM x y hx hy (1 / 2 : Real)
  have hsmul : (2 : Real) • ((1 - (1 / 2 : Real)) • x + (1 / 2 : Real) • y) ∈ M :=
    IsAffineSet.smul_mem_of_zero_mem (n:=n) (M:=M) hM h0 _ hmid (2 : Real)
  have hmul_left : (2 : Real) * (1 - (2⁻¹ : Real)) = (1 : Real) := by
    norm_num
  have hmul : (2 : Real) * (2⁻¹ : Real) = (1 : Real) := by
    norm_num
  simpa [smul_add, smul_smul, hmul_left, hmul] using hsmul

/-- An affine set containing the origin is the carrier of a submodule. -/
lemma IsAffineSet.exists_submodule_of_zero_mem (n : Nat) (M : Set (Fin n → Real))
    (hM : IsAffineSet n M) (h0 : (0 : Fin n → Real) ∈ M) :
    ∃ S : Submodule Real (Fin n → Real), (S : Set (Fin n → Real)) = M := by
  refine ⟨{ carrier := M
          , zero_mem' := h0
          , add_mem' := ?_
          , smul_mem' := ?_ }, rfl⟩
  · intro x y hx hy
    exact IsAffineSet.add_mem_of_zero_mem (n:=n) (M:=M) hM h0 x hx y hy
  · intro r x hx
    exact IsAffineSet.smul_mem_of_zero_mem (n:=n) (M:=M) hM h0 x hx r

/-- The subspaces of `Real^n` are exactly the affine sets which contain the origin. -/
theorem isAffineSet_and_zero_mem_iff_exists_submodule (n : Nat) (M : Set (Fin n -> Real)) :
    (∃ S : Submodule Real (Fin n -> Real), (S : Set (Fin n -> Real)) = M) ↔
      IsAffineSet n M ∧ (0 : Fin n -> Real) ∈ M := by
  constructor
  · rintro ⟨S, rfl⟩
    refine ⟨isAffineSet_of_submodule n S, ?_⟩
    exact S.zero_mem
  · rintro ⟨hM, h0⟩
    exact IsAffineSet.exists_submodule_of_zero_mem n M hM h0

/-- For `M ⊆ Real^n` and `a ∈ Real^n`, the translate of `M` by `a` is the set
`M + a = {x + a | x ∈ M}`. -/
@[expose] def SetTranslate (n : Nat) (M : Set (Fin n -> Real)) (a : Fin n -> Real) :
    Set (Fin n -> Real) :=
  (fun x => x + a) '' M

/-- A point is in the translate by `a` exactly when it is `y + a` for some `y ∈ M`. -/
theorem mem_SetTranslate_iff (n : Nat) (M : Set (Fin n → Real)) (a x : Fin n → Real) :
    x ∈ SetTranslate n M a ↔ ∃ y ∈ M, x = y + a := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y, hy, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y, hy, rfl⟩

/-- Translation commutes with affine combinations. -/
lemma AffineMap.affineCombination_add_right {n : Nat} (x y a : Fin n → Real) (r : Real) :
    (1 - r) • (x + a) + r • (y + a) = ((1 - r) • x + r • y) + a := by
  ext i
  simp
  ring

/-- If `M ⊆ Real^n` is affine and `a ∈ Real^n`, then the translate `a + M`
is an affine set. -/
theorem isAffineSet_translate (n : Nat) (M : Set (Fin n -> Real)) (a : Fin n -> Real) :
    IsAffineSet n M → IsAffineSet n (SetTranslate n M a) := by
  intro hM x y hx hy r
  rcases hx with ⟨x', hx', rfl⟩
  rcases hy with ⟨y', hy', rfl⟩
  refine ⟨(1 - r) • x' + r • y', hM x' y' hx' hy' r, ?_⟩
  simpa [AffineMap.affineCombination_add_right] using
    (AffineMap.affineCombination_add_right (x:=x') (y:=y') (a:=a) (r:=r)).symm

/-- An affine set `M` is parallel to an affine set `L` if `M = L + a` for some `a`. -/
@[expose] def IsParallelAffineSet (n : Nat) (M L : Set (Fin n -> Real)) : Prop :=
  ∃ a : Fin n -> Real, M = SetTranslate n L a

/-- Translating by `-y` gives the set of differences with `y`. -/
lemma SetTranslate.eq_setOf_sub (n : Nat) (M : Set (Fin n → Real)) (y : Fin n → Real) :
    SetTranslate n M (-y) = {x | ∃ a ∈ M, x = a - y} := by
  ext x
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨a, ha, by simp [sub_eq_add_neg]⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨a, ha, by simp [sub_eq_add_neg]⟩

/-- Translating a submodule by one of its elements gives the same set. -/
lemma Submodule.setTranslate_eq_self (n : Nat) (L : Submodule Real (Fin n → Real))
    (v : Fin n → Real) (hv : v ∈ L) :
    SetTranslate n (L : Set (Fin n → Real)) v = (L : Set (Fin n → Real)) := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact L.add_mem hy hv
  · intro hx
    refine ⟨x - v, ?_, by simp⟩
    have : x + (-v) ∈ L := L.add_mem hx (L.neg_mem hv)
    simpa [sub_eq_add_neg] using this

/-- Parallel submodules to the same affine set are equal. -/
lemma parallel_submodule_unique (n : Nat) (M : Set (Fin n → Real))
    (L1 L2 : Submodule Real (Fin n → Real))
    (h1 : IsParallelAffineSet n M (L1 : Set (Fin n → Real)))
    (h2 : IsParallelAffineSet n M (L2 : Set (Fin n → Real))) :
    L1 = L2 := by
  rcases h1 with ⟨a1, hM1⟩
  rcases h2 with ⟨a2, hM2⟩
  have htrans : (L2 : Set (Fin n → Real)) =
      SetTranslate n (L1 : Set (Fin n → Real)) (a1 - a2) := by
    ext x
    constructor
    · intro hx
      have hxM : x + a2 ∈ M := by
        have : x + a2 ∈ SetTranslate n (L2 : Set (Fin n → Real)) a2 := ⟨x, hx, rfl⟩
        simpa [hM2] using this
      rcases (by simpa [hM1] using hxM) with ⟨y, hy, hxy⟩
      have hxy' : y + (a1 - a2) = x := by
        have h := congrArg (fun z => z - a2) hxy
        simpa [add_sub_assoc] using h
      exact ⟨y, hy, hxy'⟩
    · rintro ⟨y, hy, rfl⟩
      have hxM : y + a1 ∈ M := by
        have : y + a1 ∈ SetTranslate n (L1 : Set (Fin n → Real)) a1 := ⟨y, hy, rfl⟩
        simpa [hM1] using this
      have hxM' : (y + (a1 - a2)) + a2 ∈ M := by
        have h' : y + (a1 - a2) + a2 = y + a1 := by
          simp [add_assoc]
        simpa [h'] using hxM
      rcases (by simpa [hM2] using hxM') with ⟨z, hz, hzx⟩
      have hz' : z = y + a1 + -a2 := by
        have h := congrArg (fun t => t - a2) hzx
        simp [add_assoc] at h
        exact h
      simpa [sub_eq_add_neg, add_assoc, hz'] using hz
  have hmem : a1 - a2 ∈ L1 := by
    have hzero : (0 : Fin n → Real) ∈ (L2 : Set (Fin n → Real)) := L2.zero_mem
    have hzero' : (0 : Fin n → Real) ∈
        SetTranslate n (L1 : Set (Fin n → Real)) (a1 - a2) := by
      simpa [htrans] using hzero
    rcases hzero' with ⟨y, hy, hzero_eq⟩
    have hneg : a1 - a2 = -y := by
      have h := congrArg (fun z => z - y) hzero_eq
      simpa using h
    simpa [hneg] using (L1.neg_mem hy)
  have hset : (L2 : Set (Fin n → Real)) = (L1 : Set (Fin n → Real)) := by
    calc
      (L2 : Set (Fin n → Real)) =
          SetTranslate n (L1 : Set (Fin n → Real)) (a1 - a2) := htrans
      _ = (L1 : Set (Fin n → Real)) := by
          simpa using (Submodule.setTranslate_eq_self n L1 (a1 - a2) hmem)
  ext x
  change x ∈ (L1 : Set (Fin n → Real)) ↔ x ∈ (L2 : Set (Fin n → Real))
  simp [hset]

/-- Each non-empty affine set `M` is parallel to a unique subspace `L`;
this `L` is given by `L = M - M = {x - y | x ∈ M, y ∈ M}`. -/
theorem parallel_submodule_unique_of_affine (n : Nat) (M : Set (Fin n -> Real)) :
    IsAffineSet n M → Set.Nonempty M →
      ∃! L : Submodule Real (Fin n -> Real),
        IsParallelAffineSet n M (L : Set (Fin n -> Real)) ∧
          (L : Set (Fin n -> Real)) =
            {x | ∃ a ∈ M, ∃ b ∈ M, x = a - b} := by
  intro hM hne
  rcases hne with ⟨y, hy⟩
  have hMy_aff : IsAffineSet n (SetTranslate n M (-y)) :=
    isAffineSet_translate n M (-y) hM
  have hMy0 : (0 : Fin n → Real) ∈ SetTranslate n M (-y) := by
    exact ⟨y, hy, by simp⟩
  rcases (isAffineSet_and_zero_mem_iff_exists_submodule n (SetTranslate n M (-y))).2
      ⟨hMy_aff, hMy0⟩ with ⟨L, hL⟩
  have hparallel : IsParallelAffineSet n M (L : Set (Fin n → Real)) := by
    refine ⟨y, ?_⟩
    ext x
    constructor
    · intro hx
      have hx' : x - y ∈ L := by
        have : x - y ∈ SetTranslate n M (-y) := by
          refine ⟨x, hx, ?_⟩
          simp [sub_eq_add_neg]
        simpa [hL.symm] using this
      exact ⟨x - y, hx', by simp⟩
    · rintro ⟨z, hz, rfl⟩
      have hz' : z ∈ SetTranslate n M (-y) := by
        simpa [hL] using hz
      rcases hz' with ⟨a, ha, hza⟩
      have hzay : z + y = a := by
        have h := congrArg (fun t => t + y) hza
        have h' : a = z + y := by
          simpa [add_assoc] using h
        exact h'.symm
      simpa [hzay] using ha
  have hL_eq : (L : Set (Fin n → Real)) =
      {x | ∃ a ∈ M, ∃ b ∈ M, x = a - b} := by
    ext x
    constructor
    · intro hx
      have hx' : x ∈ SetTranslate n M (-y) := by
        simpa [hL] using hx
      rcases hx' with ⟨a, ha, hxa⟩
      refine ⟨a, ha, y, hy, ?_⟩
      simpa [sub_eq_add_neg] using hxa.symm
    · rintro ⟨a, ha, b, hb, rfl⟩
      have haL : a - y ∈ L := by
        have : a - y ∈ SetTranslate n M (-y) := by
          refine ⟨a, ha, ?_⟩
          simp [sub_eq_add_neg]
        simpa [hL.symm] using this
      have hbL : b - y ∈ L := by
        have : b - y ∈ SetTranslate n M (-y) := by
          refine ⟨b, hb, ?_⟩
          simp [sub_eq_add_neg]
        simpa [hL.symm] using this
      have hsub : (a - y) - (b - y) ∈ L := by
        have hbL' : -(b - y) ∈ L := L.neg_mem hbL
        exact L.add_mem haL hbL'
      have hcalc : (a - y) - (b - y) = a - b := by
        abel
      simpa [hcalc] using hsub
  refine ⟨L, ⟨hparallel, hL_eq⟩, ?_⟩
  intro L' hL'
  exact (parallel_submodule_unique n M L L' hparallel hL'.1).symm

/-- The dimension of a non-empty affine set is defined as the dimension of the
subspace parallel to it. (The dimension of `∅` is `-1` by convention.) -/
@[expose] noncomputable def affineSetDim (n : Nat) (M : Set (Fin n -> Real)) (hM : IsAffineSet n M) :
    Int :=
by
  classical
  by_cases hne : Set.Nonempty M
  · let L : Submodule Real (Fin n -> Real) :=
      Classical.choose (parallel_submodule_unique_of_affine n M hM hne).exists
    exact Int.ofNat (Module.finrank Real L)
  · exact -1

/-- The signed dimension of a nonempty affine set equals the rank of any parallel submodule. -/
theorem affineSetDim_eq_finrank_of_parallel (n : Nat) (M : Set (Fin n → Real))
    (hM : IsAffineSet n M) (hne : Set.Nonempty M) (L : Submodule Real (Fin n → Real))
    (hL : IsParallelAffineSet n M (L : Set (Fin n → Real))) :
    affineSetDim n M hM = Int.ofNat (Module.finrank Real L) := by
  have hchosen :
      Classical.choose (parallel_submodule_unique_of_affine n M hM hne).exists = L :=
    parallel_submodule_unique n M _ L
      (Classical.choose_spec (parallel_submodule_unique_of_affine n M hM hne).exists).1 hL
  simpa [affineSetDim, hne] using
    congrArg (fun S : Submodule Real (Fin n → Real) => Int.ofNat (Module.finrank Real S)) hchosen

/-- The signed dimension of an empty affine set is `-1`. -/
theorem affineSetDim_eq_neg_one_of_empty (n : Nat) (M : Set (Fin n → Real))
    (hM : IsAffineSet n M) (hne : ¬ Set.Nonempty M) :
    affineSetDim n M hM = -1 := by
  simp [affineSetDim, hne]

/-- An affine set of dimension `0` is called a point. -/
@[expose] def ReasLib.IsAffinePoint (n : Nat) (M : Set (Fin n -> Real)) : Prop :=
  ∃ hM : IsAffineSet n M, affineSetDim n M hM = 0

/-- An affine set of dimension `1` is called a line. -/
@[expose] def IsLine (n : Nat) (M : Set (Fin n -> Real)) : Prop :=
  ∃ hM : IsAffineSet n M, affineSetDim n M hM = 1

/-- A line is nonempty. -/
lemma nonempty_of_isLine {n : Nat} {L : Set (Fin n → Real)} (hL : IsLine n L) :
    Set.Nonempty L := by
  rcases hL with ⟨hAff, hdim⟩
  by_contra hne
  have hbad := hdim.symm.trans (affineSetDim_eq_neg_one_of_empty n L hAff hne)
  exact (by decide : (1 : Int) ≠ -1) hbad

/-- A translate of the span of a nonzero vector is a line. -/
lemma isLine_of_translate_span_singleton {n : Nat} {y : Fin n → Real} (hy : y ≠ 0)
    (x0 : Fin n → Real) :
    IsLine n (SetTranslate n (Submodule.span Real {y} : Set (Fin n → Real)) x0) := by
  let S := Submodule.span Real {y}
  let M := SetTranslate n (S : Set (Fin n → Real)) x0
  have hM : IsAffineSet n M := isAffineSet_translate n _ x0 (isAffineSet_of_submodule n S)
  have hne : M.Nonempty := ⟨x0, 0, S.zero_mem, zero_add x0⟩
  refine ⟨hM, ?_⟩
  rw [affineSetDim_eq_finrank_of_parallel n M hM hne S ⟨x0, rfl⟩]
  rw [show Module.finrank Real S = 1 from finrank_span_singleton hy]
  rfl

/-- A set is a line if and only if it is a translate of the span of a nonzero vector. -/
theorem isLine_iff_exists_translate_span_singleton {n : Nat} {L : Set (Fin n → Real)} :
    IsLine n L ↔
      ∃ x₀ y : Fin n → ℝ, y ≠ 0 ∧
        L = SetTranslate n (Submodule.span ℝ {y} : Set (Fin n → ℝ)) x₀ := by
  constructor
  · intro hL
    have hne := nonempty_of_isLine hL
    rcases hL with ⟨hAff, hdim⟩
    obtain ⟨S, hparallel, _⟩ := parallel_submodule_unique_of_affine n L hAff hne
    have hfin : Module.finrank ℝ S = 1 := by
      rw [affineSetDim_eq_finrank_of_parallel n L hAff hne S hparallel.1] at hdim
      exact Int.ofNat.inj hdim
    have hS : S ≠ ⊥ := by
      intro hbot
      exact Nat.one_ne_zero (hfin.symm.trans ((Submodule.finrank_eq_zero (S := S)).2 hbot))
    obtain ⟨y, hyS, hy⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hS
    obtain ⟨x₀, hx₀⟩ := hparallel.1
    rw [eq_span_singleton_of_mem_of_finrank_eq_one hfin hyS hy] at hx₀
    exact ⟨x₀, y, hy, hx₀⟩
  · rintro ⟨x₀, y, hy, rfl⟩
    exact isLine_of_translate_span_singleton hy x₀

/-- An affine set of dimension `2` is called a plane. -/
@[expose] def ReasLib.IsAffinePlane (n : Nat) (M : Set (Fin n -> Real)) : Prop :=
  ∃ hM : IsAffineSet n M, affineSetDim n M hM = 2

/-- The affine hull of `S` is the smallest affine set containing `S`, obtained as the
carrier of its affine span. -/
@[expose] def affineHull (n : Nat) (S : Set (Fin n → Real)) : Set (Fin n → Real) :=
  (affineSpan Real S : Set (Fin n → Real))

/-- The affine hull is contained in any affine set that contains `S`. -/
lemma affineHull_subset_of_affineSet {n : Nat} {S M : Set (Fin n → Real)}
    (hM : IsAffineSet n M) (hS : S ⊆ M) : affineHull n S ⊆ M := by
  rcases (isAffineSet_iff_affineSubspace n M).1 hM with ⟨s, rfl⟩
  change (affineSpan Real S : Set (Fin n → Real)) ⊆ (s : Set (Fin n → Real))
  exact (affineSpan_le (s:=S) (Q:=s)).2 hS

/-- The affine hull of a set is itself affine. -/
lemma isAffineSet_affineHull (n : Nat) (S : Set (Fin n → Real)) :
    IsAffineSet n (affineHull n S) := by
  refine (isAffineSet_iff_affineSubspace n (affineHull n S)).2 ?_
  refine ⟨affineSpan Real S, ?_⟩
  rfl

/-- The affine hull is an affine set containing `S`. -/
lemma affineHull_mem_affineSupersets (n : Nat) (S : Set (Fin n → Real)) :
    affineHull n S ∈ {M : Set (Fin n → Real) | IsAffineSet n M ∧ S ⊆ M} := by
  refine ⟨isAffineSet_affineHull n S, ?_⟩
  simpa [affineHull] using (subset_affineSpan (k:=Real) (s:=S))

/-- The affine hull is the intersection of all affine sets containing `S`. -/
theorem affineHull_eq_sInter_affineSets (n : Nat) (S : Set (Fin n → Real)) :
    affineHull n S =
      ⋂₀ {M : Set (Fin n → Real) | IsAffineSet n M ∧ S ⊆ M} := by
  refine le_antisymm ?_ ?_
  · refine Set.subset_sInter ?_
    intro M hM
    rcases hM with ⟨hMaff, hSM⟩
    exact affineHull_subset_of_affineSet (n:=n) (S:=S) hMaff hSM
  · refine Set.sInter_subset_of_mem ?_
    exact affineHull_mem_affineSupersets (n:=n) (S:=S)

/-- On `Fin m`, an affine combination with total weight `1` is just the sum of smuls. -/
lemma affineCombination_eq_linear_combination_univ {n m : Nat}
    (xs : Fin m → Fin n → Real) (w : Fin m → Real)
    (hw : Finset.sum Finset.univ (fun i => w i) = 1) :
    (Finset.univ : Finset (Fin m)).affineCombination Real xs w =
      Finset.sum Finset.univ (fun i => w i • xs i) := by
  exact Finset.affineCombination_eq_linear_combination (s := Finset.univ) (p := xs) (w := w) hw

/-- If all points of a family lie in `S`, then the affine span of its range is contained in
the affine span of `S`. -/
lemma affineSpan_range_le_of_mem {n m : Nat} {S : Set (Fin n → Real)}
    (xs : Fin m → Fin n → Real) (hxs : ∀ i, xs i ∈ S) :
    affineSpan Real (Set.range xs) ≤ affineSpan Real S := by
  refine affineSpan_mono (k:=Real) (V:=Fin n → Real) (P:=Fin n → Real) ?_
  intro x hx
  rcases hx with ⟨i, rfl⟩
  exact hxs i

/-- Reindex a finset affine combination into a `Fin m`-indexed one. -/
lemma Finset.exists_fin_family_of_affineCombination {n : Nat} {S : Set (Fin n → Real)}
    {v : Fin n → Real} (fs : Finset {x // x ∈ S}) (w : {x // x ∈ S} → Real)
    (hw : ∑ i ∈ fs, w i = 1)
    (hv : v = fs.affineCombination Real (fun x : {x // x ∈ S} => (x : Fin n → Real)) w) :
    ∃ m : Nat, ∃ xs : Fin m → Fin n → Real, ∃ coeffs : Fin m → Real,
      (∀ i, xs i ∈ S) ∧
      Finset.sum Finset.univ (fun i => coeffs i) = 1 ∧
      Finset.sum Finset.univ (fun i => coeffs i • xs i) = v := by
  classical
  let m : Nat := Fintype.card fs
  let e : Fin m ≃ fs := (Fintype.equivFin fs).symm
  let xs : Fin m → Fin n → Real := fun i => (e i).1.1
  let coeffs : Fin m → Real := fun i => w (e i).1
  refine ⟨m, xs, coeffs, ?_, ?_, ?_⟩
  · intro i
    exact (e i).1.property
  · have hsum_type : (∑ i : Fin m, coeffs i) = ∑ x : fs, w x := by
      simpa [coeffs] using (Equiv.sum_comp e (fun x : fs => w x))
    have hsum_fs : (∑ x : fs, w x) = ∑ i ∈ fs, w i := by
      simpa [Finset.univ_eq_attach] using (Finset.sum_attach (s:=fs) (f:=w))
    have hsum : (∑ i : Fin m, coeffs i) = (1 : Real) := by
      calc
        (∑ i : Fin m, coeffs i) = ∑ x : fs, w x := hsum_type
        _ = ∑ i ∈ fs, w i := hsum_fs
        _ = 1 := hw
    simpa using hsum
  · have hsum_type :
        (∑ i : Fin m, coeffs i • xs i) = ∑ x : fs, w x • (x : Fin n → Real) := by
      simpa [coeffs, xs] using
        (Equiv.sum_comp e (fun x : fs => w x • (x : Fin n → Real)))
    have hsum_fs :
        (∑ x : fs, w x • (x : Fin n → Real)) = ∑ i ∈ fs, w i • (i : Fin n → Real) := by
      simpa [Finset.univ_eq_attach] using
        (Finset.sum_attach (s:=fs) (f:=fun x => w x • (x : Fin n → Real)))
    have hv' : v = ∑ i ∈ fs, w i • (i : Fin n → Real) := by
      have hlin :
          fs.affineCombination Real (fun x : {x // x ∈ S} => (x : Fin n → Real)) w =
            ∑ i ∈ fs, w i • (i : Fin n → Real) := by
        simpa using
          (Finset.affineCombination_eq_linear_combination (s:=fs)
            (p:=fun x : {x // x ∈ S} => (x : Fin n → Real)) (w:=w) hw)
      calc
        v = fs.affineCombination Real (fun x : {x // x ∈ S} => (x : Fin n → Real)) w := hv
        _ = ∑ i ∈ fs, w i • (i : Fin n → Real) := hlin
    have hsum : (∑ i : Fin m, coeffs i • xs i) = v := by
      calc
        (∑ i : Fin m, coeffs i • xs i) = ∑ x : fs, w x • (x : Fin n → Real) := hsum_type
        _ = ∑ i ∈ fs, w i • (i : Fin n → Real) := hsum_fs
        _ = v := hv'.symm
    simpa using hsum

/-- `aff S` consists of all vectors of the form
`λ₁ x₁ + ⋯ + λₘ xₘ` with `xᵢ ∈ S` and `λ₁ + ⋯ + λₘ = 1`. -/
theorem mem_affineHull_iff_exists_fin_affineCombination (n : Nat) (S : Set (Fin n → Real))
    (v : Fin n → Real) :
    v ∈ affineHull n S ↔
      ∃ m : Nat, ∃ xs : Fin m → Fin n → Real, ∃ coeffs : Fin m → Real,
        (∀ i, xs i ∈ S) ∧
        Finset.sum Finset.univ (fun i => coeffs i) = 1 ∧
        Finset.sum Finset.univ (fun i => coeffs i • xs i) = v := by
  classical
  constructor
  · intro hv
    let p : {x // x ∈ S} → Fin n → Real := fun x => x
    have hS : S = Set.range p := by
      ext x
      constructor
      · intro hx
        exact ⟨⟨x, hx⟩, rfl⟩
      · rintro ⟨x', rfl⟩
        exact x'.property
    have hv' : v ∈ affineSpan Real (Set.range p) := by
      simpa [affineHull, hS] using hv
    obtain ⟨fs, w, hw, hvcomb⟩ :=
      (eq_affineCombination_of_mem_affineSpan (k:=Real) (p1:=v) (p:=p) hv')
    simpa [p] using
      (Finset.exists_fin_family_of_affineCombination (n:=n) (S:=S) (v:=v) fs w hw hvcomb)
  · rintro ⟨m, xs, coeffs, hxs, hsum, hcomb⟩
    have hsum' : ∑ i ∈ (Finset.univ : Finset (Fin m)), coeffs i = (1 : Real) := by
      simpa using hsum
    have hcomb' :
        (Finset.univ : Finset (Fin m)).affineCombination Real xs coeffs = v := by
      have hlin :=
        affineCombination_eq_linear_combination_univ (n:=n) (xs:=xs) (w:=coeffs) hsum
      calc
        (Finset.univ : Finset (Fin m)).affineCombination Real xs coeffs =
            Finset.sum Finset.univ (fun i => coeffs i • xs i) := hlin
        _ = v := by simpa using hcomb
    have hv_range : v ∈ affineSpan Real (Set.range xs) := by
      have hmem :=
        affineCombination_mem_affineSpan (k:=Real) (s:=Finset.univ) (w:=coeffs) hsum' xs
      simpa [hcomb'] using hmem
    have hvS : v ∈ affineSpan Real S :=
      (affineSpan_range_le_of_mem (n:=n) (S:=S) xs hxs) hv_range
    simpa [affineHull] using hvS

/-- A fiber of a matrix `mulVec` map is an affine set. -/
lemma isAffineSet_mulVec_eq (m n : Nat) (b : Fin m → Real)
    (B : Matrix (Fin m) (Fin n) Real) :
    IsAffineSet n {x : Fin n → Real | B.mulVec x = b} := by
  intro x y hx hy r
  have hx' : B.mulVec x = b := by
    simpa using hx
  have hy' : B.mulVec y = b := by
    simpa using hy
  calc
    B.mulVec ((1 - r) • x + r • y)
        = B.mulVec ((1 - r) • x) + B.mulVec (r • y) := by
            simp [Matrix.mulVec_add]
    _ = (1 - r) • B.mulVec x + r • B.mulVec y := by
            simp [Matrix.mulVec_smul]
    _ = (1 - r) • b + r • b := by simp [hx', hy']
    _ = b := by
      calc
        (1 - r) • b + r • b = ((1 - r) + r) • b := by
          simpa using (add_smul (1 - r) r b).symm
        _ = (1 : Real) • b := by
          simp
        _ = b := by simp

/-- A translate of a submodule is a fiber of a linear map with that kernel. -/
lemma translate_eq_linear_fiber {n m : Nat}
    (L : Submodule Real (Fin n → Real)) (a : Fin n → Real)
    (f : (Fin n → Real) →ₗ[Real] (Fin m → Real)) (hker : LinearMap.ker f = L) :
    SetTranslate n (L : Set (Fin n → Real)) a = {x : Fin n → Real | f x = f a} := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    have hy0 : f y = 0 := by
      have : y ∈ LinearMap.ker f := by simpa [hker] using hy
      simpa [LinearMap.mem_ker] using this
    calc
      f (y + a) = f y + f a := by
        exact f.map_add y a
      _ = f a := by simp [hy0]
  · intro hx
    have hx' : f x = f a := by
      simpa using hx
    have hx0 : f (x - a) = 0 := by
      calc
        f (x - a) = f (x + (-a)) := by simp [sub_eq_add_neg]
        _ = f x + f (-a) := by
          exact f.map_add x (-a)
        _ = f x - f a := by simp [sub_eq_add_neg]
        _ = 0 := by
          calc
            f x - f a = f a - f a := by simp [hx']
            _ = 0 := by simp
    have hxker : x - a ∈ LinearMap.ker f := by
      simpa [LinearMap.mem_ker] using hx0
    have hxL : x - a ∈ L := by
      simpa [hker] using hxker
    refine ⟨x - a, hxL, ?_⟩
    exact sub_add_cancel x a

/-- Any submodule is the kernel of a linear map to `Fin m → Real`. -/
lemma exists_linearMap_with_ker (n : Nat) (L : Submodule Real (Fin n → Real)) :
    ∃ m : Nat, ∃ f : (Fin n → Real) →ₗ[Real] (Fin m → Real), LinearMap.ker f = L := by
  classical
  let Q := (Fin n → Real) ⧸ L
  let m : Nat := Module.finrank Real Q
  let b := Module.finBasis Real Q
  let e : Q ≃ₗ[Real] (Fin m → Real) := b.equivFun
  refine ⟨m, e.toLinearMap.comp (Submodule.mkQ L), ?_⟩
  rw [LinearMap.ker_comp_of_ker_eq_bot _ e.ker, Submodule.ker_mkQ]

/-- The matrix of a linear map acts by `mulVec` in the standard basis. -/
lemma linearMap_toMatrix_mulVec {m n : Nat}
    (f : (Fin n → Real) →ₗ[Real] (Fin m → Real)) :
    ∀ x,
      (LinearMap.toMatrix (Pi.basisFun Real (Fin n)) (Pi.basisFun Real (Fin m)) f).mulVec x =
        f x := by
  exact LinearMap.toMatrix'_mulVec f

/-- Every affine subset of `ℝ^n` (including `∅` and `ℝ^n` itself) is convex. -/
theorem IsAffineSet.convex (n : Nat) (M : Set (Fin n → Real)) (hM : IsAffineSet n M) :
    Convex Real M := by
  rcases (isAffineSet_iff_affineSubspace n M).1 hM with ⟨s, rfl⟩
  simpa using (s.convex : Convex Real (s : Set (Fin n → Real)))

/-- An affine set has dimension `-1` if and only if it is empty. -/
lemma affineSetDim_eq_neg_one_iff_empty (n : Nat) (M : Set (Fin n → Real))
    (hM : IsAffineSet n M) :
    affineSetDim n M hM = -1 ↔ M = ∅ := by
  refine ⟨?_, fun h => affineSetDim_eq_neg_one_of_empty n M hM (by simp [h])⟩
  intro hdim
  by_contra hMne
  have hne : Set.Nonempty M := Set.nonempty_iff_ne_empty.mpr hMne
  obtain ⟨L, hL, _⟩ := parallel_submodule_unique_of_affine n M hM hne
  have hrank := affineSetDim_eq_finrank_of_parallel n M hM hne L hL.1
  rw [hdim] at hrank
  exact Int.noConfusion hrank

namespace ReasLib

/-- A nonempty affine set is a translate of a submodule. -/
lemma affineSet_exists_translate_submodule (n : Nat) (C : Set (Fin n → Real))
    (hC : IsAffineSet n C) (hne : Set.Nonempty C) :
    ∃ (L : Submodule Real (Fin n → Real)) (x0 : Fin n → Real),
      C = SetTranslate n (L : Set (Fin n → Real)) x0 := by
  classical
  rcases (parallel_submodule_unique_of_affine n C hC hne).exists with ⟨L, hL⟩
  rcases hL.1 with ⟨x0, hx0⟩
  exact ⟨L, x0, hx0⟩

end ReasLib

end
