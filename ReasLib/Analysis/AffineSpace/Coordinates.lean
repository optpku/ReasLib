/-
Project repository: https://github.com/optpku/ReasLib
-/

module

/-
Copyright (c) 2026 Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Pengfei Hao, Zaiwen Wen
-/

public import ReasLib.Analysis.AffineSpace.Basic
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.LinearAlgebra.AffineSpace.Independent
public import Mathlib.LinearAlgebra.AffineSpace.Pointwise
import ReasLib.LinearAlgebra.AffineIndependent
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.Topology.Algebra.ContinuousAffineMap
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Tactic.Abel

/-!
# Affine coordinates and affine independence

A finite family of points in a real coordinate space is affinely independent
exactly when the difference vectors from its first point are linearly
independent. Every point in the affine hull has coefficients summing to one,
and these coefficients are unique exactly when the family is affinely
independent. A basis of a linear subspace gives an affinely independent
spanning family for any translate of that subspace.

The module also represents nonempty affine sets as graphs of affine maps in
complementary subspace coordinates. It defines a Tucker representation, in
which a permutation of the ambient coordinates puts the set in graph form.

## References

* R. Tyrrell Rockafellar, *Convex Analysis*, Section 1.
-/

open scoped BigOperators Pointwise

public section

namespace ReasLib

/-- A family of `m + 1` points is affinely independent in the signed-dimension sense
when its affine hull has dimension `m`. -/
@[expose] def IsAffinelyIndependent (m n : Nat) (b : Fin (m + 1) → Fin n → Real) : Prop :=
  let S : Set (Fin n → Real) := Set.range b
  let hS : IsAffineSet n (affineHull n S) :=
    (isAffineSet_iff_affineSubspace n (affineHull n S)).2 ⟨affineSpan Real S, rfl⟩
  affineSetDim n (affineHull n S) hS = (m : Int)

/-- A family of `m + 1` points has affine hull of signed dimension `m` exactly when it
is affinely independent. -/
theorem isAffinelyIndependent_iff_affineIndependent (m n : Nat)
    (b : Fin (m + 1) → Fin n → Real) :
    IsAffinelyIndependent m n b ↔ AffineIndependent Real b := by
  let A := affineSpan Real (Set.range b)
  have hb0 : b 0 ∈ A := subset_affineSpan Real (Set.range b) ⟨0, rfl⟩
  have hne : (affineHull n (Set.range b)).Nonempty := ⟨b 0, hb0⟩
  have hparallel : IsParallelAffineSet n (affineHull n (Set.range b)) A.direction := by
    refine ⟨b 0, ?_⟩
    ext x
    change x ∈ A ↔ x ∈ SetTranslate n (A.direction : Set (Fin n → Real)) (b 0)
    rw [mem_SetTranslate_iff]
    constructor
    · intro hx
      exact ⟨x - b 0, AffineSubspace.vsub_mem_direction hx hb0, by simp⟩
    · rintro ⟨y, hy, rfl⟩
      exact AffineSubspace.vadd_mem_of_mem_direction hy hb0
  unfold IsAffinelyIndependent
  dsimp only
  rw [affineSetDim_eq_finrank_of_parallel n _ _ hne A.direction hparallel]
  change Int.ofNat (Module.finrank Real (affineSpan Real (Set.range b)).direction) =
    (m : Int) ↔ AffineIndependent Real b
  rw [direction_affineSpan, affineIndependent_iff_finrank_vectorSpan_eq Real b
    (n := m) (by simp)]
  exact ⟨Int.ofNat.inj, congrArg Int.ofNat⟩

/-- Translating a set equals pointwise `vadd` in this commutative setting. -/
lemma SetTranslate.eq_vadd (n : Nat) (S : Set (Fin n → Real)) (a : Fin n → Real) :
    SetTranslate n S a = a +ᵥ S := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨y, hy, ?_⟩
    simp [vadd_eq_add, add_comm]
  · rintro ⟨y, hy, rfl⟩
    refine ⟨y, hy, ?_⟩
    simp [vadd_eq_add, add_comm]

/-- Translating the difference set by `b0` recovers the original points. -/
lemma setTranslate_zero_union_range_sub (m n : Nat) (b0 : Fin n → Real) (b : Fin m → Fin n → Real) :
    SetTranslate n ({0} ∪ Set.range (fun i : Fin m => b i - b0)) b0 =
      ({b0} ∪ Set.range b) := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    rcases hy with hy | hy
    · left
      simpa using hy
    · right
      rcases hy with ⟨i, rfl⟩
      refine ⟨i, ?_⟩
      simp
  · intro hx
    rcases hx with hx | hx
    · have hx' : x = b0 := by
        simpa using hx
      subst hx'
      refine ⟨0, ?_, ?_⟩
      · left; simp
      · simp
    · rcases hx with ⟨i, rfl⟩
      refine ⟨b i - b0, ?_, ?_⟩
      · right; exact ⟨i, rfl⟩
      · simp

/-- Affine hull commutes with translation. -/
lemma affineHull_setTranslate (n : Nat) (S : Set (Fin n → Real)) (a : Fin n → Real) :
    affineHull n (SetTranslate n S a) = SetTranslate n (affineHull n S) a := by
  have h :=
    congrArg (fun (s : AffineSubspace Real (Fin n → Real)) => (s : Set (Fin n → Real)))
      (AffineSubspace.pointwise_vadd_span (v:=a) (s:=S) (k:=Real)
        (P:=Fin n → Real))
  simpa [affineHull, SetTranslate.eq_vadd] using h.symm

/-- Affine independence of `b0, b1, ..., bm` is equivalent to linear independence
of the difference vectors. -/
lemma isAffinelyIndependent_finCases_iff (m n : Nat)
    (b0 : Fin n → Real) (b : Fin m → Fin n → Real) :
    IsAffinelyIndependent m n (Fin.cases b0 (fun i => b i)) ↔
      LinearIndependent Real (fun i : Fin m => b i - b0) := by
  rw [isAffinelyIndependent_iff_affineIndependent]
  simpa only [Fin.cases_zero, Fin.cases_succ] using
    (affineIndependent_iff_linearIndependent_tail_sub (k := Real)
      (Fin.cases b0 (fun i => b i)))

/-- Let `L` be the affine hull of zero and the differences `b i - b0`. The affine hull
of `b0` and the points `b i` is the translate of `L` by `b0`. These points are affinely
independent exactly when the difference vectors are linearly independent. -/
theorem affineHull_translate_and_independence
    (m n : Nat) (b0 : Fin n → Real) (b : Fin m → Fin n → Real) :
    let S : Set (Fin n → Real) := {b0} ∪ Set.range b
    let L : Set (Fin n → Real) :=
      affineHull n ({0} ∪ Set.range (fun i : Fin m => b i - b0))
    affineHull n S = SetTranslate n L b0 ∧
      (IsAffinelyIndependent m n (Fin.cases b0 (fun i => b i)) ↔
        LinearIndependent Real (fun i : Fin m => b i - b0)) := by
  classical
  dsimp
  refine ⟨?_, ?_⟩
  · have hS :
        SetTranslate n ({0} ∪ Set.range (fun i : Fin m => b i - b0)) b0 =
          insert b0 (Set.range b) := by
      simpa using
        (setTranslate_zero_union_range_sub (m:=m) (n:=n) (b0:=b0) (b:=b))
    rw [← hS]
    simpa using
      (affineHull_setTranslate (n:=n)
        (S:= {0} ∪ Set.range (fun i : Fin m => b i - b0)) (a:=b0))
  · simpa using
      (isAffinelyIndependent_finCases_iff (m:=m) (n:=n) (b0:=b0) (b:=b))

/-- Membership in an affine hull of a finite family yields full-index coefficients. -/
lemma exists_affineCoeffs_of_mem_affineHull_range {m n : Nat}
    {b : Fin (m + 1) → Fin n → Real} {x : Fin n → Real}
    (hx : x ∈ affineHull n (Set.range b)) :
    ∃ coeffs : Fin (m + 1) → Real,
      Finset.sum Finset.univ (fun i => coeffs i) = 1 ∧
      Finset.sum Finset.univ (fun i => coeffs i • b i) = x := by
  obtain ⟨coeffs, hsum, hcomb⟩ :=
    eq_affineCombination_of_mem_affineSpan_of_fintype
      (k := Real) (p := b) (show x ∈ affineSpan Real (Set.range b) from hx)
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hsum] at hcomb
  exact ⟨coeffs, hsum, hcomb.symm⟩

/-- Affine independence is equivalent to uniqueness of full-index coefficients. -/
lemma affineIndependent_iff_unique_affineCoeffs (m n : Nat) (b : Fin (m + 1) → Fin n → Real) :
    AffineIndependent Real b ↔
      ∀ coeffs₁ coeffs₂ : Fin (m + 1) → Real,
        Finset.sum Finset.univ (fun i => coeffs₁ i) = 1 →
        Finset.sum Finset.univ (fun i => coeffs₂ i) = 1 →
        Finset.sum Finset.univ (fun i => coeffs₁ i • b i) =
          Finset.sum Finset.univ (fun i => coeffs₂ i • b i) →
        coeffs₁ = coeffs₂ := by
  classical
  constructor
  · intro h coeffs₁ coeffs₂ hsum₁ hsum₂ hcomb
    have h' :=
      (affineIndependent_iff_eq_of_fintype_affineCombination_eq (k:=Real) (p:=b)).1 h
    have hcomb' :
        (Finset.univ : Finset (Fin (m + 1))).affineCombination Real b coeffs₁ =
          (Finset.univ : Finset (Fin (m + 1))).affineCombination Real b coeffs₂ := by
      have hlin₁ :=
        affineCombination_eq_linear_combination_univ (n:=n) (xs:=b) (w:=coeffs₁) hsum₁
      have hlin₂ :=
        affineCombination_eq_linear_combination_univ (n:=n) (xs:=b) (w:=coeffs₂) hsum₂
      calc
        (Finset.univ : Finset (Fin (m + 1))).affineCombination Real b coeffs₁
            = Finset.sum Finset.univ (fun i => coeffs₁ i • b i) := hlin₁
        _ = Finset.sum Finset.univ (fun i => coeffs₂ i • b i) := hcomb
        _ = (Finset.univ : Finset (Fin (m + 1))).affineCombination Real b coeffs₂ := by
            symm; exact hlin₂
    exact h' coeffs₁ coeffs₂ (by simpa using hsum₁) (by simpa using hsum₂) hcomb'
  · intro h
    refine (affineIndependent_iff_eq_of_fintype_affineCombination_eq (k:=Real) (p:=b)).2 ?_
    intro coeffs₁ coeffs₂ hsum₁ hsum₂ hcomb
    have hcomb' :
        Finset.sum Finset.univ (fun i => coeffs₁ i • b i) =
          Finset.sum Finset.univ (fun i => coeffs₂ i • b i) := by
      have hlin₁ :=
        affineCombination_eq_linear_combination_univ (n:=n) (xs:=b) (w:=coeffs₁) hsum₁
      have hlin₂ :=
        affineCombination_eq_linear_combination_univ (n:=n) (xs:=b) (w:=coeffs₂) hsum₂
      calc
        Finset.sum Finset.univ (fun i => coeffs₁ i • b i)
            = (Finset.univ : Finset (Fin (m + 1))).affineCombination Real b coeffs₁ := by
                symm; exact hlin₁
        _ = (Finset.univ : Finset (Fin (m + 1))).affineCombination Real b coeffs₂ := hcomb
        _ = Finset.sum Finset.univ (fun i => coeffs₂ i • b i) := hlin₂
    exact h coeffs₁ coeffs₂ (by simpa using hsum₁) (by simpa using hsum₂) hcomb'

/-- Every point in the affine hull of a finite family is a weighted sum of the points
with coefficients summing to one. The coefficients are unique at every point of the
hull exactly when the family is affinely independent. -/
theorem affineHull_affineCoeffs_characterization
    (m n : Nat) (b : Fin (m + 1) → Fin n → Real) :
    let M : Set (Fin n → Real) := affineHull n (Set.range b)
    (∀ x ∈ M, ∃ coeffs : Fin (m + 1) → Real,
        Finset.sum Finset.univ (fun i => coeffs i) = 1 ∧
        Finset.sum Finset.univ (fun i => coeffs i • b i) = x) ∧
      (IsAffinelyIndependent m n b ↔
        ∀ x ∈ M, ∀ coeffs₁ coeffs₂ : Fin (m + 1) → Real,
          Finset.sum Finset.univ (fun i => coeffs₁ i) = 1 →
          Finset.sum Finset.univ (fun i => coeffs₂ i) = 1 →
          Finset.sum Finset.univ (fun i => coeffs₁ i • b i) = x →
          Finset.sum Finset.univ (fun i => coeffs₂ i • b i) = x →
          coeffs₁ = coeffs₂) := by
  classical
  dsimp
  refine ⟨?_, ?_⟩
  · intro x hx
    simpa using
      (exists_affineCoeffs_of_mem_affineHull_range (m:=m) (n:=n) (b:=b) hx)
  · constructor
    · intro h x hx coeffs₁ coeffs₂ hsum₁ hsum₂ hcomb₁ hcomb₂
      have h_aff : AffineIndependent Real b :=
        (isAffinelyIndependent_iff_affineIndependent m n b).1 h
      have huniq :=
        (affineIndependent_iff_unique_affineCoeffs (m:=m) (n:=n) (b:=b)).1 h_aff
      have hcomb :
          Finset.sum Finset.univ (fun i => coeffs₁ i • b i) =
            Finset.sum Finset.univ (fun i => coeffs₂ i • b i) := by
        calc
          Finset.sum Finset.univ (fun i => coeffs₁ i • b i) = x := hcomb₁
          _ = Finset.sum Finset.univ (fun i => coeffs₂ i • b i) := hcomb₂.symm
      exact huniq coeffs₁ coeffs₂ hsum₁ hsum₂ hcomb
    · intro h
      apply (isAffinelyIndependent_iff_affineIndependent m n b).2
      refine (affineIndependent_iff_unique_affineCoeffs (m:=m) (n:=n) (b:=b)).2 ?_
      intro coeffs₁ coeffs₂ hsum₁ hsum₂ hcomb
      let x : Fin n → Real := Finset.sum Finset.univ (fun i => coeffs₁ i • b i)
      have hx : x ∈ affineHull n (Set.range b) := by
        have hsum₁' :
            ∑ i ∈ (Finset.univ : Finset (Fin (m + 1))), coeffs₁ i = (1 : Real) := by
          simpa using hsum₁
        have hcomb₁ :
            (Finset.univ : Finset (Fin (m + 1))).affineCombination Real b coeffs₁ = x := by
          have hlin :=
            affineCombination_eq_linear_combination_univ (n:=n) (xs:=b) (w:=coeffs₁) hsum₁
          simpa [x] using hlin
        have hx' : x ∈ affineSpan Real (Set.range b) := by
          have hmem :=
            affineCombination_mem_affineSpan (k:=Real) (s:=Finset.univ) (w:=coeffs₁) hsum₁' b
          simpa [hcomb₁] using hmem
        simpa [affineHull] using hx'
      have hx1 : Finset.sum Finset.univ (fun i => coeffs₁ i • b i) = x := by
        simp [x]
      have hx2 : Finset.sum Finset.univ (fun i => coeffs₂ i • b i) = x := by
        calc
          Finset.sum Finset.univ (fun i => coeffs₂ i • b i)
              = Finset.sum Finset.univ (fun i => coeffs₁ i • b i) := by
                  symm; exact hcomb
          _ = x := by simp [x]
      exact h x hx coeffs₁ coeffs₂ hsum₁ hsum₂ hx1 hx2

/-- The affine hull of `{0}` together with a basis of a submodule is that submodule. -/
private lemma affineHull_zero_union_range_basis (n m : Nat)
    (L : Submodule Real (Fin n → Real)) (v : Module.Basis (Fin m) Real L) :
    affineHull n ({0} ∪ Set.range (fun i : Fin m => (v i : Fin n → Real))) =
      (L : Set (Fin n → Real)) := by
  classical
  have hspan :
      Submodule.span Real (Set.range (fun i : Fin m => (v i : Fin n → Real))) = L := by
    have hspan' :
        Submodule.span Real (Set.range (fun i : Fin m => (v i : Fin n → Real))) =
          Submodule.map L.subtype (Submodule.span Real (Set.range v)) := by
      have hspan'' :
          Submodule.span Real ((fun a : L => (a : Fin n → Real)) '' Set.range v) =
            Submodule.map L.subtype (Submodule.span Real (Set.range v)) := by
        exact Submodule.span_image L.subtype
      have hrange :
          (fun a : L => (a : Fin n → Real)) '' Set.range v =
            Set.range (fun i : Fin m => (v i : Fin n → Real)) := by
        exact (Set.range_comp' (fun a : L => (a : Fin n → Real)) (⇑v)).symm
      rw [← hrange]
      exact hspan''
    calc
      Submodule.span Real (Set.range (fun i : Fin m => (v i : Fin n → Real)))
          = Submodule.map L.subtype (Submodule.span Real (Set.range v)) := hspan'
      _ = Submodule.map L.subtype ⊤ := by simp [v.span_eq]
      _ = L := by
          simp
  have hset :
      insert (0 : Fin n → Real) (Set.range (fun i : Fin m => (v i : Fin n → Real))) =
        ({0} ∪ Set.range (fun i : Fin m => (v i : Fin n → Real))) := by
    ext x; simp
  have hspan_set :
      affineHull n ({0} ∪ Set.range (fun i : Fin m => (v i : Fin n → Real))) =
        (Submodule.span Real (Set.range (fun i : Fin m => (v i : Fin n → Real))) :
          Set (Fin n → Real)) := by
    dsimp [affineHull]
    rw [hset]
    simpa using
      (affineSpan_insert_zero (k:=Real)
        (s:=Set.range (fun i : Fin m => (v i : Fin n → Real))))
  simpa [hspan] using hspan_set

/-- From a basis of a submodule and a base point, build affinely independent points spanning
the translate. -/
lemma exists_affinelyIndependent_family_of_basis (n m : Nat)
    (L : Submodule Real (Fin n → Real)) (v : Module.Basis (Fin m) Real L) (b0 : Fin n → Real) :
    ∃ b : Fin (m + 1) → Fin n → Real,
      ReasLib.IsAffinelyIndependent m n b ∧
      affineHull n (Set.range b) = SetTranslate n (L : Set (Fin n → Real)) b0 := by
  classical
  let b1 : Fin m → Fin n → Real := fun i => b0 + (v i : Fin n → Real)
  let b : Fin (m + 1) → Fin n → Real := Fin.cases b0 b1
  have hlin : LinearIndependent Real (fun i : Fin m => (v i : Fin n → Real)) := by
    change LinearIndependent Real (L.subtype ∘ ⇑v)
    exact v.linearIndependent.map' L.subtype (Submodule.ker_subtype L)
  have hdiff : (fun i : Fin m => b1 i - b0) = fun i => (v i : Fin n → Real) := by
    funext i
    simp [b1]
  have hlin' : LinearIndependent Real (fun i : Fin m => b1 i - b0) := by
    simpa [hdiff] using hlin
  have hHullAff :
      affineHull n ({b0} ∪ Set.range b1) =
        SetTranslate n (affineHull n ({0} ∪ Set.range (fun i : Fin m => b1 i - b0))) b0 ∧
      (ReasLib.IsAffinelyIndependent m n (Fin.cases b0 b1) ↔
        LinearIndependent Real (fun i : Fin m => b1 i - b0)) := by
    simpa using
      (ReasLib.affineHull_translate_and_independence
        (m:=m) (n:=n) (b0:=b0) (b:=b1))
  have hAI : ReasLib.IsAffinelyIndependent m n b := (hHullAff.2).2 hlin'
  have hL :
      affineHull n (insert (0 : Fin n → Real)
        (Set.range (fun i : Fin m => b1 i - b0))) =
        (L : Set (Fin n → Real)) := by
    simpa [hdiff, Set.singleton_union] using
      (affineHull_zero_union_range_basis (n:=n) (m:=m) L v)
  have hRange : Set.range b = {b0} ∪ Set.range b1 := by
    change Set.range (Fin.cons b0 b1 : Fin (m + 1) → Fin n → ℝ) = _
    simpa only [Set.singleton_union] using Fin.range_cons b0 b1
  have hHull :
      affineHull n (Set.range b) =
        SetTranslate n (L : Set (Fin n → Real)) b0 := by
    have h' :
        affineHull n (Set.range b) =
          SetTranslate n (affineHull n
            (insert (0 : Fin n → Real) (Set.range (fun i : Fin m => b1 i - b0)))) b0 := by
      simpa [hRange, Set.singleton_union] using hHullAff.1
    simpa [hL] using h'
  exact ⟨b, hAI, hHull⟩

/-- A subset of a real coordinate space has a Tucker representation if a coordinate
permutation followed by the fixed coordinate split presents it as the graph of an affine map. -/
@[expose] def IsTuckerRepresentation (n m : Nat) (M : Set (Fin (n + m) → Real)) : Prop :=
  ∃ (σ : Equiv.Perm (Fin (n + m)))
    (f : AffineMap Real (Fin n → Real) (Fin m → Real)),
    M =
      {x | let p := (Fin.appendEquiv n m).symm (x ∘ σ); p.2 = f p.1}

/-- In product coordinates given by a complement, a translate of `L` has constant `W`-part. -/
private lemma image_translate_prodEquiv_eq_const_graph (n : Nat)
    (L W : Submodule Real (Fin n → Real)) (hLW : IsCompl L W) (x0 : Fin n → Real) :
    (Submodule.prodEquivOfIsCompl L W hLW).symm '' SetTranslate n (L : Set (Fin n → Real)) x0 =
      {p : L × W | p.2 = ((Submodule.prodEquivOfIsCompl L W hLW).symm x0).2} := by
  classical
  set Φ : (Fin n → Real) ≃ₗ[Real] (L × W) := (Submodule.prodEquivOfIsCompl L W hLW).symm
  ext p
  constructor
  · rintro ⟨x, hx, rfl⟩
    rcases hx with ⟨l, hl, rfl⟩
    have hΦ_l : (Φ l).2 = 0 := by
      have h :=
        (Submodule.prodEquivOfIsCompl_symm_apply_snd_eq_zero (p:=L) (q:=W) hLW (x:=l))
      exact (by simpa [Φ] using (h).2 hl)
    have hΦ_add : Φ (l + x0) = Φ l + Φ x0 := by
      simp
    have hΦ_snd : (Φ (l + x0)).2 = (Φ l).2 + (Φ x0).2 := by
      simp [hΦ_add]
    have hΦ_snd' : (Φ (l + x0)).2 = (Φ x0).2 := by
      calc
        (Φ (l + x0)).2 = (Φ l).2 + (Φ x0).2 := hΦ_snd
        _ = 0 + (Φ x0).2 := by simp [hΦ_l]
        _ = (Φ x0).2 := by simp
    simpa [Φ] using hΦ_snd'
  · intro hp
    refine ⟨Φ.symm p, ?_, by simp [Φ]⟩
    refine ⟨(p.1 : Fin n → Real) - (Φ x0).1, ?_, ?_⟩
    · exact L.sub_mem (show (p.1 : Fin n → Real) ∈ L from p.1.property)
        (show ((Φ x0).1 : Fin n → Real) ∈ L from (Φ x0).1.property)
    · have hp' : p.2 = (Φ x0).2 := by
        simpa using hp
      have hx0 : x0 = (Φ x0).1 + (Φ x0).2 := by
        calc
          x0 = Φ.symm (Φ x0) := (Φ.symm_apply_apply x0).symm
          _ = (Φ x0).1 + (Φ x0).2 := by
            simpa [Φ] using
              (Submodule.coe_prodEquivOfIsCompl' (p:=L) (q:=W) (h:=hLW) (Φ x0))
      have hcalc : Φ.symm p = (p.1 : Fin n → Real) - (Φ x0).1 + x0 := by
        calc
          Φ.symm p = (p.1 : Fin n → Real) + p.2 := by
            simp [Φ]
          _ = (p.1 : Fin n → Real) + (Φ x0).2 := by simp [hp']
          _ = (p.1 : Fin n → Real) - (Φ x0).1 + ((Φ x0).1 + (Φ x0).2) := by
            abel
          _ = (p.1 : Fin n → Real) - (Φ x0).1 + x0 := by
            rw [← hx0]
      exact hcalc.symm

/-- A nonempty affine set in a real coordinate space becomes the graph of an affine map
under a linear equivalence from the ambient space to a product of submodules. -/
theorem affineSet_exists_linearEquiv_image_eq_graph (n : Nat) (C : Set (Fin n → Real))
    (hC : IsAffineSet n C) (hne : Set.Nonempty C) :
    ∃ (L W : Submodule Real (Fin n → Real))
      (Φ : (Fin n → Real) ≃ₗ[Real] (L × W))
      (f : AffineMap Real L W),
      Φ '' C = {p : L × W | p.2 = f p.1} := by
  classical
  rcases affineSet_exists_translate_submodule n C hC hne with ⟨L, x0, hCeq⟩
  rcases Submodule.exists_isCompl L with ⟨W, hLW⟩
  refine ⟨L, W, (Submodule.prodEquivOfIsCompl L W hLW).symm,
    AffineMap.const Real L ((Submodule.prodEquivOfIsCompl L W hLW).symm x0).2, ?_⟩
  have himage :
      (Submodule.prodEquivOfIsCompl L W hLW).symm '' C =
        {p : L × W | p.2 = ((Submodule.prodEquivOfIsCompl L W hLW).symm x0).2} := by
    simpa [hCeq] using
      (image_translate_prodEquiv_eq_const_graph (n:=n) (L:=L) (W:=W) hLW x0)
  simpa [AffineMap.const_apply] using himage

/-- The translate of a submodule `L` by `x0` is parametrized by adding `x0` to the
projection onto `L` along any complementary submodule `W`. -/
lemma setTranslate_eq_exists_add_projection (n : Nat)
    (L W : Submodule Real (Fin n → Real)) (hLW : IsCompl L W) (x0 : Fin n → Real) :
    SetTranslate n (L : Set (Fin n → Real)) x0 =
      {x : Fin n → Real | ∃ y : Fin n → Real,
        x = x0 + (Submodule.projection L W hLW) y} := by
  ext x
  rw [mem_SetTranslate_iff]
  change (∃ l ∈ L, x = l + x0) ↔ ∃ y, x = x0 + (Submodule.projection L W hLW) y
  constructor
  · rintro ⟨l, hl, rfl⟩
    exact ⟨l, by rw [Submodule.projection_apply_of_mem_left hLW hl, add_comm]⟩
  · rintro ⟨y, rfl⟩
    exact ⟨_, Submodule.projection_apply_mem hLW y, add_comm _ _⟩

/-- If a linear equivalence sends `C` onto the graph of an affine map in submodule coordinates,
then `C` is a linear image of an affine graph in finite real coordinate spaces. -/
lemma exists_fin_graph_of_image_eq_graph (n : Nat) (C : Set (Fin n → Real))
    (L W : Submodule Real (Fin n → Real))
    (Φ : (Fin n → Real) ≃ₗ[Real] (L × W)) (f : AffineMap Real L W)
    (hgraph : Φ '' C = {p : L × W | p.2 = f p.1}) :
    ∃ (n1 n2 : Nat) (f' : AffineMap Real (Fin n1 → Real) (Fin n2 → Real))
      (e : (Fin n1 → Real) × (Fin n2 → Real) →ₗ[Real] (Fin n → Real)),
        C = {x : Fin n → Real | ∃ y1 : Fin n1 → Real, x = e (y1, f' y1)} := by
  classical
  let n1 : Nat := Module.finrank Real L
  let n2 : Nat := Module.finrank Real W
  let eL : (Fin n1 → Real) ≃ₗ[Real] L := (Module.finBasis Real L).equivFun.symm
  let eW : (Fin n2 → Real) ≃ₗ[Real] W := (Module.finBasis Real W).equivFun.symm
  let e : ((Fin n1 → Real) × (Fin n2 → Real)) ≃ₗ[Real] (Fin n → Real) :=
    (LinearEquiv.prodCongr eL eW).trans Φ.symm
  let eLmap : (Fin n1 → Real) →ₗ[Real] L := eL.toLinearMap
  let eWmapInv : W →ₗ[Real] (Fin n2 → Real) := eW.symm.toLinearMap
  let f' : AffineMap Real (Fin n1 → Real) (Fin n2 → Real) :=
    eWmapInv.toAffineMap.comp (f.comp eLmap.toAffineMap)
  refine ⟨n1, n2, f', e.toLinearMap, ?_⟩
  have hC : C = {x : Fin n → Real | ∃ l : L, x = Φ.symm (l, f l)} := by
    ext x
    constructor
    · intro hx
      have hmem : Φ x ∈ {p : L × W | p.2 = f p.1} := by
        have hmem' : Φ x ∈ Φ '' C := ⟨x, hx, rfl⟩
        simpa [hgraph] using hmem'
      have hx' : (Φ x).2 = f (Φ x).1 := by
        simpa using hmem
      refine ⟨(Φ x).1, ?_⟩
      have hpair : (Φ x) = ((Φ x).1, f (Φ x).1) := by
        ext <;> simp [hx']
      calc
        x = Φ.symm (Φ x) := by
          simp
        _ = Φ.symm ((Φ x).1, f (Φ x).1) := by
          simpa using congrArg Φ.symm hpair
    · rintro ⟨l, rfl⟩
      have hmem : (l, f l) ∈ Φ '' C := by
        simp [hgraph]
      rcases hmem with ⟨x, hx, hxΦ⟩
      have hx' : x = Φ.symm (l, f l) := by
        have := congrArg Φ.symm hxΦ
        simpa using this
      simpa [hx'] using hx
  ext x
  constructor
  · intro hx
    have hx' := hx
    rw [hC] at hx'
    change (∃ l : L, x = Φ.symm (l, f l)) at hx'
    rcases hx' with ⟨l, rfl⟩
    refine ⟨eL.symm l, ?_⟩
    have hf' : eW (f' (eL.symm l)) = f l := by
      simp [f', eWmapInv, eLmap, AffineMap.comp_apply]
    calc
      Φ.symm (l, f l) =
          Φ.symm (eL (eL.symm l), eW (f' (eL.symm l))) := by
            simp [hf']
      _ = e (eL.symm l, f' (eL.symm l)) := by
            simp [e]
  · rintro ⟨y1, rfl⟩
    have hf' : eW (f' y1) = f (eL y1) := by
      simp [f', eWmapInv, eLmap, AffineMap.comp_apply]
    have hx' : e (y1, f' y1) = Φ.symm (eL y1, f (eL y1)) := by
      simp [e, hf']
    have : Φ.symm (eL y1, f (eL y1)) ∈ C := by
      rw [hC]
      change (∃ l : L, Φ.symm (eL y1, f (eL y1)) = Φ.symm (l, f l))
      exact ⟨eL y1, rfl⟩
    simpa [hx'] using this

/-- A nonempty proper affine set in a finite real coordinate space is a continuous affine
image of a translated submodule transported by a linear equivalence. It is also a translated
linear image and a linear image of an affine graph in finite real coordinates. -/
theorem affineSet_exists_image_translate_and_graph (n : Nat)
    (C : Set (Fin n → Real)) :
    IsAffineSet n C → Set.Nonempty C → C ≠ Set.univ →
      (∃ (m k : Nat) (L : Submodule Real (Fin m → Real))
          (T : ContinuousAffineMap Real (Fin m → Real) (Fin k → Real))
          (y0 : Fin m → Real)
          (e : (Fin k → Real) ≃ₗ[Real] (Fin n → Real)),
        C = {x : Fin n → Real | ∃ y : Fin m → Real,
          y ∈ Set.image (fun l : Fin m → Real => l + y0) (L : Set (Fin m → Real)) ∧
          x = e (T y)}) ∧
      (∃ (m : Nat) (A : (Fin m → Real) →ₗ[Real] (Fin n → Real)) (x0 : Fin n → Real),
        C = {x : Fin n → Real | ∃ y : Fin m → Real, x = x0 + A y} ∧
        ∃ (n1 n2 : Nat) (f : AffineMap Real (Fin n1 → Real) (Fin n2 → Real))
          (e : (Fin n1 → Real) × (Fin n2 → Real) →ₗ[Real] (Fin n → Real)),
            C = {x : Fin n → Real | ∃ y1 : Fin n1 → Real, x = e (y1, f y1)}) := by
  intro hC hne _hne_univ
  classical
  rcases affineSet_exists_translate_submodule n C hC hne with ⟨L, x0, hCeq⟩
  refine ⟨?_, ?_⟩
  · refine ⟨n, n, L,
      (ContinuousAffineMap.id (R := Real) (P := Fin n → Real) :
        (Fin n → Real) →ᴬ[Real] (Fin n → Real)),
      x0, LinearEquiv.refl (R := Real) (M := Fin n → Real), ?_⟩
    have hCeq' :
        C = {x : Fin n → Real | ∃ y : Fin n → Real,
          y ∈ Set.image (fun l : Fin n → Real => l + x0) (L : Set (Fin n → Real)) ∧
          x = y} := by
      calc
        C = SetTranslate n (L : Set (Fin n → Real)) x0 := hCeq
        _ = {x : Fin n → Real | ∃ y : Fin n → Real,
              y ∈ Set.image (fun l : Fin n → Real => l + x0) (L : Set (Fin n → Real)) ∧
              x = y} := by
            ext x
            change x ∈ SetTranslate n (L : Set (Fin n → Real)) x0 ↔
              ∃ y : Fin n → Real,
                y ∈ Set.image (fun l : Fin n → Real => l + x0) (L : Set (Fin n → Real)) ∧
                x = y
            exact ⟨fun hx => ⟨x, hx, rfl⟩, by rintro ⟨y, hy, rfl⟩; exact hy⟩
    simpa using hCeq'
  · rcases Submodule.exists_isCompl L with ⟨W, hLW⟩
    refine ⟨n, Submodule.projection L W hLW, x0, ?_, ?_⟩
    · calc
        C = SetTranslate n (L : Set (Fin n → Real)) x0 := hCeq
        _ = {x : Fin n → Real | ∃ y : Fin n → Real,
              x = x0 + (Submodule.projection L W hLW) y} :=
            setTranslate_eq_exists_add_projection n L W hLW x0
    · obtain ⟨L', W', Φ, f, hgraph⟩ := affineSet_exists_linearEquiv_image_eq_graph n C hC hne
      exact exists_fin_graph_of_image_eq_graph n C L' W' Φ f hgraph

end ReasLib

end
