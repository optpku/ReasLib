/-
Copyright (c) 2026 Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Xinyi Guo, Siyuan Shao, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

import Mathlib.Tactic
public import ReasLib.Analysis.Convex.Polyhedral
public import ReasLib.Analysis.InnerProductSpace.Halfspace

/-!
# Halfspace descriptions of coordinate polyhedra

A polyhedral convex set in a finite real coordinate space admits a finite
description by dot-product inequalities. Finite systems of linear equations
and inequalities define polyhedra, since each equality is a pair of opposite
inequalities. A polyhedral set is a cone exactly when it admits a homogeneous
halfspace description under the stated cone convention.

## References

* R. Tyrrell Rockafellar, *Convex Analysis*, Section 19.
-/

@[expose] public section

open scoped BigOperators Pointwise
open Topology

local notation "dotSublevel" => (fun (n : ℕ) (b : Fin n → ℝ) (β : ℝ) => Set.ofPred (fun x : Fin n → ℝ => x ⬝ᵥ b ≤ β))

/-- A set `C ⊆ ℝ^n` is polyhedral convex if there exist vectors `b i` and
scalars `β i` such that `C` is the intersection of finitely many closed half-spaces
`{x | x ⬝ᵥ b i ≤ β i}`. -/
theorem isPolyhedralConvexSet_iff_exists_finite_halfspaces
    (n : ℕ) (C : Set (Fin n → ℝ)) :
    IsPolyhedralConvexSet n C ↔
      ∃ m : ℕ, ∃ (b : Fin m → Fin n → ℝ) (β : Fin m → ℝ),
        C = ⋂ i, dotSublevel n (b i) (β i) := by
  constructor
  · intro hpoly
    rcases hpoly with ⟨ι, hfin, b, β, hC⟩
    letI : Fintype ι := hfin
    refine ⟨Fintype.card ι,
      fun j => b ((Fintype.equivFin ι).symm j),
      fun j => β ((Fintype.equivFin ι).symm j), ?_⟩
    calc
      C = ⋂ i : ι, dotSublevel n (b i) (β i) := hC
      _ = ⋂ j : Fin (Fintype.card ι),
            dotSublevel n (b ((Fintype.equivFin ι).symm j))
              (β ((Fintype.equivFin ι).symm j)) := by
            ext x
            constructor
            · intro hx
              simp at hx ⊢
              intro j
              exact hx ((Fintype.equivFin ι).symm j)
            · intro hx
              simp at hx ⊢
              intro i
              simpa using hx ((Fintype.equivFin ι) i)
  · rintro ⟨m, b, β, hC⟩
    exact ⟨Fin m, inferInstance, b, β, hC⟩

/-- an equality is equivalent to two weak inequalities. -/
private lemma dot_eq_iff_le_and_neg_le
    {n : ℕ} {x a : Fin n → ℝ} {α : ℝ} :
    x ⬝ᵥ a = α ↔ (x ⬝ᵥ a ≤ α) ∧ (x ⬝ᵥ (-a) ≤ -α) := by
  constructor
  · intro h
    refine ⟨le_of_eq h, ?_⟩
    have hneg : x ⬝ᵥ (-a) = -α := by
      simp [dotProduct_neg, h]
    exact le_of_eq hneg
  · intro h
    have hle : x ⬝ᵥ a ≤ α := h.1
    have hneg : x ⬝ᵥ (-a) ≤ -α := h.2
    have hneg' : -(x ⬝ᵥ a) ≤ -α := by
      simpa [dotProduct_neg] using hneg
    have hge : α ≤ x ⬝ᵥ a := (neg_le_neg_iff).1 hneg'
    exact le_antisymm hle hge

/-- rewrite the mixed system as a finite intersection of half-spaces. -/
private lemma mixedSystem_eq_iInter_halfspaces
    (n m k : ℕ) (a : Fin m → Fin n → ℝ) (α : Fin m → ℝ)
    (b : Fin k → Fin n → ℝ) (β : Fin k → ℝ) :
    {x : Fin n → ℝ | (∀ i, x ⬝ᵥ a i = α i) ∧ (∀ j, x ⬝ᵥ b j ≤ β j)} =
      ⋂ s : Sum (Fin m) (Sum (Fin m) (Fin k)),
        dotSublevel n
          (match s with
          | Sum.inl i => a i
          | Sum.inr s' =>
            match s' with
            | Sum.inl i => -a i
            | Sum.inr j => b j)
          (match s with
          | Sum.inl i => α i
          | Sum.inr s' =>
            match s' with
            | Sum.inl i => -α i
            | Sum.inr j => β j) := by
  ext x
  constructor
  · intro hx
    have hx' :
        (∀ i, x ⬝ᵥ a i = α i) ∧ (∀ j, x ⬝ᵥ b j ≤ β j) := by
      simpa using hx
    simp
    refine ⟨?_, ?_⟩
    · intro i
      exact le_of_eq (hx'.1 i)
    · refine ⟨?_, ?_⟩
      · intro i
        exact le_of_eq (hx'.1 i).symm
      · intro j
        exact hx'.2 j
  · intro hx
    have hx' :
        (∀ i, x ⬝ᵥ a i ≤ α i) ∧
          (∀ i, α i ≤ x ⬝ᵥ a i) ∧ (∀ j, x ⬝ᵥ b j ≤ β j) := by
      simpa using hx
    simp
    refine ⟨?_, ?_⟩
    · intro i
      exact le_antisymm (hx'.1 i) (hx'.2.1 i)
    · intro j
      exact hx'.2.2 j

/-- The solution set in `ℝ^n` of any finite mixed system of linear equations and
weak linear inequalities is a polyhedral convex set. -/
theorem polyhedralConvexSet_solutionSet_linearEq_and_inequalities
    (n m k : ℕ) (a : Fin m → Fin n → ℝ) (α : Fin m → ℝ)
    (b : Fin k → Fin n → ℝ) (β : Fin k → ℝ) :
    IsPolyhedralConvexSet n
      {x : Fin n → ℝ | (∀ i, x ⬝ᵥ a i = α i) ∧ (∀ j, x ⬝ᵥ b j ≤ β j)} := by
  let b' : Sum (Fin m) (Sum (Fin m) (Fin k)) → Fin n → ℝ :=
    fun s =>
      match s with
      | Sum.inl i => a i
      | Sum.inr s' =>
        match s' with
        | Sum.inl i => -a i
        | Sum.inr j => b j
  let β' : Sum (Fin m) (Sum (Fin m) (Fin k)) → ℝ :=
    fun s =>
      match s with
      | Sum.inl i => α i
      | Sum.inr s' =>
        match s' with
        | Sum.inl i => -α i
        | Sum.inr j => β j
  refine ⟨Sum (Fin m) (Sum (Fin m) (Fin k)), inferInstance, b', β', ?_⟩
  exact mixedSystem_eq_iInter_halfspaces n m k a α b β

/-- intersections of homogeneous closed half-spaces are cones. -/
private lemma isCone_iInter_homogeneous_halfspaces
    (n m : ℕ) (b : Fin m → Fin n → ℝ) :
    IsConeSet n (⋂ i, dotSublevel n (b i) (0 : ℝ)) := by
  have hK : ∀ i, IsConeSet n (dotSublevel n (b i) (0 : ℝ)) := by
    intro i
    simpa using (IsConeSet_dotProduct_le_zero n (b i))
  simpa using
    (IsConeSet_iInter_family (n:=n)
      (K:=fun i => dotSublevel n (b i) (0 : ℝ)) hK)

/-- a cone inside half-spaces forces each dot-product to be nonpositive. -/
private lemma dot_nonpos_of_mem_cone
    {n : ℕ} {ι : Sort*} {C : Set (Fin n → ℝ)}
    {b : ι → Fin n → ℝ} {β : ι → ℝ}
    (hC : C = ⋂ i, dotSublevel n (b i) (β i))
    (hcone : IsConeSet n C) :
    ∀ x ∈ C, ∀ i, x ⬝ᵥ b i ≤ 0 := by
  intro x hx i
  by_contra hpos
  have hxpos : 0 < x ⬝ᵥ b i := lt_of_not_ge (by simpa using hpos)
  have hxne : x ⬝ᵥ b i ≠ 0 := ne_of_gt hxpos
  let t : ℝ := (|β i| + 1) / (x ⬝ᵥ b i)
  have htpos : 0 < t := by
    have hnumpos : 0 < |β i| + 1 := by
      have hnonneg : 0 ≤ |β i| := abs_nonneg (β i)
      linarith
    exact div_pos hnumpos hxpos
  have htxC : t • x ∈ C := hcone x hx t htpos
  have htxC' : t • x ∈ ⋂ i, dotSublevel n (b i) (β i) := by
    simpa [hC] using htxC
  have htxle_all : ∀ j, (t • x) ⬝ᵥ b j ≤ β j := by
    simpa using htxC'
  have htxle : (t • x) ⬝ᵥ b i ≤ β i := htxle_all i
  have htxdot : (t • x) ⬝ᵥ b i = |β i| + 1 := by
    have hmul : t * (x ⬝ᵥ b i) = |β i| + 1 := by
      dsimp [t]
      field_simp [hxne]
    calc
      (t • x) ⬝ᵥ b i = t * (x ⬝ᵥ b i) := by
        simp [smul_dotProduct]
      _ = |β i| + 1 := hmul
  have hβlt : β i < |β i| + 1 := by
    have hle : β i ≤ |β i| := le_abs_self (β i)
    have hlt : |β i| < |β i| + 1 := by linarith
    exact lt_of_le_of_lt hle hlt
  have hgt : β i < (t • x) ⬝ᵥ b i := by
    simpa [htxdot] using hβlt
  exact (not_le_of_gt hgt) htxle

/-- a nonempty cone inside half-spaces forces each `β i` to be nonnegative. -/
private lemma offset_nonneg_of_nonempty_cone
    {n : ℕ} {ι : Sort*} {C : Set (Fin n → ℝ)}
    {b : ι → Fin n → ℝ} {β : ι → ℝ}
    (hC : C = ⋂ i, dotSublevel n (b i) (β i))
    (hCne : C.Nonempty) (hcone : IsConeSet n C) :
    ∀ i, 0 ≤ β i := by
  intro i
  rcases hCne with ⟨x0, hx0⟩
  by_contra hneg
  have hβneg : β i < 0 := lt_of_not_ge (by simpa using hneg)
  have hx0' : x0 ∈ ⋂ i, dotSublevel n (b i) (β i) := by
    simpa [hC] using hx0
  have hx0le_all : ∀ j, x0 ⬝ᵥ b j ≤ β j := by
    simpa using hx0'
  have hx0le : x0 ⬝ᵥ b i ≤ β i := hx0le_all i
  have hx0neg : x0 ⬝ᵥ b i < 0 := lt_of_le_of_lt hx0le hβneg
  have hx0ne : x0 ⬝ᵥ b i ≠ 0 := ne_of_lt hx0neg
  let t : ℝ := (β i / (x0 ⬝ᵥ b i)) / 2
  have htpos : 0 < t := by
    have hpos1 : 0 < β i / (x0 ⬝ᵥ b i) := div_pos_of_neg_of_neg hβneg hx0neg
    have hpos2 : 0 < (2 : ℝ) := by norm_num
    exact div_pos hpos1 hpos2
  have htx0C : t • x0 ∈ C := hcone x0 hx0 t htpos
  have htx0C' : t • x0 ∈ ⋂ i, dotSublevel n (b i) (β i) := by
    simpa [hC] using htx0C
  have htx0le_all : ∀ j, (t • x0) ⬝ᵥ b j ≤ β j := by
    simpa using htx0C'
  have htx0le : (t • x0) ⬝ᵥ b i ≤ β i := htx0le_all i
  have htx0dot : (t • x0) ⬝ᵥ b i = β i / 2 := by
    have hmul : t * (x0 ⬝ᵥ b i) = β i / 2 := by
      dsimp [t]
      field_simp [hx0ne]
    calc
      (t • x0) ⬝ᵥ b i = t * (x0 ⬝ᵥ b i) := by
        simp [smul_dotProduct]
      _ = β i / 2 := hmul
  have hβlt : β i < β i / 2 := by
    nlinarith [hβneg]
  have hgt : β i < (t • x0) ⬝ᵥ b i := by
    simpa [htx0dot] using hβlt
  exact (not_le_of_gt hgt) htx0le

/-- homogenize a half-space representation of a nonempty cone. -/
private lemma iInter_eq_iInter_homogeneous_of_cone
    {n : ℕ} {ι : Sort*} {C : Set (Fin n → ℝ)}
    {b : ι → Fin n → ℝ} {β : ι → ℝ}
    (hC : C = ⋂ i, dotSublevel n (b i) (β i))
    (hCne : C.Nonempty) (hcone : IsConeSet n C) :
    C = ⋂ i, dotSublevel n (b i) (0 : ℝ) := by
  ext x
  constructor
  · intro hx
    have hdot : ∀ i, x ⬝ᵥ b i ≤ 0 :=
      dot_nonpos_of_mem_cone
        (hC:=hC) (hcone:=hcone) x hx
    simpa using hdot
  · intro hx
    have hx' : ∀ i, x ⬝ᵥ b i ≤ 0 := by
      simpa using hx
    have hβ : ∀ i, 0 ≤ β i :=
      offset_nonneg_of_nonempty_cone
        (hC:=hC) (hCne:=hCne) (hcone:=hcone)
    have hx'' : ∀ i, x ⬝ᵥ b i ≤ β i := by
      intro i
      exact le_trans (hx' i) (hβ i)
    have hxmem : x ∈ ⋂ i, dotSublevel n (b i) (β i) := by
      simpa using hx''
    simpa [hC] using hxmem

/-- For a polyhedral convex set `C ⊆ ℝ^n`, `C` is a cone iff it is the
intersection of finitely many closed half-spaces whose boundary hyperplanes pass through the
origin (equivalently, the inequalities are homogeneous with `β i = 0`). -/
theorem polyhedralConvexSet_isCone_iff_iInter_halfspaces_through_origin
    (n : ℕ) (C : Set (Fin n → ℝ))
    (hCne : C.Nonempty) :
    IsPolyhedralConvexSet n C →
      (IsConeSet n C ↔
        ∃ m : ℕ, ∃ (b : Fin m → Fin n → ℝ),
          C = ⋂ i, dotSublevel n (b i) (0 : ℝ)) := by
  intro hpoly
  constructor
  · intro hcone
    rcases (isPolyhedralConvexSet_iff_exists_finite_halfspaces n C).1 hpoly with ⟨m, b, β, hC⟩
    have hC' :
        C = ⋂ i, dotSublevel n (b i) (0 : ℝ) :=
      iInter_eq_iInter_homogeneous_of_cone
        (hC:=hC) (hCne:=hCne) (hcone:=hcone)
    exact ⟨m, b, hC'⟩
  · rintro ⟨m, b, hC⟩
    simpa [hC] using (isCone_iInter_homogeneous_halfspaces n m b)
