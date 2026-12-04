/-
Copyright (c) 2026 Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Suwan Wu, Yunxi Duan, Zaiwen Wen
-/

module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.EReal.Basic
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Algebra.Group.Pointwise.Set.Scalar
public import Mathlib.Analysis.LocallyConvex.Separation
public import ReasLib.Analysis.Normed.CoordinateDual
public import ReasLib.Analysis.Convex.IntrinsicInterior
import ReasLib.Analysis.Convex.IntrinsicInterior.Euclidean
import Mathlib.LinearAlgebra.Basis.VectorSpace
import ReasLib.LinearAlgebra.AffineSubspace.Direction
import ReasLib.Topology.Algebra.Module.AffineSubspace
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Hyperplane separation in real coordinate spaces

This module defines separation by a hyperplane and its proper, strict, and
strong forms. It characterizes proper and strong separation of nonempty sets
using the extended-real suprema and infima of their projections onto a normal.

For nonempty convex sets, proper separation is equivalent to disjoint
intrinsic interiors. Strong separation is equivalent to a positive distance
between the sets, or to exclusion of the origin from the closure of their
Minkowski difference. Nonempty disjoint closed convex sets with no common
nonzero recession direction admit strong separation. The module also gives
separators containing a prescribed affine subspace and closed half-spaces
containing proper convex subsets of positive-dimensional space.

## References

* R. Tyrrell Rockafellar, *Convex Analysis*, Section 11.
-/

public section

open scoped Pointwise

/-- A hyperplane `H` separates two nonempty sets `C₁` and `C₂` in `ℝ^n` if they lie in
opposite closed half-spaces determined by `H`. -/
@[expose] def HyperplaneSeparates (n : Nat) (H C₁ C₂ : Set (Fin n → Real)) : Prop :=
  C₁.Nonempty ∧
    C₂.Nonempty ∧
      ∃ (b : Fin n → Real) (β : Real),
        b ≠ 0 ∧
          H = {x : Fin n → Real | x ⬝ᵥ b = β} ∧
            ((C₁ ⊆ {x : Fin n → Real | x ⬝ᵥ b ≤ β} ∧ C₂ ⊆ {x : Fin n → Real | β ≤ x ⬝ᵥ b}) ∨
              (C₂ ⊆ {x : Fin n → Real | x ⬝ᵥ b ≤ β} ∧ C₁ ⊆ {x : Fin n → Real | β ≤ x ⬝ᵥ b}))

/-- Proper separation by `H` is separation by opposite closed half-spaces with at least one
of the two sets having a point outside `H`. -/
@[expose] def HyperplaneSeparatesProperly (n : Nat) (H C₁ C₂ : Set (Fin n → Real)) : Prop :=
  HyperplaneSeparates n H C₁ C₂ ∧ ¬ (C₁ ⊆ H ∧ C₂ ⊆ H)

/-- Two sets properly separated by a hyperplane cannot both lie entirely in that hyperplane. -/
lemma HyperplaneSeparatesProperly.not_both_subset {n : Nat}
    {H C₁ C₂ : Set (Fin n → Real)} :
    HyperplaneSeparatesProperly n H C₁ C₂ → ¬ (C₁ ⊆ H ∧ C₂ ⊆ H) := by
  intro h
  exact h.2

/-- If two sets cannot both be contained in `H`, containment of `B` excludes containment of `A`. -/
private lemma subset_right_imp_not_subset_left {α : Type*} {A B H : Set α}
    (hnot : ¬ (A ⊆ H ∧ B ⊆ H)) : (B ⊆ H → ¬ A ⊆ H) := by
  intro hBH hAH
  exact hnot ⟨hAH, hBH⟩

/-- If `H` properly separates two sets, containment of either set in `H` excludes containment
of the other set. -/
theorem HyperplaneSeparatesProperly.atMostOne_subset (n : Nat)
    (H C₁ C₂ : Set (Fin n → Real)) :
    HyperplaneSeparatesProperly n H C₁ C₂ →
      (C₁ ⊆ H → ¬ C₂ ⊆ H) ∧ (C₂ ⊆ H → ¬ C₁ ⊆ H) := by
  intro h
  have hnot : ¬ (C₁ ⊆ H ∧ C₂ ⊆ H) :=
    HyperplaneSeparatesProperly.not_both_subset (H := H) (C₁ := C₁) (C₂ := C₂) h
  exact ⟨fun hC₁ hC₂ => hnot ⟨hC₁, hC₂⟩, subset_right_imp_not_subset_left hnot⟩

/-- A hyperplane strongly separates two nonempty sets if thickening both by a common positive
radius puts them in opposite open half-spaces. The thickening `Cᵢ + ε • B` uses the closed
unit ball `B` of the coordinate sup norm, so its points lie within distance `ε` of some point of `Cᵢ`. -/
@[expose] def HyperplaneSeparatesStrongly (n : Nat) (H C₁ C₂ : Set (Fin n → Real)) : Prop :=
  C₁.Nonempty ∧
    C₂.Nonempty ∧
      ∃ (b : Fin n → Real) (β : Real),
        b ≠ 0 ∧
          H = {x : Fin n → Real | x ⬝ᵥ b = β} ∧
            ∃ ε : Real,
              0 < ε ∧
                let B : Set (Fin n → Real) := {x | ‖x‖ ≤ (1 : Real)}
                ((C₁ + (ε • B) ⊆ {x : Fin n → Real | x ⬝ᵥ b < β} ∧
                      C₂ + (ε • B) ⊆ {x : Fin n → Real | β < x ⬝ᵥ b}) ∨
                  (C₂ + (ε • B) ⊆ {x : Fin n → Real | x ⬝ᵥ b < β} ∧
                    C₁ + (ε • B) ⊆ {x : Fin n → Real | β < x ⬝ᵥ b}))

/-- A hyperplane strictly separates two nonempty sets if they lie in opposite open half-spaces
determined by that hyperplane. -/
@[expose] def HyperplaneSeparatesStrictly (n : Nat) (H C₁ C₂ : Set (Fin n → Real)) : Prop :=
  C₁.Nonempty ∧
    C₂.Nonempty ∧
      ∃ (b : Fin n → Real) (β : Real),
        b ≠ 0 ∧
          H = {x : Fin n → Real | x ⬝ᵥ b = β} ∧
            ((C₁ ⊆ {x : Fin n → Real | x ⬝ᵥ b < β} ∧ C₂ ⊆ {x : Fin n → Real | β < x ⬝ᵥ b}) ∨
              (C₂ ⊆ {x : Fin n → Real | x ⬝ᵥ b < β} ∧ C₁ ⊆ {x : Fin n → Real | β < x ⬝ᵥ b}))

/-- Put a properly separating hyperplane in a consistent "oriented" form:
`C₁` lies in `{x | β ≤ x ⬝ᵥ b}` and `C₂` lies in `{x | x ⬝ᵥ b ≤ β}`. -/
lemma hyperplaneSeparatesProperly_oriented (n : Nat) (H C₁ C₂ : Set (Fin n → Real)) :
    HyperplaneSeparatesProperly n H C₁ C₂ →
      ∃ (b : Fin n → Real) (β : Real),
        b ≠ 0 ∧
          H = {x : Fin n → Real | x ⬝ᵥ b = β} ∧
            (∀ x ∈ C₁, β ≤ x ⬝ᵥ b) ∧
              (∀ x ∈ C₂, x ⬝ᵥ b ≤ β) ∧ ¬ (C₁ ⊆ H ∧ C₂ ⊆ H) := by
  rintro ⟨hsep, hnot⟩
  rcases hsep with ⟨hC₁, hC₂, b, β, hb0, rfl, hcases⟩
  refine ?_
  -- If the "wrong" half-space orientation occurs, replace `b` by `-b` and `β` by `-β`.
  cases hcases with
  | inl h =>
      rcases h with ⟨hC₁_le, hC₂_ge⟩
      refine ⟨-b, -β, ?_, ?_, ?_, ?_, hnot⟩
      · simpa using neg_ne_zero.mpr hb0
      · ext x
        simp
      · intro x hx
        have : x ⬝ᵥ b ≤ β := hC₁_le hx
        -- `-β ≤ x ⬝ᵥ (-b)` is equivalent to `x ⬝ᵥ b ≤ β`.
        simpa [dotProduct_neg] using (neg_le_neg this)
      · intro x hx
        have : β ≤ x ⬝ᵥ b := hC₂_ge hx
        -- `x ⬝ᵥ (-b) ≤ -β` is equivalent to `β ≤ x ⬝ᵥ b`.
        simpa [dotProduct_neg] using (neg_le_neg this)
  | inr h =>
      rcases h with ⟨hC₂_le, hC₁_ge⟩
      refine ⟨b, β, hb0, rfl, ?_, ?_, hnot⟩
      · intro x hx
        exact hC₁_ge hx
      · intro x hx
        exact hC₂_le hx

/-- If `C₁` lies in `{x | β ≤ x ⬝ᵥ b}` and `C₂` lies in `{x | x ⬝ᵥ b ≤ β}`, then the extended
infimum of `x ⬝ᵥ b` over `C₁` is at least the extended supremum over `C₂`. -/
private lemma sInf_ge_sSup_of_pointwise_bounds_EReal {n : Nat} {C₁ C₂ : Set (Fin n → Real)}
    (b : Fin n → Real) (β : Real)
    (hC₁ : ∀ x ∈ C₁, β ≤ x ⬝ᵥ b) (hC₂ : ∀ x ∈ C₂, x ⬝ᵥ b ≤ β) :
    sInf ((fun x : Fin n → Real => ((x ⬝ᵥ b : Real) : EReal)) '' C₁) ≥
      sSup ((fun x : Fin n → Real => ((x ⬝ᵥ b : Real) : EReal)) '' C₂) := by
  -- Show `sSup ≤ β ≤ sInf`.
  have hSup : sSup ((fun x : Fin n → Real => ((x ⬝ᵥ b : Real) : EReal)) '' C₂) ≤ (β : EReal) := by
    refine sSup_le ?_
    rintro _ ⟨x, hx, rfl⟩
    exact (EReal.coe_le_coe_iff.2 (hC₂ x hx))
  have hInf : (β : EReal) ≤ sInf ((fun x : Fin n → Real => ((x ⬝ᵥ b : Real) : EReal)) '' C₁) := by
    refine le_sInf ?_
    rintro _ ⟨x, hx, rfl⟩
    exact (EReal.coe_le_coe_iff.2 (hC₁ x hx))
  exact le_trans hSup hInf

/-- Properness forces strict separation between the extended `sSup` on `C₁` and extended `sInf`
on `C₂` under the same half-space inclusions. -/
private lemma sSup_gt_sInf_of_not_both_subset_levelset_EReal {n : Nat} {C₁ C₂ : Set (Fin n → Real)}
    (hC₁ne : C₁.Nonempty) (hC₂ne : C₂.Nonempty) (b : Fin n → Real) (β : Real)
    (hC₁ : ∀ x ∈ C₁, β ≤ x ⬝ᵥ b) (hC₂ : ∀ x ∈ C₂, x ⬝ᵥ b ≤ β)
    (hnot : ¬ (C₁ ⊆ {x : Fin n → Real | x ⬝ᵥ b = β} ∧ C₂ ⊆ {x : Fin n → Real | x ⬝ᵥ b = β})) :
    sSup ((fun x : Fin n → Real => ((x ⬝ᵥ b : Real) : EReal)) '' C₁) >
      sInf ((fun x : Fin n → Real => ((x ⬝ᵥ b : Real) : EReal)) '' C₂) := by
  classical
  let f : (Fin n → Real) → EReal := fun x => ((x ⬝ᵥ b : Real) : EReal)
  have hC₂_le_β : sInf (f '' C₂) ≤ (β : EReal) := by
    rcases hC₂ne with ⟨x₀, hx₀⟩
    have hx₀mem : f x₀ ∈ f '' C₂ := ⟨x₀, hx₀, rfl⟩
    have hx₀le : f x₀ ≤ (β : EReal) := EReal.coe_le_coe_iff.2 (hC₂ x₀ hx₀)
    exact le_trans (sInf_le hx₀mem) hx₀le
  have hβ_le_C₁ : (β : EReal) ≤ sSup (f '' C₁) := by
    rcases hC₁ne with ⟨x₀, hx₀⟩
    have hx₀mem : f x₀ ∈ f '' C₁ := ⟨x₀, hx₀, rfl⟩
    have hβle : (β : EReal) ≤ f x₀ := EReal.coe_le_coe_iff.2 (hC₁ x₀ hx₀)
    exact le_trans hβle (le_sSup hx₀mem)
  by_cases hC₁H : C₁ ⊆ {x : Fin n → Real | x ⬝ᵥ b = β}
  · have hC₂H : ¬ C₂ ⊆ {x : Fin n → Real | x ⬝ᵥ b = β} := by
      intro hC₂H
      exact hnot ⟨hC₁H, hC₂H⟩
    rcases (Set.not_subset.mp hC₂H) with ⟨y, hyC₂, hyH⟩
    have hyne : y ⬝ᵥ b ≠ β := by simpa using hyH
    have hlt : y ⬝ᵥ b < β :=
      lt_of_le_of_ne (hC₂ y hyC₂) (by simpa [eq_comm] using hyne)
    have hlt' : f y < (β : EReal) := by
      simpa [f] using (EReal.coe_lt_coe_iff.2 hlt)
    have hyMem : f y ∈ f '' C₂ := ⟨y, hyC₂, rfl⟩
    have : sInf (f '' C₂) < sSup (f '' C₁) :=
      lt_of_lt_of_le (lt_of_le_of_lt (sInf_le hyMem) hlt') hβ_le_C₁
    simpa [gt_iff_lt] using this
  · rcases (Set.not_subset.mp hC₁H) with ⟨x, hxC₁, hxH⟩
    have hxne : x ⬝ᵥ b ≠ β := by simpa using hxH
    have hlt : β < x ⬝ᵥ b :=
      lt_of_le_of_ne (hC₁ x hxC₁) (by simpa using hxne.symm)
    have hlt' : (β : EReal) < f x := by
      simpa [f] using (EReal.coe_lt_coe_iff.2 hlt)
    have hxMem : f x ∈ f '' C₁ := ⟨x, hxC₁, rfl⟩
    have hltSup : (β : EReal) < sSup (f '' C₁) :=
      lt_of_lt_of_le hlt' (le_sSup hxMem)
    have : sInf (f '' C₂) < sSup (f '' C₁) :=
      lt_of_le_of_lt hC₂_le_β hltSup
    simpa [gt_iff_lt] using this

/-- A normal whose extended-real projections satisfy `inf C₁ ≥ sup C₂` and `sup C₁ > inf C₂`
yields a properly separating hyperplane for the two nonempty sets. -/
lemma exists_hyperplaneSeparatesProperly_of_EReal_inf_sup_conditions (n : Nat)
    (C₁ C₂ : Set (Fin n → Real)) (hC₁ : C₁.Nonempty) (hC₂ : C₂.Nonempty) (b : Fin n → Real)
    (ha :
      sInf ((fun x : Fin n → Real => ((x ⬝ᵥ b : Real) : EReal)) '' C₁) ≥
        sSup ((fun x : Fin n → Real => ((x ⬝ᵥ b : Real) : EReal)) '' C₂))
    (hb :
      sSup ((fun x : Fin n → Real => ((x ⬝ᵥ b : Real) : EReal)) '' C₁) >
        sInf ((fun x : Fin n → Real => ((x ⬝ᵥ b : Real) : EReal)) '' C₂)) :
    ∃ H, HyperplaneSeparatesProperly n H C₁ C₂ := by
  classical
  let f : (Fin n → Real) → EReal := fun x => ((x ⬝ᵥ b : Real) : EReal)
  let S₁ : Set EReal := f '' C₁
  let S₂ : Set EReal := f '' C₂
  have hS₂_not_bot : sSup S₂ ≠ (⊥ : EReal) := by
    rcases hC₂ with ⟨x₀, hx₀⟩
    have hx₀mem : f x₀ ∈ S₂ := ⟨x₀, hx₀, rfl⟩
    have hx₀le : f x₀ ≤ sSup S₂ := le_sSup hx₀mem
    have hbotlt : (⊥ : EReal) < f x₀ := by
      simp [f]
    have : (⊥ : EReal) < sSup S₂ := lt_of_lt_of_le hbotlt hx₀le
    exact ne_of_gt ((gt_iff_lt).2 this)
  have hS₂_not_top : sSup S₂ ≠ (⊤ : EReal) := by
    rcases hC₁ with ⟨x₀, hx₀⟩
    have hx₀mem : f x₀ ∈ S₁ := ⟨x₀, hx₀, rfl⟩
    have hle₁ : sSup S₂ ≤ sInf S₁ := by simpa [S₁, S₂, f, ge_iff_le] using ha
    have hle₂ : sInf S₁ ≤ f x₀ := sInf_le hx₀mem
    have hle : sSup S₂ ≤ f x₀ := le_trans hle₁ hle₂
    have hltTop : sSup S₂ < ⊤ := lt_of_le_of_lt hle (by simp [f])
    exact ne_of_lt hltTop
  -- Define `β` as the real number corresponding to `sSup S₂`.
  lift sSup S₂ to Real using ⟨hS₂_not_top, hS₂_not_bot⟩ with β hβ
  have hβE : (β : EReal) = sSup S₂ := by simpa using hβ
  have hb0 : b ≠ 0 := by
    intro hb0
    -- With `b = 0`, dot products are constant, so the strict inequality `hb` is impossible.
    have hS₁ : sSup S₁ = (0 : EReal) := by
      apply le_antisymm
      · refine sSup_le ?_
        rintro _ ⟨x, hx, rfl⟩
        simp [f, hb0]
      · rcases hC₁ with ⟨x₀, hx₀⟩
        have hx₀mem : f x₀ ∈ S₁ := ⟨x₀, hx₀, rfl⟩
        have : (0 : EReal) ≤ sSup S₁ := by simpa [S₁, f, hb0] using (le_sSup hx₀mem)
        exact this
    have hS₂' : sInf S₂ = (0 : EReal) := by
      apply le_antisymm
      · rcases hC₂ with ⟨x₀, hx₀⟩
        have hx₀mem : f x₀ ∈ S₂ := ⟨x₀, hx₀, rfl⟩
        have : sInf S₂ ≤ (0 : EReal) := by simpa [S₂, f, hb0] using (sInf_le hx₀mem)
        exact this
      · refine le_sInf ?_
        rintro _ ⟨x, hx, rfl⟩
        simp [f, hb0]
    have : ¬ (sSup S₁ > sInf S₂) := by
      simp [hS₁, hS₂']
    exact this (by simpa [S₁, S₂] using hb)
  refine ⟨{x : Fin n → Real | x ⬝ᵥ b = β}, ?_⟩
  refine ⟨?_, ?_⟩
  · -- `HyperplaneSeparates`
    refine ⟨hC₁, hC₂, b, β, hb0, rfl, ?_⟩
    refine Or.inr ?_
    refine ⟨?_, ?_⟩
    · intro x hx
      have hxmem : f x ∈ S₂ := ⟨x, hx, rfl⟩
      have : f x ≤ (β : EReal) := by
        -- `f x ≤ sSup S₂ = β`
        simpa [hβE] using (le_sSup hxmem)
      exact (EReal.coe_le_coe_iff.1 this)
    · intro x hx
      have hxmem : f x ∈ S₁ := ⟨x, hx, rfl⟩
      have hle₁ : (β : EReal) ≤ sInf S₁ := by
        -- `β = sSup S₂ ≤ sInf S₁`
        simpa [hβE] using (show sSup S₂ ≤ sInf S₁ from (by simpa [S₁, S₂, f, ge_iff_le] using ha))
      have hle₂ : sInf S₁ ≤ f x := sInf_le hxmem
      have : (β : EReal) ≤ f x := le_trans hle₁ hle₂
      exact (EReal.coe_le_coe_iff.1 this)
  · -- `¬ (C₁ ⊆ H ∧ C₂ ⊆ H)` using the strict inequality `hb`
    intro hsub
    rcases hsub with ⟨hC₁H, hC₂H⟩
    have hS₁eq : sSup S₁ = (β : EReal) := by
      apply le_antisymm
      · refine sSup_le ?_
        rintro _ ⟨x, hx, rfl⟩
        have : x ⬝ᵥ b = β := hC₁H hx
        simp [f, this]
      · rcases hC₁ with ⟨x₀, hx₀⟩
        have hx₀mem : f x₀ ∈ S₁ := ⟨x₀, hx₀, rfl⟩
        have hβle : (β : EReal) ≤ sSup S₁ := by
          have : f x₀ ≤ sSup S₁ := le_sSup hx₀mem
          have hx₀eq : x₀ ⬝ᵥ b = β := hC₁H hx₀
          simpa [f, hx₀eq] using this
        exact hβle
    have hS₂eq : sInf S₂ = (β : EReal) := by
      apply le_antisymm
      · rcases hC₂ with ⟨x₀, hx₀⟩
        have hx₀mem : f x₀ ∈ S₂ := ⟨x₀, hx₀, rfl⟩
        have hle : sInf S₂ ≤ (β : EReal) := by
          have : sInf S₂ ≤ f x₀ := sInf_le hx₀mem
          have hx₀eq : x₀ ⬝ᵥ b = β := hC₂H hx₀
          simpa [f, hx₀eq] using this
        exact hle
      · refine le_sInf ?_
        rintro _ ⟨x, hx, rfl⟩
        have : x ⬝ᵥ b = β := hC₂H hx
        simp [f, this]
    have : ¬ (sSup S₁ > sInf S₂) := by
      simp [hS₁eq, hS₂eq]
    exact this (by simpa [S₁, S₂] using hb)

/-- Two nonempty sets admit a properly separating hyperplane exactly when projection onto
some normal has extended-real extrema satisfying `inf C₁ ≥ sup C₂` and `sup C₁ > inf C₂`. -/
theorem exists_hyperplaneSeparatesProperly_iff (n : Nat) (C₁ C₂ : Set (Fin n → Real))
    (hC₁ : C₁.Nonempty) (hC₂ : C₂.Nonempty) :
    (∃ H, HyperplaneSeparatesProperly n H C₁ C₂) ↔
      ∃ b : Fin n → Real,
        sInf ((fun x : Fin n → Real => ((x ⬝ᵥ b : Real) : EReal)) '' C₁) ≥
            sSup ((fun x : Fin n → Real => ((x ⬝ᵥ b : Real) : EReal)) '' C₂) ∧
          sSup ((fun x : Fin n → Real => ((x ⬝ᵥ b : Real) : EReal)) '' C₁) >
            sInf ((fun x : Fin n → Real => ((x ⬝ᵥ b : Real) : EReal)) '' C₂) := by
  constructor
  · rintro ⟨H, hsep⟩
    rcases hyperplaneSeparatesProperly_oriented n H C₁ C₂ hsep with
      ⟨b, β, hb0, hH, hC₁β, hC₂β, hnot⟩
    refine ⟨b, ?_, ?_⟩
    · exact sInf_ge_sSup_of_pointwise_bounds_EReal b β hC₁β hC₂β
    · have : sSup ((fun x : Fin n → Real => ((x ⬝ᵥ b : Real) : EReal)) '' C₁) >
          sInf ((fun x : Fin n → Real => ((x ⬝ᵥ b : Real) : EReal)) '' C₂) := by
        -- Convert properness into strict inequality on `sSup/sInf`.
        -- Use `hnot`, rewritten via `hH`, to match the expected level set.
        have hnot' : ¬ (C₁ ⊆ {x : Fin n → Real | x ⬝ᵥ b = β} ∧ C₂ ⊆ {x : Fin n → Real | x ⬝ᵥ b = β}) := by
          simpa [hH] using hnot
        exact
          sSup_gt_sInf_of_not_both_subset_levelset_EReal (hC₁ne := hC₁) (hC₂ne := hC₂) b β
            hC₁β hC₂β hnot'
      exact this
  · rintro ⟨b, ha, hb⟩
    exact exists_hyperplaneSeparatesProperly_of_EReal_inf_sup_conditions n C₁ C₂ hC₁ hC₂ b ha hb

/-- Two nonempty sets admit a strongly separating hyperplane exactly when the extended-real
infimum of the first set’s projection onto some normal exceeds the supremum of the second. -/
theorem exists_hyperplaneSeparatesStrongly_iff (n : Nat) (C₁ C₂ : Set (Fin n → Real))
    (hC₁ : C₁.Nonempty) (hC₂ : C₂.Nonempty) :
    (∃ H, HyperplaneSeparatesStrongly n H C₁ C₂) ↔
      ∃ b : Fin n → Real,
        sInf ((fun x : Fin n → Real => ((x ⬝ᵥ b : Real) : EReal)) '' C₁) >
          sSup ((fun x : Fin n → Real => ((x ⬝ᵥ b : Real) : EReal)) '' C₂) := by
  classical
  constructor
  · rintro ⟨H, hsep⟩
    rcases hsep with ⟨_, _, b, β, hb0, _, ε, hεpos, hcases⟩
    let B : Set (Fin n → Real) := {x | ‖x‖ ≤ (1 : Real)}
    have hcases' :
        ((C₁ + (ε • B) ⊆ {x : Fin n → Real | x ⬝ᵥ b < β} ∧
              C₂ + (ε • B) ⊆ {x : Fin n → Real | β < x ⬝ᵥ b}) ∨
          (C₂ + (ε • B) ⊆ {x : Fin n → Real | x ⬝ᵥ b < β} ∧
              C₁ + (ε • B) ⊆ {x : Fin n → Real | β < x ⬝ᵥ b})) := by
      simpa [B] using hcases
    have hOriented :
        ∃ (b' : Fin n → Real) (β' : Real),
          b' ≠ 0 ∧
            C₂ + (ε • B) ⊆ {x : Fin n → Real | x ⬝ᵥ b' < β'} ∧
              C₁ + (ε • B) ⊆ {x : Fin n → Real | β' < x ⬝ᵥ b'} := by
      cases hcases' with
      | inl h =>
          rcases h with ⟨hC₁lt, hC₂gt⟩
          refine ⟨-b, -β, neg_ne_zero.mpr hb0, ?_, ?_⟩
          · intro z hz
            have hz' : (β : Real) < z ⬝ᵥ b := hC₂gt hz
            have : z ⬝ᵥ (-b) < (-β : Real) := by
              have : -(z ⬝ᵥ b) < (-β : Real) := neg_lt_neg hz'
              simpa [dotProduct_neg] using this
            exact this
          · intro z hz
            have hz' : z ⬝ᵥ b < (β : Real) := hC₁lt hz
            have : (-β : Real) < z ⬝ᵥ (-b) := by
              have : (-β : Real) < -(z ⬝ᵥ b) := neg_lt_neg hz'
              simpa [dotProduct_neg] using this
            exact this
      | inr h =>
          rcases h with ⟨hC₂lt, hC₁gt⟩
          exact ⟨b, β, hb0, hC₂lt, hC₁gt⟩
    rcases hOriented with ⟨b', β', hb'0, hC₂lt, hC₁gt⟩
    rcases Function.ne_iff.mp hb'0 with ⟨j, hj⟩
    let a : Real := if 0 ≤ b' j then 1 else -1
    let v : Fin n → Real := Pi.single j a
    have hvB : v ∈ B := by
      have ha : ‖a‖ ≤ (1 : Real) := by
        by_cases h : 0 ≤ b' j <;> simp [a, h]
      have hvnorm : ‖v‖ = ‖a‖ := by
        simpa [v] using
          (Pi.norm_single (ι := Fin n) (G := fun _ : Fin n => Real) (i := j) (y := a))
      simpa [B, hvnorm] using ha
    have hvdot : v ⬝ᵥ b' = |b' j| := by
      have : v ⬝ᵥ b' = a * b' j := by simp [v]
      by_cases h : 0 ≤ b' j
      · have ha : a = 1 := by simp [a, h]
        simp [this, ha, abs_of_nonneg h]
      · have hneg : b' j < 0 := lt_of_not_ge h
        have ha : a = -1 := by simp [a, h]
        simp [this, ha, abs_of_neg hneg]
    let m : Real := ε * |b' j|
    have hmpos : 0 < m := by
      exact mul_pos hεpos (abs_pos.2 hj)
    have hC₁_strict : ∀ x ∈ C₁, β' + m < x ⬝ᵥ b' := by
      intro x hx
      have hnegvB : (-v) ∈ B := by simpa [B, norm_neg] using hvB
      have hmem_neg : (-(ε • v) : Fin n → Real) ∈ ε • B := by
        refine ⟨-v, hnegvB, by simp [smul_neg]⟩
      have hmem : x + (-(ε • v) : Fin n → Real) ∈ C₁ + (ε • B) := by
        exact ⟨x, hx, -(ε • v), hmem_neg, rfl⟩
      have hz : (β' : Real) < (x + (-(ε • v) : Fin n → Real)) ⬝ᵥ b' := hC₁gt hmem
      have hz' : (β' : Real) < x ⬝ᵥ b' - m := by
        simpa [m, dotProduct_add, smul_dotProduct, hvdot, sub_eq_add_neg] using hz
      linarith
    have hC₂_strict : ∀ y ∈ C₂, y ⬝ᵥ b' < β' - m := by
      intro y hy
      have hmem_pos : (ε • v : Fin n → Real) ∈ ε • B := ⟨v, hvB, rfl⟩
      have hmem : y + (ε • v : Fin n → Real) ∈ C₂ + (ε • B) := by
        exact ⟨y, hy, (ε • v), hmem_pos, rfl⟩
      have hz : (y + (ε • v : Fin n → Real)) ⬝ᵥ b' < (β' : Real) := hC₂lt hmem
      have hz' : y ⬝ᵥ b' + m < (β' : Real) := by
        simpa [m, dotProduct_add, smul_dotProduct, hvdot] using hz
      linarith
    have hInf :
        ((β' + m : Real) : EReal) ≤
          sInf ((fun x : Fin n → Real => ((x ⬝ᵥ b' : Real) : EReal)) '' C₁) := by
      refine le_sInf ?_
      rintro _ ⟨x, hx, rfl⟩
      exact EReal.coe_le_coe_iff.2 (le_of_lt (hC₁_strict x hx))
    have hSup :
        sSup ((fun x : Fin n → Real => ((x ⬝ᵥ b' : Real) : EReal)) '' C₂) ≤
          ((β' - m : Real) : EReal) := by
      refine sSup_le ?_
      rintro _ ⟨y, hy, rfl⟩
      exact EReal.coe_le_coe_iff.2 (le_of_lt (hC₂_strict y hy))
    have hmid : ((β' - m : Real) : EReal) < ((β' + m : Real) : EReal) := by
      exact EReal.coe_lt_coe_iff.2 (by linarith [hmpos])
    have : sSup ((fun x : Fin n → Real => ((x ⬝ᵥ b' : Real) : EReal)) '' C₂) <
        sInf ((fun x : Fin n → Real => ((x ⬝ᵥ b' : Real) : EReal)) '' C₁) :=
      lt_of_lt_of_le (lt_of_le_of_lt hSup hmid) hInf
    exact ⟨b', by simpa [gt_iff_lt] using this⟩
  · rintro ⟨b, hab⟩
    let f : (Fin n → Real) → EReal := fun x => ((x ⬝ᵥ b : Real) : EReal)
    let S₁ : Set EReal := f '' C₁
    let S₂ : Set EReal := f '' C₂
    have hab' : sSup S₂ < sInf S₁ := (gt_iff_lt).1 hab
    have hb0 : b ≠ 0 := by
      intro hb0
      have hS₁ : S₁ = {(0 : EReal)} := by
        simpa [S₁, f, hb0] using (hC₁.image_const (0 : EReal))
      have hS₂ : S₂ = {(0 : EReal)} := by
        simpa [S₂, f, hb0] using (hC₂.image_const (0 : EReal))
      have habS : sInf S₁ > sSup S₂ := by
        simpa [S₁, S₂, f] using hab
      have habS' := habS
      simp [hS₁, hS₂] at habS'
    rcases hC₁ with ⟨x₀, hx₀⟩
    rcases hC₂ with ⟨y₀, hy₀⟩
    have hS₂_not_bot : sSup S₂ ≠ (⊥ : EReal) := by
      have hyMem : f y₀ ∈ S₂ := ⟨y₀, hy₀, rfl⟩
      have hbotlt : (⊥ : EReal) < f y₀ := by simp [f]
      have : (⊥ : EReal) < sSup S₂ := lt_of_lt_of_le hbotlt (le_sSup hyMem)
      exact ne_of_gt ((gt_iff_lt).2 this)
    have hS₁_not_top : sInf S₁ ≠ (⊤ : EReal) := by
      have hxMem : f x₀ ∈ S₁ := ⟨x₀, hx₀, rfl⟩
      have : sInf S₁ ≤ f x₀ := sInf_le hxMem
      have : sInf S₁ < ⊤ := lt_of_le_of_lt this (by simp [f])
      exact ne_of_lt this
    have hS₂_not_top : sSup S₂ ≠ (⊤ : EReal) := by
      intro htop
      have hab'' := hab'
      simp [htop] at hab''
    have hS₁_not_bot : sInf S₁ ≠ (⊥ : EReal) := by
      have : (⊥ : EReal) < sSup S₂ := by
        -- from nonemptiness of `C₂`
        have hyMem : f y₀ ∈ S₂ := ⟨y₀, hy₀, rfl⟩
        exact lt_of_lt_of_le (by simp [f]) (le_sSup hyMem)
      have : (⊥ : EReal) < sInf S₁ := lt_trans this hab'
      exact ne_of_gt ((gt_iff_lt).2 this)
    lift sSup S₂ to Real using ⟨hS₂_not_top, hS₂_not_bot⟩ with α₂ hα₂
    lift sInf S₁ to Real using ⟨hS₁_not_top, hS₁_not_bot⟩ with α₁ hα₁
    have hα₂E : (α₂ : EReal) = sSup S₂ := by simpa using hα₂
    have hα₁E : (α₁ : EReal) = sInf S₁ := by simpa using hα₁
    have hαlt : α₂ < α₁ := by
      have : (α₂ : EReal) < (α₁ : EReal) := by
        simpa [hα₂E, hα₁E] using hab'
      exact EReal.coe_lt_coe_iff.1 this
    let β : Real := (α₁ + α₂) / 2
    let B : Set (Fin n → Real) := {x | ‖x‖ ≤ (1 : Real)}
    let M : Real := ∑ i : Fin n, |b i|
    let K : Real := M + 1
    let δ : Real := (α₁ - α₂) / 4
    let ε : Real := δ / K
    have hKpos : 0 < K := by
      have hMnonneg : 0 ≤ M := by
        exact Finset.sum_nonneg (fun _ _ => abs_nonneg _)
      linarith [hMnonneg]
    have hδpos : 0 < δ := by
      have : 0 < α₁ - α₂ := sub_pos.2 hαlt
      exact div_pos this (by positivity)
    have hεpos : 0 < ε := by
      exact div_pos hδpos hKpos
    have hMK : M ≤ K := by linarith
    have abs_dotProduct_le (v : Fin n → Real) (hv : ‖v‖ ≤ (1 : Real)) : |v ⬝ᵥ b| ≤ M := by
      classical
      have hv' : ∀ i : Fin n, |v i| ≤ (1 : Real) := by
        have hv'' :
            ∀ i : Fin n, ‖v i‖ ≤ (1 : Real) :=
          (pi_norm_le_iff_of_nonneg (x := v) (r := (1 : Real)) (by positivity)).1 hv
        intro i
        simpa [Real.norm_eq_abs] using hv'' i
      have hsum :
          |∑ i : Fin n, v i * b i| ≤ ∑ i : Fin n, |v i * b i| := by
        simpa using (Finset.abs_sum_le_sum_abs (f := fun i : Fin n => v i * b i) Finset.univ)
      calc
        |v ⬝ᵥ b| = |∑ i : Fin n, v i * b i| := by simp [dotProduct]
        _ ≤ ∑ i : Fin n, |v i * b i| := hsum
        _ = ∑ i : Fin n, |v i| * |b i| := by simp [abs_mul]
        _ ≤ ∑ i : Fin n, |b i| := by
            refine Finset.sum_le_sum ?_
            intro i _
            have : |v i| * |b i| ≤ (1 : Real) * |b i| :=
              mul_le_mul_of_nonneg_right (hv' i) (abs_nonneg (b i))
            simpa [one_mul] using this
    have hεK : ε * K = δ := by
      have hKne : K ≠ 0 := ne_of_gt hKpos
      -- `ε = δ / K`.
      simp [ε, div_eq_mul_inv, hKne]
    have hεM : ε * M ≤ δ := by
      have hεnonneg : 0 ≤ ε := le_of_lt hεpos
      have : ε * M ≤ ε * K := mul_le_mul_of_nonneg_left hMK hεnonneg
      simpa [hεK] using this
    have hx_ge (x : Fin n → Real) (hx : x ∈ C₁) : α₁ ≤ x ⬝ᵥ b := by
      have hxMem : f x ∈ S₁ := ⟨x, hx, rfl⟩
      have : sInf S₁ ≤ f x := sInf_le hxMem
      have : (α₁ : EReal) ≤ ((x ⬝ᵥ b : Real) : EReal) := by simpa [f, hα₁E] using this
      exact EReal.coe_le_coe_iff.1 this
    have hy_le (y : Fin n → Real) (hy : y ∈ C₂) : y ⬝ᵥ b ≤ α₂ := by
      have hyMem : f y ∈ S₂ := ⟨y, hy, rfl⟩
      have : f y ≤ sSup S₂ := le_sSup hyMem
      have : ((y ⬝ᵥ b : Real) : EReal) ≤ (α₂ : EReal) := by simpa [f, hα₂E] using this
      exact EReal.coe_le_coe_iff.1 this
    have hC₁β : C₁ + (ε • B) ⊆ {x : Fin n → Real | β < x ⬝ᵥ b} := by
      intro z hz
      rcases hz with ⟨x, hx, u, hu, rfl⟩
      rcases hu with ⟨v, hvB, rfl⟩
      have hvnorm : ‖v‖ ≤ (1 : Real) := by simpa [B] using hvB
      have hvb : |v ⬝ᵥ b| ≤ M := abs_dotProduct_le v hvnorm
      have habs : |(ε • v : Fin n → Real) ⬝ᵥ b| ≤ δ := by
        have : |(ε • v : Fin n → Real) ⬝ᵥ b| = ε * |v ⬝ᵥ b| := by
          simp [smul_dotProduct, abs_of_pos hεpos, abs_mul]
        have : |(ε • v : Fin n → Real) ⬝ᵥ b| ≤ ε * M := by
          have hεnonneg : 0 ≤ ε := le_of_lt hεpos
          exact this.le.trans (mul_le_mul_of_nonneg_left hvb hεnonneg)
        exact this.trans hεM
      have hpert : -(δ : Real) ≤ (ε • v : Fin n → Real) ⬝ᵥ b :=
        (abs_le.mp habs).1
      have hβlt : β < α₁ - δ := by
        simp [β, δ]
        linarith [hαlt]
      have : β < x ⬝ᵥ b + (ε • v : Fin n → Real) ⬝ᵥ b := by
        have hxge : α₁ ≤ x ⬝ᵥ b := hx_ge x hx
        have : α₁ - δ ≤ x ⬝ᵥ b + (ε • v : Fin n → Real) ⬝ᵥ b := by linarith
        exact lt_of_lt_of_le hβlt this
      simpa [dotProduct_add] using this
    have hC₂β : C₂ + (ε • B) ⊆ {x : Fin n → Real | x ⬝ᵥ b < β} := by
      intro z hz
      rcases hz with ⟨y, hy, u, hu, rfl⟩
      rcases hu with ⟨v, hvB, rfl⟩
      have hvnorm : ‖v‖ ≤ (1 : Real) := by simpa [B] using hvB
      have hvb : |v ⬝ᵥ b| ≤ M := abs_dotProduct_le v hvnorm
      have habs : |(ε • v : Fin n → Real) ⬝ᵥ b| ≤ δ := by
        have : |(ε • v : Fin n → Real) ⬝ᵥ b| = ε * |v ⬝ᵥ b| := by
          simp [smul_dotProduct, abs_of_pos hεpos, abs_mul]
        have : |(ε • v : Fin n → Real) ⬝ᵥ b| ≤ ε * M := by
          have hεnonneg : 0 ≤ ε := le_of_lt hεpos
          exact this.le.trans (mul_le_mul_of_nonneg_left hvb hεnonneg)
        exact this.trans hεM
      have hpert : (ε • v : Fin n → Real) ⬝ᵥ b ≤ δ :=
        (abs_le.mp habs).2
      have hβgt : α₂ + δ < β := by
        simp [β, δ]
        linarith [hαlt]
      have : y ⬝ᵥ b + (ε • v : Fin n → Real) ⬝ᵥ b < β := by
        have hyle : y ⬝ᵥ b ≤ α₂ := hy_le y hy
        have : y ⬝ᵥ b + (ε • v : Fin n → Real) ⬝ᵥ b ≤ α₂ + δ := by linarith
        exact lt_of_le_of_lt this hβgt
      simpa [dotProduct_add] using this
    refine ⟨{x : Fin n → Real | x ⬝ᵥ b = β}, ?_⟩
    refine ⟨⟨x₀, hx₀⟩, ⟨y₀, hy₀⟩, b, β, hb0, rfl, ε, hεpos, ?_⟩
    simpa [B] using Or.inr ⟨hC₂β, hC₁β⟩

namespace Convex

/-- A relatively open convex set in real coordinate space has a strict separator in the
quotient from any point in the affine span of its image outside the image itself. -/
theorem exists_quotient_strictSeparator_of_mem_affineSpan
    (n : Nat) (C : Set (Fin n → ℝ)) (D : Submodule ℝ (Fin n → ℝ))
    (hCne : C.Nonempty) (hCconv : Convex ℝ C)
    (hCrelopen :
      ∃ U : Set (Fin n → ℝ), IsOpen U ∧ C = U ∩ (affineSpan ℝ C : Set (Fin n → ℝ)))
    {m0 : Fin n → ℝ}
    (hq0S : D.mkQ m0 ∉ (D.mkQ '' C)) (hq0A : D.mkQ m0 ∈ affineSpan ℝ (D.mkQ '' C)) :
    ∃ f : StrongDual ℝ ((Fin n → ℝ) ⧸ D), ∀ c ∈ C, f (D.mkQ c) < f (D.mkQ m0) := by
  classical
  let Q := (Fin n → ℝ) ⧸ D
  let π : (Fin n → ℝ) →ₗ[ℝ] Q := D.mkQ
  let q0 : Q := π m0
  let S : Set Q := π '' C
  obtain ⟨c0, hc0⟩ := hCne
  let s0 : Q := π c0
  let A : AffineSubspace ℝ Q := affineSpan ℝ S
  let A0 : AffineSubspace ℝ (Fin n → ℝ) := affineSpan ℝ C
  let V0 := A0.direction
  let V := V0.map π
  have hmap : A0.map π.toAffineMap = A := AffineSubspace.map_span π.toAffineMap C
  have hdir : A.direction = V := by
    rw [← hmap]
    exact AffineSubspace.map_direction π.toAffineMap A0
  have hs0A : s0 ∈ A := subset_affineSpan ℝ S ⟨c0, hc0, rfl⟩
  have hv0mem : q0 - s0 ∈ V := by
    rw [← hdir]
    exact AffineSubspace.vsub_mem_direction (show q0 ∈ A from hq0A) hs0A
  let v0 : V := ⟨q0 - s0, hv0mem⟩
  -- Translate to the direction of the affine span, then take the open quotient image.
  let O0 : Set V0 := {v | (v : Fin n → ℝ) + c0 ∈ C}
  have hO0open : IsOpen O0 := isOpen_translate_in_direction_of_relOpen hCrelopen hc0
  have hO0conv : Convex ℝ O0 :=
    (hCconv.translate_preimage_left c0).linear_preimage V0.subtype
  let g : V0 →ₗ[ℝ] V :=
    (π.comp V0.subtype).codRestrict V (fun v => ⟨(v : Fin n → ℝ), v.2, rfl⟩)
  let T : Set V := g '' O0
  have hTopen : IsOpen T := (Submodule.isOpenMap_mkQ_restrict V0 D) O0 hO0open
  have hv0not : v0 ∉ T := by
    rintro ⟨v, hv, heq⟩
    have hvq : π (v : Fin n → ℝ) = q0 - s0 :=
      congrArg (fun w : V => (w : Q)) heq
    apply hq0S
    refine ⟨(v : Fin n → ℝ) + c0, hv, ?_⟩
    change π ((v : Fin n → ℝ) + c0) = q0
    rw [map_add, hvq, show π c0 = s0 from rfl, sub_add_cancel]
  obtain ⟨fV, hfV⟩ := geometric_hahn_banach_open_point (hO0conv.linear_image g) hTopen hv0not
  -- Extend the separator to the whole quotient and undo the translation.
  obtain ⟨gQ, hgQ⟩ := fV.toLinearMap.exists_extend
  let f : StrongDual ℝ Q := ⟨gQ, IsModuleTopology.continuous_of_linearMap gQ⟩
  have hcomp (w : V) : f (w : Q) = fV w :=
    congrArg (fun h : V →ₗ[ℝ] ℝ => h w) hgQ
  refine ⟨f, fun c hc => ?_⟩
  have hsub : c - c0 ∈ V0 :=
    AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ C hc) (subset_affineSpan ℝ C hc0)
  let v : V0 := ⟨c - c0, hsub⟩
  have hv : v ∈ O0 := by
    change c - c0 + c0 ∈ C
    rwa [sub_add_cancel]
  have hlt : f (g v : Q) < f (v0 : Q) := by
    rw [hcomp, hcomp]
    exact hfV (g v) ⟨v, hv, rfl⟩
  have htranslate : (g v : Q) + s0 = π c := by
    change π (c - c0) + π c0 = π c
    rw [← map_add, sub_add_cancel]
  have htranslate0 : (v0 : Q) + s0 = q0 := sub_add_cancel _ _
  change f (π c) < f q0
  rw [← htranslate, ← htranslate0, map_add, map_add]
  exact add_lt_add_left hlt _

/-- A relatively open convex set disjoint from an affine subspace is strictly separated
from its quotient point by a continuous linear functional on the quotient by its direction. -/
theorem exists_quotient_strictSeparator_of_disjoint_affine
    (n : Nat) (C : Set (Fin n → ℝ)) (M : AffineSubspace ℝ (Fin n → ℝ))
    (hCne : C.Nonempty) (hCconv : Convex ℝ C)
    (hCrelopen :
      ∃ U : Set (Fin n → ℝ), IsOpen U ∧ C = U ∩ (affineSpan ℝ C : Set (Fin n → ℝ)))
    {m0 : Fin n → ℝ} (hm0 : m0 ∈ M) (hCM : Disjoint C (M : Set (Fin n → ℝ))) :
    ∃ f : StrongDual ℝ ((Fin n → ℝ) ⧸ M.direction),
      (∀ c ∈ C, f (M.direction.mkQ c) < f (M.direction.mkQ m0)) ∨
        (∀ c ∈ C, f (M.direction.mkQ m0) < f (M.direction.mkQ c)) := by
  let S := M.direction.mkQ '' C
  have hq0S : M.direction.mkQ m0 ∉ S := quotient_point_not_mem_image_of_disjoint M hm0 hCM
  by_cases hq0A : M.direction.mkQ m0 ∈ affineSpan ℝ S
  · obtain ⟨f, hf⟩ :=
      exists_quotient_strictSeparator_of_mem_affineSpan n C M.direction hCne hCconv hCrelopen
        hq0S hq0A
    exact ⟨f, Or.inl hf⟩
  · obtain ⟨f, hf⟩ :=
      exists_strictSep_point_of_not_mem_affineSpan (hCne.image M.direction.mkQ) hq0A
    exact ⟨f, Or.inl (fun c hc => hf _ ⟨c, hc, rfl⟩)⟩

/-- A nonempty relatively open convex set disjoint from a nonempty affine subspace of real
coordinate space lies in one of the open half-spaces of a hyperplane containing the subspace.
The hyperplane is a dot-product level set with a nonzero normal. -/
theorem exists_hyperplane_contains_affine_of_relOpen
    (n : Nat) (C : Set (Fin n → Real)) (M : AffineSubspace Real (Fin n → Real))
    (hCne : C.Nonempty) (hCconv : Convex Real C)
    (hCrelopen :
      ∃ U : Set (Fin n → Real), IsOpen U ∧ C = U ∩ (affineSpan Real C : Set (Fin n → Real)))
    (hMne : (M : Set (Fin n → Real)).Nonempty) (hCM : Disjoint C (M : Set (Fin n → Real))) :
    ∃ H : Set (Fin n → Real),
      (M : Set (Fin n → Real)) ⊆ H ∧
        ∃ (b : Fin n → Real) (β : Real),
          b ≠ 0 ∧
            H = {x : Fin n → Real | x ⬝ᵥ b = β} ∧
              (C ⊆ {x : Fin n → Real | x ⬝ᵥ b < β} ∨
                C ⊆ {x : Fin n → Real | β < x ⬝ᵥ b}) := by
  obtain ⟨m0, hm0⟩ := hMne
  let D := M.direction
  let Q := (Fin n → ℝ) ⧸ D
  let π : (Fin n → ℝ) →ₗ[ℝ] Q := D.mkQ
  let πL : (Fin n → ℝ) →L[ℝ] Q := ⟨π, π.continuous_of_finiteDimensional⟩
  obtain ⟨f, hf⟩ :=
    exists_quotient_strictSeparator_of_disjoint_affine n C M hCne hCconv hCrelopen hm0 hCM
  let g : StrongDual ℝ (Fin n → ℝ) := f.comp πL
  let b : Fin n → ℝ := fun i => g (Pi.single i 1)
  have hg (x : Fin n → ℝ) : g x = x ⬝ᵥ b := g.apply_eq_dotProduct_single x
  have hsep : (∀ c ∈ C, g c < g m0) ∨ (∀ c ∈ C, g m0 < g c) := hf
  have hg_ne : g ≠ 0 := by
    intro hzero
    obtain ⟨c, hc⟩ := hCne
    rcases hsep with hlt | hgt
    · have h := hlt c hc
      rw [hzero] at h
      exact (lt_irrefl _ h)
    · have h := hgt c hc
      rw [hzero] at h
      exact (lt_irrefl _ h)
  have hb_ne : b ≠ 0 := by
    intro hb
    apply hg_ne
    apply ContinuousLinearMap.ext
    intro x
    simp only [hg x, hb, dotProduct_zero, zero_apply]
  refine ⟨{x | x ⬝ᵥ b = g m0}, ?_, b, g m0, hb_ne, rfl, ?_⟩
  · intro m hm
    have hquot : M.direction.mkQ m ∈ M.direction.mkQ '' (M : Set (Fin n → ℝ)) :=
      ⟨m, hm, rfl⟩
    rw [M.image_direction_mkQ_eq_singleton hm0, Set.mem_singleton_iff] at hquot
    change m ⬝ᵥ b = g m0
    rw [← hg]
    exact congrArg (fun q : Q => f q) hquot
  · rcases hsep with hlt | hgt
    · left
      intro c hc
      change c ⬝ᵥ b < g m0
      rw [← hg]
      exact hlt c hc
    · right
      intro c hc
      change g m0 < c ⬝ᵥ b
      rw [← hg]
      exact hgt c hc

end Convex

/-- Proper separation implies `0` is not in the intrinsic interior of the Minkowski difference. -/
theorem zero_notMem_intrinsicInterior_sub_of_properSeparation (n : Nat)
    (C₁ C₂ : Set (Fin n → Real)) (hC₁ne : C₁.Nonempty) (hC₂ne : C₂.Nonempty) :
    (∃ H, HyperplaneSeparatesProperly n H C₁ C₂) →
      (0 : Fin n → Real) ∉ intrinsicInterior Real (C₁ - C₂) := by
  classical
  rintro ⟨H, hsep⟩
  rcases hyperplaneSeparatesProperly_oriented n H C₁ C₂ hsep with
    ⟨b, β, _hb0, hH, hC₁β, hC₂β, hnot⟩
  let C : Set (Fin n → Real) := C₁ - C₂
  have hCsub : C ⊆ {x : Fin n → Real | 0 ≤ x ⬝ᵥ b} := by
    intro x hx
    rcases hx with ⟨x1, hx1, x2, hx2, rfl⟩
    have hx1' : β ≤ x1 ⬝ᵥ b := hC₁β x1 hx1
    have hx2' : x2 ⬝ᵥ b ≤ β := hC₂β x2 hx2
    have hx2_le_x1 : x2 ⬝ᵥ b ≤ x1 ⬝ᵥ b := le_trans hx2' hx1'
    have : 0 ≤ x1 ⬝ᵥ b - x2 ⬝ᵥ b := sub_nonneg.mpr hx2_le_x1
    simpa [C, sub_dotProduct] using this
  have hexistsPos : ∃ w ∈ C, 0 < w ⬝ᵥ b := by
    have hnot' :
        ¬ (C₁ ⊆ {x : Fin n → Real | x ⬝ᵥ b = β} ∧
            C₂ ⊆ {x : Fin n → Real | x ⬝ᵥ b = β}) := by
      simpa [hH] using hnot
    rcases hC₁ne with ⟨x1₀, hx1₀⟩
    rcases hC₂ne with ⟨x2₀, hx2₀⟩
    by_cases hC₁H : C₁ ⊆ {x : Fin n → Real | x ⬝ᵥ b = β}
    · have hC₂H : ¬ C₂ ⊆ {x : Fin n → Real | x ⬝ᵥ b = β} := by
        intro hC₂H
        exact hnot' ⟨hC₁H, hC₂H⟩
      rcases (Set.not_subset.mp hC₂H) with ⟨x2, hx2, hx2not⟩
      have hx2ne : x2 ⬝ᵥ b ≠ β := by simpa using hx2not
      have hx2lt : x2 ⬝ᵥ b < β :=
        lt_of_le_of_ne (hC₂β x2 hx2) (by simpa [eq_comm] using hx2ne)
      refine ⟨x1₀ - x2, ⟨x1₀, hx1₀, x2, hx2, rfl⟩, ?_⟩
      have hx1ge : β ≤ x1₀ ⬝ᵥ b := hC₁β x1₀ hx1₀
      have hx2lt' : x2 ⬝ᵥ b < x1₀ ⬝ᵥ b := lt_of_lt_of_le hx2lt hx1ge
      have : 0 < x1₀ ⬝ᵥ b - x2 ⬝ᵥ b := sub_pos.mpr hx2lt'
      simpa [sub_dotProduct] using this
    · rcases (Set.not_subset.mp hC₁H) with ⟨x1, hx1, hx1not⟩
      have hx1ne : x1 ⬝ᵥ b ≠ β := by simpa using hx1not
      have hx1gt : β < x1 ⬝ᵥ b :=
        lt_of_le_of_ne (hC₁β x1 hx1) (by simpa using hx1ne.symm)
      refine ⟨x1 - x2₀, ⟨x1, hx1, x2₀, hx2₀, rfl⟩, ?_⟩
      have hx2le : x2₀ ⬝ᵥ b ≤ β := hC₂β x2₀ hx2₀
      have hx2lt : x2₀ ⬝ᵥ b < x1 ⬝ᵥ b := lt_of_le_of_lt hx2le hx1gt
      have : 0 < x1 ⬝ᵥ b - x2₀ ⬝ᵥ b := sub_pos.mpr hx2lt
      simpa [sub_dotProduct] using this
  intro h0
  rcases hexistsPos with ⟨w, hwC, hwpos⟩
  let A : AffineSubspace Real (Fin n → Real) := affineSpan Real C
  let sA : Set A := ((↑) : A → (Fin n → Real)) ⁻¹' C
  rcases (mem_intrinsicInterior.mp h0) with ⟨y0, hy0, hy0eq⟩
  have hy0eq' : (y0 : Fin n → Real) = 0 := hy0eq
  have h0A : (0 : Fin n → Real) ∈ (A : Set (Fin n → Real)) := by
    simpa [A, hy0eq'] using (y0.property)
  have hwA : w ∈ (A : Set (Fin n → Real)) := subset_affineSpan (k := Real) (s := C) hwC
  have hsA_nhds : sA ∈ nhds y0 := (mem_interior_iff_mem_nhds).1 hy0
  rcases (Metric.mem_nhds_iff.1 hsA_nhds) with ⟨ε, hε, hball⟩
  have hw_ne0 : w ≠ (0 : Fin n → Real) := by
    intro hw0
    simpa [hw0] using hwpos.ne'
  have hnormw_pos : 0 < ‖w‖ := norm_pos_iff.2 hw_ne0
  let t : Real := ε / (2 * ‖w‖)
  have htpos : 0 < t := by
    have hden : 0 < 2 * ‖w‖ := by nlinarith [hnormw_pos]
    exact div_pos hε hden
  have ht_lt : ‖(-t) • w‖ < ε := by
    have hwne : (‖w‖ : Real) ≠ 0 := ne_of_gt hnormw_pos
    have hmul : t * ‖w‖ = ε / 2 := by
      -- `(ε / (2‖w‖)) * ‖w‖ = ε/2`
      dsimp [t]
      calc
        (ε / (2 * ‖w‖)) * ‖w‖ = (ε * ‖w‖) / (2 * ‖w‖) := by
          simp [div_mul_eq_mul_div]
        _ = ε / 2 := by
          simpa [mul_assoc] using (mul_div_mul_right ε (2 : Real) hwne)
    calc
      ‖(-t) • w‖ = |(-t)| * ‖w‖ := by simp [norm_smul, Real.norm_eq_abs]
      _ = t * ‖w‖ := by simp [abs_neg, abs_of_pos htpos]
      _ = ε / 2 := hmul
      _ < ε := by linarith [hε]
  have hw_dir : w ∈ A.direction := by
    have : w -ᵥ (0 : Fin n → Real) ∈ A.direction := AffineSubspace.vsub_mem_direction hwA h0A
    simpa [vsub_eq_sub] using this
  have ht_dir : (-t) • w ∈ A.direction := A.direction.smul_mem (-t) hw_dir
  have htA : (-t) • w ∈ (A : Set (Fin n → Real)) := by
    have : (-t) • w +ᵥ (0 : Fin n → Real) ∈ A :=
      AffineSubspace.vadd_mem_of_mem_direction (s := A) ht_dir h0A
    simpa using this
  let z0 : A := ⟨(-t) • w, htA⟩
  have hz0_ball : z0 ∈ Metric.ball y0 ε := by
    have hz0_dist : dist z0 y0 < ε := by
      -- `dist` on `A` is induced by coercion to the ambient space.
      change dist (z0 : Fin n → Real) (y0 : Fin n → Real) < ε
      simpa [z0, hy0eq', dist_zero_right] using ht_lt
    simpa [Metric.ball] using! hz0_dist
  have hz0_mem : z0 ∈ sA := hball hz0_ball
  have hz0C : (z0 : Fin n → Real) ∈ C := by
    simpa [sA] using hz0_mem
  have hz0_nonneg : 0 ≤ (z0 : Fin n → Real) ⬝ᵥ b := hCsub hz0C
  have hz0_neg : (z0 : Fin n → Real) ⬝ᵥ b < 0 := by
    have htneg : (-t) < 0 := neg_neg_of_pos htpos
    have hdot : ((-t) • w) ⬝ᵥ b = (-t) * (w ⬝ᵥ b) := by
      simp [smul_dotProduct]
    have : (-t) * (w ⬝ᵥ b) < 0 := mul_neg_of_neg_of_pos htneg hwpos
    simpa [z0, hdot] using this
  exact (not_lt_of_ge hz0_nonneg) hz0_neg

/-- Two nonempty convex sets admit a properly separating hyperplane when zero lies outside
the intrinsic interior of their Minkowski difference. -/
theorem exists_properSeparation_of_zero_notMem_intrinsicInterior_sub (n : Nat)
    (C₁ C₂ : Set (Fin n → Real)) (hC₁ne : C₁.Nonempty) (hC₂ne : C₂.Nonempty)
    (hC₁conv : Convex Real C₁) (hC₂conv : Convex Real C₂) :
    (0 : Fin n → Real) ∉ intrinsicInterior Real (C₁ - C₂) →
      ∃ H, HyperplaneSeparatesProperly n H C₁ C₂ := by
  classical
  intro h0not
  let C : Set (Fin n → Real) := C₁ - C₂
  let C0 : Set (Fin n → Real) := intrinsicInterior Real C
  let M : AffineSubspace Real (Fin n → Real) := affineSpan Real ({(0 : Fin n → Real)} : Set (Fin n → Real))
  have hCne : C.Nonempty := by
    rcases hC₁ne with ⟨x1, hx1⟩
    rcases hC₂ne with ⟨x2, hx2⟩
    refine ⟨x1 - x2, ⟨x1, hx1, x2, hx2, rfl⟩⟩
  have hCconv : Convex Real C := hC₁conv.sub hC₂conv
  have hC0ne : C0.Nonempty := Set.Nonempty.intrinsicInterior hCconv hCne
  have hC0conv : Convex Real C0 := hCconv.intrinsicInterior
  have hC0relopen :
      ∃ U : Set (Fin n → Real), IsOpen U ∧
        C0 = U ∩ (affineSpan Real C0 : Set (Fin n → Real)) := by
    rcases exists_isOpen_intrinsicInterior_eq_inter_affineSpan Real C with ⟨U, hUopen, hEq⟩
    have haff :
        affineSpan Real (intrinsicInterior Real C) = affineSpan Real C :=
      hCconv.affineSpan_intrinsicInterior
    refine ⟨U, hUopen, ?_⟩
    simpa [C0, haff.symm] using hEq
  have hMne : (M : Set (Fin n → Real)).Nonempty := by
    refine ⟨0, by simp [M]⟩
  have hCM : Disjoint C0 (M : Set (Fin n → Real)) := by
    refine Set.disjoint_left.2 ?_
    intro x hxC0 hxM
    have hx0 : x = (0 : Fin n → Real) := by simpa [M] using hxM
    subst hx0
    simpa [C0, C] using h0not hxC0
  rcases
      Convex.exists_hyperplane_contains_affine_of_relOpen n C0 M hC0ne hC0conv hC0relopen
        hMne hCM with
    ⟨H, hMH, b, β, _hb0, hH, hcases⟩
  have hβ : β = 0 := by
    have h0M : (0 : Fin n → Real) ∈ M := by simp [M]
    have h0H : (0 : Fin n → Real) ∈ H := hMH h0M
    have : (0 : Fin n → Real) ⬝ᵥ b = β := by simpa [hH] using h0H
    simpa using this.symm
  subst hβ
  have hexists_bpos : ∃ b' : Fin n → Real, ∀ x ∈ C0, 0 < x ⬝ᵥ b' := by
    rcases hcases with hlt | hgt
    · refine ⟨-b, ?_⟩
      intro x hx
      have : x ⬝ᵥ b < 0 := hlt hx
      have : 0 < -(x ⬝ᵥ b) := by simpa using (neg_pos.mpr this)
      simpa [dotProduct_neg] using this
    · refine ⟨b, ?_⟩
      intro x hx
      exact hgt hx
  rcases hexists_bpos with ⟨b', hb'pos⟩
  have hclosure : closure C ⊆ closure C0 := hCconv.closure_intrinsicInterior.ge
  have hC_closure : C ⊆ closure C0 := by
    intro x hx
    exact hclosure (subset_closure hx)
  have hclosedHalf : IsClosed {x : Fin n → Real | 0 ≤ x ⬝ᵥ b'} := by
    have hcont : Continuous fun x : Fin n → Real => x ⬝ᵥ b' := by
      simpa using
        (Continuous.dotProduct (A := fun x : Fin n → Real => x) (B := fun _ => b') continuous_id
          continuous_const)
    have : IsClosed ((fun x : Fin n → Real => x ⬝ᵥ b') ⁻¹' Set.Ici (0 : Real)) :=
      isClosed_Ici.preimage hcont
    simpa [Set.preimage, Set.Ici] using this
  have hclosureHalf : closure C0 ⊆ {x : Fin n → Real | 0 ≤ x ⬝ᵥ b'} :=
    closure_minimal (by
      intro x hx
      exact le_of_lt (hb'pos x hx)) hclosedHalf
  have hCnonneg : ∀ x ∈ C, 0 ≤ x ⬝ᵥ b' := by
    intro x hx
    exact hclosureHalf (hC_closure hx)
  let f : (Fin n → Real) → EReal := fun x => ((x ⬝ᵥ b' : Real) : EReal)
  have ha : sInf (f '' C₁) ≥ sSup (f '' C₂) := by
    have hSup_le : ∀ x1 ∈ C₁, sSup (f '' C₂) ≤ f x1 := by
      intro x1 hx1
      refine sSup_le ?_
      rintro _ ⟨x2, hx2, rfl⟩
      have hx : 0 ≤ (x1 - x2) ⬝ᵥ b' :=
        hCnonneg (x1 - x2) ⟨x1, hx1, x2, hx2, rfl⟩
      have hx' : x2 ⬝ᵥ b' ≤ x1 ⬝ᵥ b' := by
        have : 0 ≤ x1 ⬝ᵥ b' - x2 ⬝ᵥ b' := by
          simpa [sub_dotProduct] using hx
        exact sub_nonneg.mp this
      exact (EReal.coe_le_coe_iff.2 hx')
    have : sSup (f '' C₂) ≤ sInf (f '' C₁) := by
      refine le_sInf ?_
      rintro _ ⟨x1, hx1, rfl⟩
      exact hSup_le x1 hx1
    exact this
  have hb : sSup (f '' C₁) > sInf (f '' C₂) := by
    rcases hC0ne with ⟨x, hxC0⟩
    have hxpos : 0 < x ⬝ᵥ b' := hb'pos x hxC0
    have hxC : x ∈ C := (intrinsicInterior_subset (𝕜 := Real) (s := C)) hxC0
    rcases hxC with ⟨x1, hx1, x2, hx2, rfl⟩
    have hxlt : x2 ⬝ᵥ b' < x1 ⬝ᵥ b' := by
      have : 0 < x1 ⬝ᵥ b' - x2 ⬝ᵥ b' := by
        simpa [sub_dotProduct] using hxpos
      exact sub_pos.mp this
    have hxlt' : f x2 < f x1 := EReal.coe_lt_coe_iff.2 hxlt
    have hx1mem : f x1 ∈ f '' C₁ := ⟨x1, hx1, rfl⟩
    have hx2mem : f x2 ∈ f '' C₂ := ⟨x2, hx2, rfl⟩
    have hsInf_le : sInf (f '' C₂) ≤ f x2 := sInf_le hx2mem
    have hlt : sInf (f '' C₂) < f x1 := lt_of_le_of_lt hsInf_le hxlt'
    have : sInf (f '' C₂) < sSup (f '' C₁) := lt_of_lt_of_le hlt (le_sSup hx1mem)
    simpa [gt_iff_lt] using this
  exact
    exists_hyperplaneSeparatesProperly_of_EReal_inf_sup_conditions n C₁ C₂ hC₁ne hC₂ne b' ha hb

/-- Two nonempty convex sets in `Fin n → ℝ` admit a properly separating hyperplane if and
only if their intrinsic interiors are disjoint. -/
theorem exists_hyperplaneSeparatesProperly_iff_disjoint_intrinsicInterior (n : Nat)
    (C₁ C₂ : Set (Fin n → Real)) (hC₁ne : C₁.Nonempty) (hC₂ne : C₂.Nonempty)
    (hC₁conv : Convex Real C₁) (hC₂conv : Convex Real C₂) :
    (∃ H, HyperplaneSeparatesProperly n H C₁ C₂) ↔
      Disjoint (intrinsicInterior Real C₁) (intrinsicInterior Real C₂) := by
  classical
  rw [disjoint_intrinsicInterior_iff_zero_not_mem_intrinsicInterior_sub n C₁ C₂ hC₁conv hC₂conv]
  constructor
  · intro hsep
    exact
      zero_notMem_intrinsicInterior_sub_of_properSeparation n C₁ C₂ hC₁ne hC₂ne
        hsep
  · intro h0not
    exact
      exists_properSeparation_of_zero_notMem_intrinsicInterior_sub n C₁ C₂ hC₁ne hC₂ne
        hC₁conv hC₂conv h0not
