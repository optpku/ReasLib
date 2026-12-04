/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen, Zichen Wang, Wanli Ma, Suwan Wu, Yunxi Duan
-/

module

public import Mathlib.Analysis.Convex.Exposed
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
import Mathlib.Tactic.Ring
public import ReasLib.Analysis.Normed.CoordinateDual
public import ReasLib.Optimization.Constraints.ValidInequality

/-!
# Exposed faces and supporting hyperplanes

A coordinate linear equation cuts out an equality section of a set. When the corresponding
inequality is valid, this section is an exposed face. The module relates this description
to Mathlib's continuous-linear-functional definition and represents every nonempty exposed
face in finite coordinates. It also characterizes supporting hyperplanes and defines proper
faces as nonempty exposed faces strictly contained in the ambient set.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Sections 2.7, 3.8, 5.2.2, 6.2, and 7.7.
* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 11.
-/

open scoped Matrix

@[expose] public section

/-- The coordinate level set `c ⬝ᵥ x = δ`. If `c = 0`, it is the whole space at level zero
and empty at every other level. -/
def linear_hyperplane {ι : Type*} [Fintype ι] [DecidableEq ι] (c : ι → ℝ) (δ : ℝ) : Set (ι → ℝ) :=
  {x | c ⬝ᵥ x = δ}

/-- Membership in the coordinate level set is equivalent to the defining dot-product equation. -/
theorem mem_linear_hyperplane_iff {ι : Type*} [Fintype ι] [DecidableEq ι] {c x : ι → ℝ} {δ : ℝ} :
    x ∈ linear_hyperplane c δ ↔ c ⬝ᵥ x = δ := by
  rfl

/-- Every point of the affine hull of a set already lying in one
hyperplane still satisfies that defining equation. -/
lemma affineSpan_subset_hyperplane_of_subset
    {n : ℕ} {S : Set (Fin n → ℝ)} {c : Fin n → ℝ} {δ : ℝ}
    (hS : S ⊆ {x : Fin n → ℝ | c ⬝ᵥ x = δ}) :
    (affineSpan ℝ S : Set (Fin n → ℝ)) ⊆ {x : Fin n → ℝ | c ⬝ᵥ x = δ} := by
  intro x hx
  refine affineSpan_induction (k := ℝ) (s := S) (p := fun y : Fin n → ℝ ↦ c ⬝ᵥ y = δ) hx ?_ ?_
  · intro y hy
    exact hS hy
  · intro a u v w hu hv hw
    calc
      c ⬝ᵥ (a • (u - v) + w) = a * (c ⬝ᵥ u - c ⬝ᵥ v) + c ⬝ᵥ w := by
        simp [dotProduct_add, dotProduct_sub, dotProduct_smul]
      _ = a * (δ - δ) + δ := by rw [hu, hv, hw]
      _ = δ := by ring

/-- The equality section of `P` at the level `c ⬝ᵥ x = δ`. For a valid inequality
`c ⬝ᵥ x ≤ δ`, it consists of the points attaining the bound. If `c = 0`, it is `P`
at level zero and empty at every other level. -/
def face_set {ι : Type*} [Fintype ι] [DecidableEq ι] (P : Set (ι → ℝ)) (c : ι → ℝ) (δ : ℝ) : Set (ι → ℝ) :=
  P ∩ linear_hyperplane c δ

/-- A point belongs to the equality section of `P` exactly when it lies in `P` and satisfies
`c ⬝ᵥ x = δ`. -/
theorem mem_face_set_iff {ι : Type*} [Fintype ι] [DecidableEq ι] {P : Set (ι → ℝ)} {c x : ι → ℝ} {δ : ℝ} :
    x ∈ face_set P c δ ↔ x ∈ P ∧ c ⬝ᵥ x = δ := by
  simp [face_set, linear_hyperplane]

/-- The equality section of the lower inequality `δ ≤ γ ⬝ᵥ x` is the same as that of the
upper inequality `(-γ) ⬝ᵥ x ≤ -δ`. -/
theorem face_set_neg_eq {k : ℕ}
    (P : Set (Fin k → ℝ))
    (γ : Fin k → ℝ)
    (δ : ℝ) :
    face_set P (-γ) (-δ) = face_set P γ δ := by
  ext x
  simp [mem_face_set_iff]

/-- If `c ⬝ᵥ x ≤ δ` is valid on `P` and attained at a point of `P`, its equality section
is the maximizer set of `dotProductStrongDual c` on `P`. -/
lemma face_set_eq_toExposed_of_mem {ι : Type*} [Fintype ι] [DecidableEq ι] {P : Set (ι → ℝ)} {c x₀ : ι → ℝ} {δ : ℝ}
    (h_valid : is_valid_inequality P c δ) (hx₀ : x₀ ∈ face_set P c δ) :
    face_set P c δ = (dotProductStrongDual c).toExposed P := by
  have hx₀P : x₀ ∈ P := (mem_face_set_iff.1 hx₀).1
  have hx₀_eq : dotProductStrongDual c x₀ = δ := by
    simpa [dotProductStrongDual_apply] using (mem_face_set_iff.1 hx₀).2
  ext x
  constructor
  · rintro ⟨hxP, hxEq⟩
    refine ⟨hxP, ?_⟩
    intro y hyP
    calc
      dotProductStrongDual c y = c ⬝ᵥ y := dotProductStrongDual_apply c y
      _ ≤ δ := is_valid_inequality_iff.mp h_valid hyP
      _ = dotProductStrongDual c x := by
            simpa [dotProductStrongDual_apply] using hxEq.symm
  · intro hx
    refine ⟨hx.1, ?_⟩
    have hx₀_le : dotProductStrongDual c x₀ ≤ dotProductStrongDual c x := hx.2 x₀ hx₀P
    have hx_le : dotProductStrongDual c x ≤ dotProductStrongDual c x₀ := by
      simpa [dotProductStrongDual_apply, hx₀_eq] using is_valid_inequality_iff.mp h_valid hx.1
    have hx_eq : dotProductStrongDual c x = dotProductStrongDual c x₀ :=
      le_antisymm hx_le hx₀_le
    apply mem_linear_hyperplane_iff.mpr
    simpa [dotProductStrongDual_apply, hx₀_eq] using hx_eq

/-- If `l` is represented by the coefficient vector `c` and `x₀` maximizes `l` on `P`,
its maximizer set is the equality section at level `c ⬝ᵥ x₀`. -/
lemma ContinuousLinearMap.toExposed_eq_face_set_of_mem
    {n : ℕ} {P : Set (Fin n → ℝ)} {l : StrongDual ℝ (Fin n → ℝ)}
    {c x₀ : Fin n → ℝ} (hrep : ∀ x : Fin n → ℝ, l x = c ⬝ᵥ x) (hx₀ : x₀ ∈ l.toExposed P) :
    l.toExposed P = face_set P c (c ⬝ᵥ x₀) := by
  have h_valid : is_valid_inequality P c (c ⬝ᵥ x₀) := by
    apply is_valid_inequality_iff.mpr
    intro x hxP
    calc
      c ⬝ᵥ x = l x := by rw [← hrep x]
      _ ≤ l x₀ := hx₀.2 x hxP
      _ = c ⬝ᵥ x₀ := hrep x₀
  have hx₀_face : x₀ ∈ face_set P c (c ⬝ᵥ x₀) := by
    exact (mem_face_set_iff).2 ⟨hx₀.1, rfl⟩
  have hl : l = dotProductStrongDual c := by
    ext x
    rw [hrep x, dotProductStrongDual_apply]
  calc
    l.toExposed P = (dotProductStrongDual c).toExposed P := by rw [hl]
    _ = face_set P c (c ⬝ᵥ x₀) := by
          symm
          exact face_set_eq_toExposed_of_mem h_valid hx₀_face

/-- Every nonempty exposed subset of `P` is the equality section of a valid coordinate
inequality on `P`. -/
lemma IsExposed.exists_eq_face_set_of_nonempty {n : ℕ} {P F : Set (Fin n → ℝ)}
    (hF_face : IsExposed ℝ P F) (hF_nonempty : F.Nonempty) :
    ∃ c : Fin n → ℝ, ∃ δ : ℝ, is_valid_inequality P c δ ∧ F = face_set P c δ := by
  obtain ⟨x₀, hx₀F⟩ := hF_nonempty
  obtain ⟨l, rfl⟩ := hF_face ⟨x₀, hx₀F⟩
  -- Rewrite the exposing functional once into coordinates, then stay in face-set normal form.
  obtain ⟨c, hc⟩ := strongDual_eq_dotProduct_fin l
  refine ⟨c, c ⬝ᵥ x₀, ?_, ?_⟩
  · apply is_valid_inequality_iff.mpr
    intro x hxP
    calc
      c ⬝ᵥ x = l x := by rw [← hc x]
      _ ≤ l x₀ := hx₀F.2 x hxP
      _ = c ⬝ᵥ x₀ := hc x₀
  · exact ContinuousLinearMap.toExposed_eq_face_set_of_mem hc hx₀F

/-- The equality section of a valid coordinate inequality is exposed. When the bound is
unattained, the equality section is empty. -/
lemma isExposed_face_set_of_valid_inequality {ι : Type*} [Fintype ι] [DecidableEq ι] {P : Set (ι → ℝ)} {c : ι → ℝ}
    {δ : ℝ} (h_valid : is_valid_inequality P c δ) :
    IsExposed ℝ P (face_set P c δ) := by
  by_cases h_face_nonempty : (face_set P c δ).Nonempty
  · obtain ⟨x₀, hx₀_face⟩ := h_face_nonempty
    -- Once the equality slice is inhabited, it is the maximizer set of the defining functional.
    rw [face_set_eq_toExposed_of_mem h_valid hx₀_face]
    exact ContinuousLinearMap.toExposed.isExposed
  · rw [Set.not_nonempty_iff_eq_empty.mp h_face_nonempty]
    exact isExposed_empty

/-- An exposed face of `P` in `Fin n → ℝ` is exactly either the empty set or the equality
section of a valid inequality `c ⬝ᵥ x ≤ δ` on `P`. -/
theorem isExposed_iff_eq_empty_or_eq_face_set {n : ℕ} {P F : Set (Fin n → ℝ)} :
    IsExposed ℝ P F ↔
      F = ∅ ∨ ∃ c : Fin n → ℝ, ∃ δ : ℝ, is_valid_inequality P c δ ∧ F = face_set P c δ := by
  constructor
  · intro hF
    by_cases hF_nonempty : F.Nonempty
    · right
      exact hF.exists_eq_face_set_of_nonempty hF_nonempty
    · left
      exact Set.not_nonempty_iff_eq_empty.mp hF_nonempty
  · rintro (rfl | ⟨c, δ, h_valid, rfl⟩)
    · exact isExposed_empty
    · exact isExposed_face_set_of_valid_inequality h_valid

/-- A supporting hyperplane of `P` is the full level set of a nonzero normal whose defining
inequality is valid on `P` and whose equality section on `P` is nonempty. -/
def is_supporting_hyperplane {n : ℕ} (P H : Set (Fin n → ℝ)) : Prop :=
  ∃ c : Fin n → ℝ, ∃ δ : ℝ,
    c ≠ 0 ∧ is_valid_inequality P c δ ∧ (face_set P c δ).Nonempty ∧ H = linear_hyperplane c δ

/-- The supporting hyperplane predicate unfolds to the existence of a nonzero normal defining
`H` by a valid coordinate inequality with nonempty equality section on `P`. -/
theorem is_supporting_hyperplane_iff {n : ℕ} {P H : Set (Fin n → ℝ)} :
    is_supporting_hyperplane P H ↔
      ∃ c : Fin n → ℝ, ∃ δ : ℝ,
        c ≠ 0 ∧ is_valid_inequality P c δ ∧ (face_set P c δ).Nonempty ∧
          H = linear_hyperplane c δ := by
  rfl

/-- A proper face of `P` is a nonempty exposed face properly contained in `P`. -/
def is_proper_face {n : ℕ} (P F : Set (Fin n → ℝ)) : Prop :=
  IsExposed ℝ P F ∧ F.Nonempty ∧ F ⊂ P

/-- The proper-face predicate unfolds to exposure, nonemptiness, and strict containment in `P`. -/
theorem is_proper_face_iff {n : ℕ} {P F : Set (Fin n → ℝ)} :
    is_proper_face P F ↔ IsExposed ℝ P F ∧ F.Nonempty ∧ F ⊂ P := by
  rfl
