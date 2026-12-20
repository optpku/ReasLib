/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.InnerProductSpace.Defs

/-!
# Oriented affine hyperplanes

An `AffineHyperplane` in a real inner product space carries a nonzero
normal and a real offset. Equality with the offset defines its carrier,
and the corresponding weak and strict inequalities define its half-spaces.
A supporting hyperplane meets the set and contains it in the closed
lower half-space.

The module gives both hyperplane-based and coordinate formulations of
point and set separation. For two sets, separation uses the opposite
closed half-spaces, strict separation puts at least one entire set on
its open side, and strong separation puts both sets on their open sides.

## References

* Yurii Nesterov, *Introductory Lectures on Convex Optimization: A Basic Course*, Chapter 3.
-/

@[expose] public section

noncomputable section

universe u

variable {E : Type u} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- An oriented affine hyperplane in a real inner-product space is specified by a chosen
nonzero normal vector and a real offset. Taking `E = EuclideanSpace ℝ (Fin n)` gives the
Euclidean presentation. The carrier, half-spaces, support and separation are determined
by the chosen coordinates. -/
abbrev AffineHyperplane (E : Type u) [SeminormedAddCommGroup E] [InnerProductSpace ℝ E] :=
  PSigma (fun g : E => PProd (g ≠ 0) ℝ)

namespace AffineHyperplane

/-- Form an oriented affine hyperplane with normal `g`, nonzero proof `hg`, and offset `γ`. -/
def mk (g : E) (hg : g ≠ 0) (γ : ℝ) : AffineHyperplane E :=
  PSigma.mk g (PProd.mk hg γ)

/-- The chosen normal of an oriented affine hyperplane. -/
abbrev normal (H : AffineHyperplane E) : E := PSigma.fst H

/-- The chosen normal of an oriented affine hyperplane is nonzero. -/
theorem normal_ne_zero (H : AffineHyperplane E) : H.normal ≠ 0 := PProd.fst (PSigma.snd H)

/-- The real offset of an oriented affine hyperplane. -/
abbrev offset (H : AffineHyperplane E) : ℝ := PProd.snd (PSigma.snd H)

/-- The carrier of an affine hyperplane is its defining level set. -/
def carrier (H : AffineHyperplane E) : Set E :=
  {x | inner ℝ H.normal x = H.offset}

/-- Membership in the carrier of `H` is exactly the defining inner-product equation
`⟪H.normal, x⟫ = H.offset`. -/
@[simp] theorem mem_carrier_iff {H : AffineHyperplane E} {x : E} :
    x ∈ H.carrier ↔ inner ℝ H.normal x = H.offset := Iff.rfl

/-- The closed half-space on the lower side of `H`. -/
def closedLowerHalfspace (H : AffineHyperplane E) : Set E :=
  {x | inner ℝ H.normal x ≤ H.offset}

/-- Membership in the closed lower half-space of `H` is the defining inequality
`⟪H.normal, x⟫ ≤ H.offset`. -/
@[simp] theorem mem_closedLowerHalfspace_iff {H : AffineHyperplane E} {x : E} :
    x ∈ H.closedLowerHalfspace ↔ inner ℝ H.normal x ≤ H.offset := Iff.rfl

/-- The closed half-space on the upper side of `H`. -/
def closedUpperHalfspace (H : AffineHyperplane E) : Set E :=
  {x | H.offset ≤ inner ℝ H.normal x}

/-- Membership in the closed upper half-space of `H` is the defining inequality
`H.offset ≤ ⟪H.normal, x⟫`. -/
@[simp] theorem mem_closedUpperHalfspace_iff {H : AffineHyperplane E} {x : E} :
    x ∈ H.closedUpperHalfspace ↔ H.offset ≤ inner ℝ H.normal x := Iff.rfl

/-- The open half-space on the lower side of `H`. -/
def openLowerHalfspace (H : AffineHyperplane E) : Set E :=
  {x | inner ℝ H.normal x < H.offset}

/-- Membership in the open lower half-space of `H` is the defining strict inequality
`⟪H.normal, x⟫ < H.offset`. -/
@[simp] theorem mem_openLowerHalfspace_iff {H : AffineHyperplane E} {x : E} :
    x ∈ H.openLowerHalfspace ↔ inner ℝ H.normal x < H.offset := Iff.rfl

/-- The open half-space on the upper side of `H`. -/
def openUpperHalfspace (H : AffineHyperplane E) : Set E :=
  {x | H.offset < inner ℝ H.normal x}

/-- Membership in the open upper half-space of `H` is the defining strict inequality
`H.offset < ⟪H.normal, x⟫`. -/
@[simp] theorem mem_openUpperHalfspace_iff {H : AffineHyperplane E} {x : E} :
    x ∈ H.openUpperHalfspace ↔ H.offset < inner ℝ H.normal x := Iff.rfl

/-- `H` supports `Q` when `Q` lies in the closed lower half-space of `H` and `H` meets `Q`. -/
def IsSupporting (H : AffineHyperplane E) (Q : Set E) : Prop :=
  Q ⊆ H.closedLowerHalfspace ∧ (Q ∩ H.carrier).Nonempty

namespace IsSupporting

/-- Every point of a supported set satisfies the closed lower bound. -/
theorem le_offset {H : AffineHyperplane E} {Q : Set E}
    (h : H.IsSupporting Q) {x : E} (hx : x ∈ Q) : inner ℝ H.normal x ≤ H.offset := by
  exact h.1 hx

/-- A supporting hyperplane meets the set it supports. -/
theorem contact_nonempty {H : AffineHyperplane E} {Q : Set E}
    (h : H.IsSupporting Q) : (Q ∩ H.carrier).Nonempty :=
  h.2

/-- A supported set contains a point attaining the offset. -/
theorem exists_contact_point {H : AffineHyperplane E} {Q : Set E}
    (h : H.IsSupporting Q) : ∃ x ∈ Q, inner ℝ H.normal x = H.offset := by
  rcases h.contact_nonempty with ⟨x, hxQ, hxH⟩
  exact ⟨x, hxQ, mem_carrier_iff.mp hxH⟩

end IsSupporting

/-- `H` separates the point `x₀` from `Q` when `Q` lies in the closed lower half-space of `H` and
`x₀` lies on or beyond the opposite side. -/
def SeparatesPointFrom (H : AffineHyperplane E) (Q : Set E) (x₀ : E) : Prop :=
  Q ⊆ H.closedLowerHalfspace ∧
    x₀ ∈ H.closedUpperHalfspace

/-- `H` strictly separates `x₀` from `Q` if it separates them and either all of `Q` lies
in its open lower half-space or `x₀` lies in its open upper half-space. -/
def StrictlySeparatesPointFrom (H : AffineHyperplane E) (Q : Set E) (x₀ : E) : Prop :=
  H.SeparatesPointFrom Q x₀ ∧
    (Q ⊆ H.openLowerHalfspace ∨ x₀ ∈ H.openUpperHalfspace)

end AffineHyperplane

/-- The inner-product level set with normal vector `g` and offset `γ`.
When `g = 0`, it is the whole space for `γ = 0` and empty otherwise. -/
def nesterovHyperplane (g : E) (γ : ℝ) : Set E :=
  {x | inner ℝ g x = γ}

/-- Membership in `nesterovHyperplane g γ` is exactly the defining inner-product equation
`⟪g, x⟫ = γ`. -/
@[simp] theorem mem_nesterovHyperplane_iff {g x : E} {γ : ℝ} :
    x ∈ nesterovHyperplane g γ ↔ inner ℝ g x = γ := Iff.rfl

/-- The bundled carrier is the inner-product level set of its chosen coordinates. -/
@[simp] theorem AffineHyperplane.carrier_eq_hyperplane (H : AffineHyperplane E) :
    H.carrier = nesterovHyperplane H.normal H.offset := rfl

/-- The hyperplane with normal `g` and offset `γ` supports `Q` if `g ≠ 0`, all points of `Q`
satisfy `⟪g, x⟫ ≤ γ`, and the level set `nesterovHyperplane g γ` meets `Q`. -/
def IsSupportingHyperplane (Q : Set E) (g : E) (γ : ℝ) : Prop :=
  ∃ hg : g ≠ 0, (AffineHyperplane.mk g hg γ).IsSupporting Q

namespace IsSupportingHyperplane

/-- The normal of a supporting coordinate hyperplane is nonzero. -/
theorem ne_zero {Q : Set E} {g : E} {γ : ℝ} (h : IsSupportingHyperplane Q g γ) : g ≠ 0 := by
  rcases h with ⟨hg, _⟩
  exact hg

/-- Coordinate support gives support by the hyperplane bundled with those coordinates. -/
theorem isSupporting {Q : Set E} {g : E} {γ : ℝ}
    (h : IsSupportingHyperplane Q g γ) :
    (AffineHyperplane.mk g h.ne_zero γ).IsSupporting Q := by
  rcases h with ⟨hg, hH⟩
  exact hH

/-- Every point of a set supported by the given coordinates satisfies the closed lower bound. -/
theorem le_offset {Q : Set E} {g : E} {γ : ℝ}
    (h : IsSupportingHyperplane Q g γ) {x : E} (hx : x ∈ Q) : inner ℝ g x ≤ γ := by
  exact h.isSupporting.le_offset hx

/-- A set supported by the given coordinates meets their inner-product level set. -/
theorem contact_nonempty {Q : Set E} {g : E} {γ : ℝ}
    (h : IsSupportingHyperplane Q g γ) : (Q ∩ nesterovHyperplane g γ).Nonempty := by
  exact h.isSupporting.contact_nonempty

/-- A set supported by the given coordinates contains a point attaining the offset. -/
theorem exists_contact_point {Q : Set E} {g : E} {γ : ℝ}
    (h : IsSupportingHyperplane Q g γ) : ∃ x ∈ Q, inner ℝ g x = γ := by
  exact h.isSupporting.exists_contact_point

end IsSupportingHyperplane

namespace AffineHyperplane

/-- Support by the coordinates of an oriented hyperplane is equivalent to support by the bundle. -/
@[simp] theorem isSupportingHyperplane_iff {H : AffineHyperplane E} {Q : Set E} :
    IsSupportingHyperplane Q H.normal H.offset ↔ H.IsSupporting Q := by
  rcases H with ⟨g, ⟨hg, γ⟩⟩
  exact ⟨fun h => h.isSupporting, fun h => ⟨hg, h⟩⟩

end AffineHyperplane

/-- A nonzero normal `g` and offset `γ` separate `x₀` from `Q` if all points of `Q`
satisfy `⟪g, x⟫ ≤ γ` and `x₀` satisfies the reverse inequality. -/
def SeparatesPointFromWith (Q : Set E) (x₀ g : E) (γ : ℝ) : Prop :=
  ∃ hg : g ≠ 0, (AffineHyperplane.mk g hg γ).SeparatesPointFrom Q x₀

namespace SeparatesPointFromWith

/-- Coordinates separating a point from a set have a nonzero normal. -/
theorem ne_zero {Q : Set E} {x₀ g : E} {γ : ℝ}
    (h : SeparatesPointFromWith Q x₀ g γ) : g ≠ 0 := by
  rcases h with ⟨hg, _⟩
  exact hg

/-- Coordinate separation gives separation by the hyperplane bundled with those coordinates. -/
theorem separatesPointFrom {Q : Set E} {x₀ g : E} {γ : ℝ}
    (h : SeparatesPointFromWith Q x₀ g γ) :
    (AffineHyperplane.mk g h.ne_zero γ).SeparatesPointFrom Q x₀ := by
  rcases h with ⟨hg, hH⟩
  exact hH

/-- Each point of the separated set has inner product with the normal at most the offset. -/
theorem le_offset {Q : Set E} {x₀ g : E} {γ : ℝ}
    (h : SeparatesPointFromWith Q x₀ g γ) {x : E} (hx : x ∈ Q) : inner ℝ g x ≤ γ := by
  exact h.separatesPointFrom.1 hx

/-- The separated point has inner product with the normal at least the offset. -/
theorem offset_le {Q : Set E} {x₀ g : E} {γ : ℝ}
    (h : SeparatesPointFromWith Q x₀ g γ) : γ ≤ inner ℝ g x₀ := by
  exact h.separatesPointFrom.2

end SeparatesPointFromWith

namespace AffineHyperplane

/-- Separation by the chosen coordinates is equivalent to separation by the bundle. -/
@[simp] theorem separatesPointFromWith_iff {H : AffineHyperplane E} {Q : Set E} {x₀ : E} :
    SeparatesPointFromWith Q x₀ H.normal H.offset ↔ H.SeparatesPointFrom Q x₀ := by
  rcases H with ⟨g, ⟨hg, γ⟩⟩
  exact ⟨fun h => h.separatesPointFrom, fun h => ⟨hg, h⟩⟩

end AffineHyperplane

/-- A nonzero normal `g` and offset `γ` strictly separate `x₀` from `Q` if they weakly
separate them and either every point of `Q` satisfies `⟪g, x⟫ < γ` or `γ < ⟪g, x₀⟫`. -/
def StrictlySeparatesPointFromWith (Q : Set E) (x₀ g : E) (γ : ℝ) : Prop :=
  ∃ hg : g ≠ 0, (AffineHyperplane.mk g hg γ).StrictlySeparatesPointFrom Q x₀

namespace StrictlySeparatesPointFromWith

/-- Coordinates strictly separating a point from a set have a nonzero normal. -/
theorem ne_zero {Q : Set E} {x₀ g : E} {γ : ℝ}
    (h : StrictlySeparatesPointFromWith Q x₀ g γ) : g ≠ 0 := by
  rcases h with ⟨hg, _⟩
  exact hg

/-- Strict coordinate separation gives strict separation by the corresponding bundled hyperplane. -/
theorem strictlySeparatesPointFrom {Q : Set E} {x₀ g : E} {γ : ℝ}
    (h : StrictlySeparatesPointFromWith Q x₀ g γ) :
    (AffineHyperplane.mk g h.ne_zero γ).StrictlySeparatesPointFrom Q x₀ := by
  rcases h with ⟨hg, hH⟩
  exact hH

/-- Strict coordinate separation implies weak separation by the corresponding bundled hyperplane. -/
theorem separatesPointFrom {Q : Set E} {x₀ g : E} {γ : ℝ}
    (h : StrictlySeparatesPointFromWith Q x₀ g γ) :
    (AffineHyperplane.mk g h.ne_zero γ).SeparatesPointFrom Q x₀ :=
  h.strictlySeparatesPointFrom.1

end StrictlySeparatesPointFromWith

namespace AffineHyperplane

/-- Strict separation by the chosen coordinates is equivalent to strict separation by the bundle. -/
@[simp] theorem strictlySeparatesPointFromWith_iff {H : AffineHyperplane E} {Q : Set E} {x₀ : E} :
    StrictlySeparatesPointFromWith Q x₀ H.normal H.offset ↔ H.StrictlySeparatesPointFrom Q x₀ := by
  rcases H with ⟨g, ⟨hg, γ⟩⟩
  exact ⟨fun h => h.strictlySeparatesPointFrom, fun h => ⟨hg, h⟩⟩

end AffineHyperplane

namespace AffineHyperplane

/-- `H` separates `Q₁` and `Q₂` when they lie in opposite closed half-spaces of `H`. -/
def SeparatesSets (H : AffineHyperplane E) (Q₁ Q₂ : Set E) : Prop :=
  Q₁ ⊆ H.closedLowerHalfspace ∧
    Q₂ ⊆ H.closedUpperHalfspace

/-- `H` strictly separates `Q₁` and `Q₂` when it separates them and either all of `Q₁` lies in the
open lower half-space or all of `Q₂` lies in the open upper half-space. -/
def StrictlySeparatesSets (H : AffineHyperplane E) (Q₁ Q₂ : Set E) : Prop :=
  H.SeparatesSets Q₁ Q₂ ∧
    (Q₁ ⊆ H.openLowerHalfspace ∨ Q₂ ⊆ H.openUpperHalfspace)

/-- `H` strongly separates `Q₁` and `Q₂` when they lie in opposite open half-spaces of `H`. -/
def StronglySeparatesSets (H : AffineHyperplane E) (Q₁ Q₂ : Set E) : Prop :=
  Q₁ ⊆ H.openLowerHalfspace ∧
    Q₂ ⊆ H.openUpperHalfspace

end AffineHyperplane

/-- `Q₁` and `Q₂` are separable if an oriented hyperplane with a nonzero normal and a real
offset contains them in its closed lower and closed upper half-spaces, respectively. -/
def AreSeparable (Q₁ Q₂ : Set E) : Prop :=
  ∃ H : AffineHyperplane E, H.SeparatesSets Q₁ Q₂

/-- `Q₁` and `Q₂` are strictly separable if an oriented hyperplane separates them and puts all of
`Q₁` in its open lower half-space or all of `Q₂` in its open upper half-space. -/
def AreStrictlySeparable (Q₁ Q₂ : Set E) : Prop :=
  ∃ H : AffineHyperplane E, H.StrictlySeparatesSets Q₁ Q₂

/-- `Q₁` and `Q₂` are strongly separable if an oriented hyperplane puts them in its open lower
and open upper half-spaces, respectively. Both bounds at the common offset are pointwise strict. -/
def AreStronglySeparable (Q₁ Q₂ : Set E) : Prop :=
  ∃ H : AffineHyperplane E, H.StronglySeparatesSets Q₁ Q₂

/-- The empty set and any singleton are strongly separable in a nontrivial real inner-product
space. -/
-- Proof sketch: choose any nonzero normal vector and place the offset one unit below
-- `⟪g, x⟫`, so the lower-side condition is vacuous on `∅` and the singleton lies strictly in the
-- upper open half-space.
theorem areStronglySeparable_empty_singleton [Nontrivial E] (x : E) :
    AreStronglySeparable (∅ : Set E) ({x} : Set E) := by
  obtain ⟨g, hg⟩ := exists_ne (0 : E)
  refine ⟨AffineHyperplane.mk g hg (inner ℝ g x - 1), ?_⟩
  constructor
  · intro y hy
    simp at hy
  · intro y hy
    simp only [Set.mem_singleton_iff] at hy
    subst y
    change inner ℝ g x - 1 < inner ℝ g x
    exact sub_lt_self _ zero_lt_one

/-- `AreSeparable` is equivalent to the existence of coordinate data `g ≠ 0`, `γ` defining a
separating oriented hyperplane. -/
-- Proof sketch: unpack an `AffineHyperplane` witness into its normal vector and offset, and
-- conversely package any nonzero `g` and offset `γ` into the corresponding oriented affine hyperplane.
theorem areSeparable_iff {Q₁ Q₂ : Set E} :
    AreSeparable Q₁ Q₂ ↔
      ∃ g : E, ∃ _ : g ≠ 0, ∃ γ : ℝ,
        (∀ x ∈ Q₁, inner ℝ g x ≤ γ) ∧
          ∀ y ∈ Q₂, γ ≤ inner ℝ g y := by
  constructor
  · rintro ⟨H, hH⟩
    refine ⟨H.normal, H.normal_ne_zero, H.offset, ?_⟩
    constructor
    · intro x hx
      exact hH.1 hx
    · intro y hy
      exact hH.2 hy
  · rintro ⟨g, hg, γ, hQ₁, hQ₂⟩
    refine ⟨AffineHyperplane.mk g hg γ, ?_⟩
    constructor
    · intro x hx
      exact hQ₁ x hx
    · intro y hy
      exact hQ₂ y hy

/-- `AreStrictlySeparable` is equivalent to the existence of coordinate data `g ≠ 0`, `γ`
satisfying both closed bounds and a strict bound on at least one whole side. -/
-- Proof sketch: as in `areSeparable_iff`, pass back and forth between an `AffineHyperplane`
-- witness and its normal-offset coordinates; the strictness disjunction is preserved verbatim.
theorem areStrictlySeparable_iff {Q₁ Q₂ : Set E} :
    AreStrictlySeparable Q₁ Q₂ ↔
      ∃ g : E, ∃ _ : g ≠ 0, ∃ γ : ℝ,
        ((∀ x ∈ Q₁, inner ℝ g x ≤ γ) ∧
          ∀ y ∈ Q₂, γ ≤ inner ℝ g y) ∧
            ((∀ x ∈ Q₁, inner ℝ g x < γ) ∨
              ∀ y ∈ Q₂, γ < inner ℝ g y) := by
  constructor
  · rintro ⟨H, hH⟩
    refine ⟨H.normal, H.normal_ne_zero, H.offset, ?_⟩
    refine ⟨?_, ?_⟩
    · constructor
      · intro x hx
        exact hH.1.1 hx
      · intro y hy
        exact hH.1.2 hy
    · rcases hH.2 with hQ₁ | hQ₂
      · left
        intro x hx
        exact hQ₁ hx
      · right
        intro y hy
        exact hQ₂ hy
  · rintro ⟨g, hg, γ, hsep, hstrict⟩
    refine ⟨AffineHyperplane.mk g hg γ, ?_⟩
    refine ⟨?_, ?_⟩
    · constructor
      · intro x hx
        exact hsep.1 x hx
      · intro y hy
        exact hsep.2 y hy
    · rcases hstrict with hQ₁ | hQ₂
      · left
        intro x hx
        exact hQ₁ x hx
      · right
        intro y hy
        exact hQ₂ y hy

/-- `AreStronglySeparable` is equivalent to the existence of coordinate data `g ≠ 0`, `γ`
satisfying pointwise strict bounds on both sides. -/
-- Proof sketch: unpack or repackage the `AffineHyperplane` witness exactly as in
-- `areSeparable_iff`, using the open-halfspace form of strong separation.
theorem areStronglySeparable_iff {Q₁ Q₂ : Set E} :
    AreStronglySeparable Q₁ Q₂ ↔
      ∃ g : E, ∃ _ : g ≠ 0, ∃ γ : ℝ,
        (∀ x ∈ Q₁, inner ℝ g x < γ) ∧
          ∀ y ∈ Q₂, γ < inner ℝ g y := by
  constructor
  · rintro ⟨H, hH⟩
    refine ⟨H.normal, H.normal_ne_zero, H.offset, ?_⟩
    constructor
    · intro x hx
      exact hH.1 hx
    · intro y hy
      exact hH.2 hy
  · rintro ⟨g, hg, γ, hQ₁, hQ₂⟩
    refine ⟨AffineHyperplane.mk g hg γ, ?_⟩
    constructor
    · intro x hx
      exact hQ₁ x hx
    · intro y hy
      exact hQ₂ y hy

namespace AreStronglySeparable

/-- Strong separation of `Q` from `{x}` yields a normal vector and offset that separate `x` from
`Q`, with `x` strictly above the offset in the normal direction. -/
theorem exists_separatesPointFromWith {Q : Set E} {x : E}
    (h : AreStronglySeparable Q ({x} : Set E)) :
    ∃ g : E, ∃ γ : ℝ, SeparatesPointFromWith Q x g γ ∧ γ < inner ℝ g x := by
  rcases areStronglySeparable_iff.mp h with ⟨g, hg, γ, hQ, hx⟩
  refine ⟨g, γ, ?_, ?_⟩
  · refine ⟨hg, ?_⟩
    constructor
    · intro y hy
      exact (hQ y hy).le
    · exact (hx x (by simp : x ∈ ({x} : Set E))).le
  · exact hx x (by simp : x ∈ ({x} : Set E))

end AreStronglySeparable

end

end
