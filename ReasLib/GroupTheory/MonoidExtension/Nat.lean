/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Algebra.Group.Subgroup.Finite
public import Mathlib.Algebra.Group.Submonoid.Operations
public import Mathlib.Data.Int.Basic
public import Mathlib.Data.Quot
public import Mathlib.GroupTheory.GroupAction.Defs
public import Mathlib.GroupTheory.GroupExtension.Defs
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Monoid extensions by the natural numbers

Explicit homomorphisms describe extensions with left-torsor fibres. The nonnegative
part of a group extension by the integers is such an extension.
-/

@[expose] public section

noncomputable section

universe v w

/-- An inclusion and a degree map form an exact extension with left-torsor fibres when
the inclusion is injective, its range is the degree kernel, the degree map is surjective,
and each pair of equal-degree elements differs by a unique left translation. -/
def NatMonoidExtension.IsExact {G : Type v} {Γ : Type w} [Group G] [Monoid Γ]
    (inl : G →* Γ) (rightHom : Γ →* Multiplicative ℕ) : Prop :=
  Function.Injective inl ∧ MonoidHom.mrange inl = MonoidHom.mker rightHom ∧
    Function.Surjective rightHom ∧
      ∀ γ γ' : Γ, rightHom γ = rightHom γ' → ∃! g : G, γ' = inl g * γ

/-- A monoid extension by the natural numbers is an explicit pair of homomorphisms
satisfying exactness and the left-torsor condition on equal-degree fibres. -/
def NatMonoidExtension (G : Type v) (Γ : Type w) [Group G] [Monoid Γ] :=
  {maps : (G →* Γ) × (Γ →* Multiplicative ℕ) //
    NatMonoidExtension.IsExact maps.1 maps.2}

namespace NatMonoidExtension

variable {G : Type v} {Γ : Type w} [Group G] [Monoid Γ] (S : NatMonoidExtension G Γ)

/-- The inclusion homomorphism of a natural-number monoid extension. -/
abbrev inl : G →* Γ := S.val.1

/-- The degree homomorphism of a natural-number monoid extension. -/
abbrev rightHom : Γ →* Multiplicative ℕ := S.val.2

/-- The inclusion of an extension is injective. -/
abbrev inl_injective : Function.Injective S.inl := S.property.1

/-- The range of an extension's inclusion is the kernel of its degree map. -/
abbrev range_inl_eq_ker_rightHom : MonoidHom.mrange S.inl = MonoidHom.mker S.rightHom :=
  S.property.2.1

/-- The degree map of an extension is surjective. -/
abbrev rightHom_surjective : Function.Surjective S.rightHom := S.property.2.2.1

/-- Equal-degree elements differ by a unique left translation by the kernel group. -/
abbrev eqDegree_leftTorsor :
    ∀ γ γ' : Γ, S.rightHom γ = S.rightHom γ' → ∃! g : G, γ' = S.inl g * γ :=
  S.property.2.2.2

/-- The degree-one fibre of a natural-number monoid extension. -/
def degreeOne : Type w :=
  {γ : Γ // Multiplicative.toAdd (S.rightHom γ) = 1}

/-- A degree-one lift chosen using surjectivity of the degree map. -/
def degreeOneLift : S.degreeOne :=
  ⟨Classical.choose (S.rightHom_surjective (Multiplicative.ofAdd 1)),
    congrArg Multiplicative.toAdd
      (Classical.choose_spec (S.rightHom_surjective (Multiplicative.ofAdd 1)))⟩

/-- Conjugacy of extension elements by elements of the kernel group. -/
def IsGConj (γ γ' : Γ) : Prop :=
  ∃ g : G, S.inl g * γ * S.inl g⁻¹ = γ'

end NatMonoidExtension
