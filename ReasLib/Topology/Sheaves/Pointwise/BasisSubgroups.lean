/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Category.Grp.Limits
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Data.Set.Restrict
public import Mathlib.Topology.Sheaves.Sheaf
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Subgroups of pointwise products on a basis

Given a family of abelian groups indexed by the points of a space, `BasisSubgroups` assigns a
subgroup of the pointwise product to each basic open. Restriction along inclusions of basic
opens preserves membership in the assigned subgroups. The full pointwise products give one
such assignment.

A tuple over any open is locally admissible if each point has a basic neighborhood within
that open on which the restricted tuple belongs to the assigned subgroup. On the discrete
two-point space with integer fibres, the module gives an assignment that admits every tuple
on proper opens and only the zero tuple on the whole space.
-/

@[expose] public section

open CategoryTheory Opposite TopologicalSpace

noncomputable section

universe u

namespace TopCat.Presheaf.PointwiseProduct

variable {X : TopCat.{u}}

/-- A restriction-compatible family of subgroups of pointwise products on a topological
basis. -/
structure BasisSubgroups {X : TopCat.{u}} (A : X → AddCommGrpCat.{u}) where
  basis : Set (Opens X)
  isBasis : Opens.IsBasis basis
  subgroup : ∀ U, U ∈ basis → AddSubgroup (∀ x : U, A x)
  compatible : ∀ {U V} (hU : U ∈ basis) (hV : V ∈ basis) (hUV : U ≤ V)
      {s : ∀ x : V, A x}, s ∈ subgroup V hV → Set.domRestrict₂ (π := fun x ↦ A x) hUV s ∈ subgroup U hU

namespace BasisSubgroups

/-- The family of full pointwise product groups on a basis. -/
def top (A : X → AddCommGrpCat.{u}) {B : Set (Opens X)} (hB : Opens.IsBasis B) :
    BasisSubgroups A where
  basis := B
  isBasis := hB
  subgroup := fun _ _ ↦ ⊤
  compatible := by intros; trivial

/-- The assigned subgroup of the full family is the full pointwise product. -/
theorem top_subgroup (A : X → AddCommGrpCat.{u}) {B : Set (Opens X)}
    (hB : Opens.IsBasis B) {U : Opens X} (hU : U ∈ B) :
    (top A hB).subgroup U hU = ⊤ := rfl

/-- A tuple is locally admissible if each point has a basis neighborhood on which its
restriction belongs to the assigned subgroup. -/
def locallyMem {A : X → AddCommGrpCat.{u}} (S : BasisSubgroups A) (U : Opens X)
    (s : ∀ x : U, A x) : Prop :=
  ∀ x : U, ∃ (V : Opens X) (hV : V ∈ S.basis) (hx : x.1 ∈ V) (hVU : V ≤ U),
    Set.domRestrict₂ (π := fun x ↦ A x) hVU s ∈ S.subgroup V hV

end BasisSubgroups

/-- The discrete two-point space. -/
abbrev finTwo : TopCat.{0} := TopCat.discrete.obj (Fin 2)

/-- Constant integer fibres on the discrete two-point space. -/
def finTwoConstantInt : finTwo → AddCommGrpCat.{0} :=
  fun _ ↦ AddCommGrpCat.of ℤ

/-- The subgroup is trivial on the whole two-point space and full on every proper open. -/
def finTwoSubgroup (U : Opens finTwo) : AddSubgroup (∀ x : U, finTwoConstantInt x) := by
  classical
  exact if U = ⊤ then ⊥ else ⊤

/-- Membership in the assigned subgroup requires the zero tuple precisely on the whole
space. -/
theorem mem_finTwoSubgroup (U : Opens finTwo) (s : ∀ x : U, finTwoConstantInt x) :
    s ∈ finTwoSubgroup U ↔ (U = ⊤ → s = 0) := by
  classical
  by_cases h : U = ⊤ <;> simp [finTwoSubgroup, h]

end TopCat.Presheaf.PointwiseProduct

end

end
