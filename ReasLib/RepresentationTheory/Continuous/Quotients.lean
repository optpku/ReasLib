/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.RepresentationTheory.Rep.Basic
public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.Topology.Algebra.Nonarchimedean.AdicTopology
public import Mathlib.Topology.Algebra.OpenSubgroup
public import ReasLib.CategoryTheory.Action.ModuleCat.OpenStabilizer.Definition

/-!
# Discrete continuous modules and finite quotients

An action of a topological group by additive automorphisms gives a discrete
continuous integral module when every point stabilizer is open. Equivariant
additive maps then give morphisms of these modules.

`ContinuousModule.IsFiniteGaloisQuotient` singles out open additive subgroups
whose quotients are finite and which are preserved by the group action.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.Action.ModuleCat

noncomputable section

universe u

namespace ContinuousModule

/-- The open-stabilizer construction turns an additive continuous action into a
discrete continuous integral module. -/
def ofAddGModule (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (M : Type u) [AddCommGroup M] [DistribMulAction G M]
    (h : ∀ x : M, IsOpen (MulAction.stabilizer G x : Set G)) :
    DiscreteModuleCat ℤ G :=
  ⟨{ V := ModuleCat.of ℤ M
     ρ :=
       { toFun := fun g => End.of (ModuleCat.ofHom (Representation.ofDistribMulAction ℤ G M g))
         map_one' := by
           apply End.ext
           apply ModuleCat.hom_ext
           apply LinearMap.ext
           intro x
           change (1 : G) • x = x
           exact one_smul G x
         map_mul' := by
           intro g h
           apply End.ext
           apply ModuleCat.hom_ext
           apply LinearMap.ext
           intro x
           change (g * h) • x = g • h • x
           exact mul_smul g h x } }, h⟩

/-- An equivariant additive map induces a morphism of discrete continuous modules. -/
def ofAddGModuleMap (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {M N : Type u} [AddCommGroup M] [AddCommGroup N] [DistribMulAction G M]
    [DistribMulAction G N]
    {hM : ∀ x : M, IsOpen (MulAction.stabilizer G x : Set G)}
    {hN : ∀ x : N, IsOpen (MulAction.stabilizer G x : Set G)} (f : M →+ N)
    (hcomm : ∀ (g : G) (x : M), f (g • x) = g • f x) :
    ofAddGModule G M hM ⟶ ofAddGModule G N hN :=
  ObjectProperty.homMk
    { hom := ModuleCat.ofHom f.toIntLinearMap
      comm := by
        intro g
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        change f (g • x) = g • f x
        exact hcomm g x }

/-- Open finite-index invariant additive subgroups indexing finite continuous
quotients. -/
def IsFiniteGaloisQuotient (G : Type u) [Group G] (M : Type u)
    [AddCommGroup M] [TopologicalSpace M] [DistribMulAction G M] :
    ObjectProperty (OpenAddSubgroup M) :=
  fun U ↦ Finite (M ⧸ U.toAddSubgroup) ∧
    ∀ g : G, AddSubgroup.map (DistribSMul.toAddMonoidHom M g) U.toAddSubgroup = U.toAddSubgroup

end ContinuousModule

end
