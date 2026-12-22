/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.GroupTheory.PGroup
public import Mathlib.FieldTheory.Galois.GaloisClosure
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.FieldTheory.Galois.IsGaloisGroup
public import Mathlib.RingTheory.Invariant.Profinite
public import ReasLib.FieldTheory.Galois.KrullTopology
public import Mathlib.RingTheory.Invariant.Galois
public import ReasLib.Algebra.Group.Action.Stabilizer
public import ReasLib.RingTheory.LocalRing.ResidueField.LiesOver
public import ReasLib.FieldTheory.Galois.IntegralClosure.Tame
public import ReasLib.FieldTheory.Galois.IntegralClosure.Tower
public import ReasLib.RingTheory.Ideal.Inertia
public import ReasLib.Topology.Algebra.OpenNormalSubgroup

/-!
# Profinite tame inertia in an integral closure

Let `A` be a discrete valuation ring with fraction field `K`, and fix a maximal
ideal of its integral closure in a Galois extension `L / K`. The ideal contracts
to each finite Galois intermediate field, giving a restriction map on inertia
groups and an order for the finite tame inertia quotient.

Profinite wild inertia is the intersection of the inverse images of wild inertia
under these restriction maps. Profinite tame inertia is the quotient of the
original inertia group by this intersection. The module also records the set of
orders of the finite tame quotients.
-/

@[expose] public section

open scoped Pointwise
open Ideal IsLocalRing

universe u v w

namespace integralClosure

variable {A : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
variable (K : Type v) [Field K] [Algebra A K] [IsFractionRing A K]
variable {L : Type w} [Field L] [Algebra A L] [Algebra K L]
  [IsScalarTower A K L] [IsGalois K L]

/-- The contraction of a maximal branch to a finite Galois intermediate field. -/
noncomputable abbrev finiteTameBranch
    (m : Ideal (integralClosure A L)) [m.IsMaximal]
    (level : FiniteGaloisIntermediateField K L) : Ideal (integralClosure A level) :=
  let htower : IsScalarTower A level.toIntermediateField L :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  @Tower.under A level.toIntermediateField L _ _ _ _ _ _ htower m

/-- The order of the tame inertia quotient at a finite Galois branch. -/
noncomputable abbrev finiteTameOrder
    (m : Ideal (integralClosure A L)) [m.IsMaximal]
    (level : FiniteGaloisIntermediateField K L) : ℕ :=
  Nat.card ((finiteTameBranch K m level).tameInertia Gal(level/K))

/-- Restriction of inertia to a finite Galois intermediate field. -/
noncomputable def finiteInertiaHom (m : Ideal (integralClosure A L)) [m.IsMaximal]
    (level : FiniteGaloisIntermediateField K L) :
    m.inertia Gal(L/K) →* (finiteTameBranch K m level).inertia Gal(level/K) :=
  let htower : IsScalarTower A level.toIntermediateField L :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  @Tower.inertiaHom A K level.toIntermediateField L _ _ _ _ _ _ _ _ _ _ _ _ _ _ htower m

/-- The tame index set obtained from the orders of finite Galois levels. -/
noncomputable def tameRootIndex (m : Ideal (integralClosure A L)) [m.IsMaximal] : Set ℕ :=
  Set.range (finiteTameOrder K m)

/-- Profinite wild inertia consists of elements whose restrictions are wild at every finite level. -/
noncomputable def profiniteWildInertia (m : Ideal (integralClosure A L)) [m.IsMaximal] :
    Subgroup (m.inertia Gal(L/K)) :=
  ⨅ level : FiniteGaloisIntermediateField K L,
    (((finiteTameBranch K m level).wildInertia Gal(level/K)).subgroupOf
      ((finiteTameBranch K m level).inertia Gal(level/K))).comap (finiteInertiaHom K m level)

/-- Profinite tame inertia is inertia modulo its finite-level wild subgroup. -/
noncomputable abbrev profiniteTameInertia (m : Ideal (integralClosure A L)) [m.IsMaximal] :=
  m.inertia Gal(L/K) ⧸ profiniteWildInertia K m

end integralClosure
