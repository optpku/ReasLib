/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Topology.Adic.Annihilation
public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.AffineKernel

/-!
# Affine kernel and ideal annihilation APIs

The exported ideal and affine kernel criteria are provided by their mathematical owners.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.AffineFormalAlgebraicSpace TopologicalRing.Ideal

universe u

#check (TopologicalRing.Ideal.IsKilledByPowIdealOfDefinition :
  ∀ {A : Type u} [CommRing A] [TopologicalSpace A]
    (J : Ideal A),
    Prop)

#check (TopologicalRing.Ideal.isKilledByPowIdealOfDefinition_iff :
  ∀ {A : Type u} [CommRing A]
    [TopologicalSpace A] (J : Ideal A),
    IsKilledByPowIdealOfDefinition J ↔
      ∃ I : Ideal A, IsIdealOfDefinition I ∧ ∃ n : ℕ, 0 < n ∧ I * J ^ n = ⊥)

#check (TopologicalRing.Ideal.IsKilledByPowIdealOfDefinition.of_mul_pow :
  ∀ {A : Type u} [CommRing A] [TopologicalSpace A] {J I : Ideal A}
    (hI : IsIdealOfDefinition I) (n : ℕ) (hn : 0 < n) (h : I * J ^ n = ⊥),
    IsKilledByPowIdealOfDefinition J)

#check (TopologicalRing.Ideal.IsKilledByPowIdealOfDefinition.of_mul :
  ∀ {A : Type u} [CommRing A] [TopologicalSpace A] {J I : Ideal A}
    (hI : IsIdealOfDefinition I) (h : I * J = ⊥),
    IsKilledByPowIdealOfDefinition J)

#check (TopologicalRing.Ideal.IsKilledByPowIdealOfDefinition.spec :
  ∀ {A : Type u} [CommRing A] [TopologicalSpace A] {J : Ideal A}
    (h : IsKilledByPowIdealOfDefinition J),
    ∃ I : Ideal A, IsIdealOfDefinition I ∧ ∃ n : ℕ, 0 < n ∧ I * J ^ n = ⊥)

