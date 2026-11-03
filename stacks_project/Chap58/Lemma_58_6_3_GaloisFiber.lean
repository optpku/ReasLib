/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import stacks_project.Chap58.Lemma_58_2_2_GaloisFiber
public import stacks_project.Chap58.Lemma_58_3_3_Fiber
public import stacks_project.Chap58.Lemma_58_3_1
public import stacks_project.Chap58.Lemma_58_5_5
public import stacks_project.Chap58.Lemma_58_5_5_Fiber
public import Mathlib.CategoryTheory.Conj
public import Mathlib.Topology.Algebra.Category.ProfiniteGrp.Basic
public import ReasLib.AlgebraicGeometry.Scheme.FundamentalGroup.Galois
public import ReasLib.AlgebraicGeometry.Scheme.Etale.FiniteGaloisEquivalence

@[expose] public section

open CategoryTheory
open AlgebraicGeometry
open AlgebraicGeometry.Scheme.Etale
open scoped FintypeCatDiscrete

universe u

variable (K Kbar Ksep : Type u)
variable [Field K] [Field Kbar] [Field Ksep]
variable [Algebra K Kbar] [Algebra K Ksep] [Algebra Ksep Kbar]
variable [IsScalarTower K Ksep Kbar] [IsAlgClosed Kbar] [IsSepClosure K Ksep]
variable (Y Z : Scheme.FiniteEtale (Spec (.of K)))
variable (morphism : Y ⟶ Z) (element : finiteEtaleSepFiber K Ksep Y)

#check (AlgebraicGeometry.Scheme.Etale.specFieldGeometricPoint K Kbar :
  Scheme.GeometricPoint (Spec (.of K)))
#check (AlgebraicGeometry.Scheme.Etale.finiteEtaleSepFiber K Ksep Y : Type u)

