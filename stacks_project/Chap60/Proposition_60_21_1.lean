/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Crystalline.Affine
public import ReasLib.AlgebraicGeometry.Crystalline.Affine.PolynomialCohomology
public import ReasLib.AlgebraicGeometry.Crystalline.Completed.Site
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Crystalline AlgebraicGeometry.Scheme.Modules
open CrystallineModuleSheaf

universe u

variable {A : Type u} [CommRing A] {C : Type u} [CommRing C] [Algebra A C]

/-- Compatibility spelling for the ideal sheaf on `Spec A` associated with `IA`. -/
abbrev specIdealEqOfIdealTop (IA : Ideal A) (I : (Spec.{u} (.of A)).IdealSheafData) : Prop :=
  Affine.idealCompatible IA I

/-- Compatibility spelling for divided powers transported along `ΓSpecIso`. -/
abbrev specDividedPowersEq (IA : Ideal A) (γA : DividedPowers IA)
    (I : (Spec.{u} (.of A)).IdealSheafData)
    (γS : ∀ V : (Spec.{u} (.of A)).affineOpens, DividedPowers (I.ideal V)) : Prop :=
  Affine.dividedPowersCompatible IA γA I γS

/-- Compatibility spelling for the structure map induced by `algebraMap A C`. -/
abbrev IsCanonicalCrisStructureMap
    (I : (Spec.{u} (.of A)).IdealSheafData)
    (x₀ : Spec.{u} (.of C) ⟶ I.subscheme) : Prop :=
  Affine.structureMapCompatible I x₀

/- Proposition 60.21.1: for the affine crystalline setup, a locally quasi-coherent
crystalline module sheaf with surjective closed-immersion comparisons has derived
global sections computed by the polynomial-envelope complex `M(0) → M(1) → ⋯`. -/

