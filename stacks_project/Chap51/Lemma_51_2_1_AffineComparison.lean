/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.LocalCohomology.Affine
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.Support

@[expose] public section

open CategoryTheory
open CategoryTheory.DerivedCategory
open AlgebraicGeometry
open CategoryTheory.DerivedCategory.LocalCohomology

noncomputable section

universe u

#check (AlgebraicGeometry.Scheme.affineZeroLocus :
  ∀ {A : CommRingCat.{u}} (_ : Ideal A), TopologicalSpace.Closeds (Spec A))

