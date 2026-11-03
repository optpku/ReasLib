/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Etale.GaloisModule
public import ReasLib.FieldTheory.Galois.Cohomology.Coefficients
public import ReasLib.FieldTheory.Galois.Cohomology.Units
public import ReasLib.CategoryTheory.Action.ModuleCat.OpenStabilizer.DerivedInvariants
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Cohomology.Comparison
public import ReasLib.AlgebraicGeometry.Scheme.Module.Picard.UniqueFactorization
public import ReasLib.AlgebraicGeometry.Scheme.Module.Cohomology.Affine
public import Mathlib.CategoryTheory.Sites.ConstantSheaf

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.Action ModuleCat
open AlgebraicGeometry
open AlgebraicGeometry.Scheme.Etale.Small

universe u

noncomputable section

namespace GaloisCohomology

variable (K Ksep : Type u) [Field K] [Field Ksep]
  [Algebra K Ksep] [IsSepClosure K Ksep]

end GaloisCohomology

end
