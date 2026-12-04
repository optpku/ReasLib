/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.Embedding.Functor
public import ReasLib.Algebra.Homology.Embedding.UpNatMonoidal
public import ReasLib.AlgebraicGeometry.RingedSpace.DeRham.DifferentialOperator
public import ReasLib.AlgebraicGeometry.Scheme.Differentials.Quasicoherent
public import ReasLib.AlgebraicGeometry.Scheme.Module.DifferentialOperator.Derived.Coefficients

/-!
# Imports for complexes in the de Rham Künneth comparison

This module brings together the differential-operator description of the
relative de Rham differential and the coefficient setting for deriving complexes
of differential operators. It also re-exports tensor compatibility for extending
nonnegatively graded cochain complexes by zero to integer degrees.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory ComplexShape
open SheafOfModules.RingedSite
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.DeRham.Kunneth

variable {S X : Scheme.{u}}

end AlgebraicGeometry.Scheme.DeRham.Kunneth
