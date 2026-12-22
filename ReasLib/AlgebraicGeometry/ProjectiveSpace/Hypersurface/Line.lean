/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ProjectiveSpace.Hypersurface
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import ReasLib.AlgebraicGeometry.ProjectiveSpace.LinearSubspace
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.FiniteFreeRetract
public import ReasLib.CategoryTheory.Monoidal.Flat
public import ReasLib.CategoryTheory.Monoidal.Invertible.Closed
public import ReasLib.AlgebraicGeometry.Scheme.Divisor.LocallyPrincipal
public import ReasLib.AlgebraicGeometry.Scheme.IdealSubobject
public import ReasLib.AlgebraicGeometry.Scheme.Module.Intersection.Twist
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Defs

/-!
# Lines on smooth projective hypersurfaces

Containment, Cartier divisors, associated sheaves, and self-intersection of lines
on smooth hypersurfaces in projective three-space.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.ProjectiveSpace
open AlgebraicGeometry.Scheme.IdealSheafData
open AlgebraicGeometry.Scheme.Modules.Intersection
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.ProjectiveSpace.Hypersurface

/-- Algebraic containment of a linear line in the hypersurface `V₊(F)`: the degree-`d` form lies
in the homogeneous ideal of the two linear forms. -/
def containsLine {k : Type u} [Field k] (F : MvPolynomial (Fin (3 + 1)) k)
    (ℓL : Fin 2 → MvPolynomial (Fin (3 + 1)) k) (hL : ∀ i, ℓL i ∈ grading k 3 1) : Prop :=
  F ∈ (lineIdeal ℓL hL).toIdeal

end AlgebraicGeometry.ProjectiveSpace.Hypersurface
