/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import ReasLib.AlgebraicGeometry.Scheme.FieldExtension.RationalPoint
public import ReasLib.AlgebraicGeometry.Scheme.FiniteEtale.PointedBaseChange
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Cohomology.Restriction
public import ReasLib.AlgebraicGeometry.Scheme.Variety.Curve

/-!
# Imports for effacement by finite étale Galois covers

This module collects restriction in étale cohomology and base change for finite
étale Galois covers with a chosen rational point on the base. It also exposes
the APIs for rational points over field extensions, curves, smooth morphisms,
and finite-dimensional vector spaces.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ConcreteCategory
open CategoryTheory.PreGaloisCategory
open AlgebraicGeometry AlgebraicGeometry.Scheme

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Etale

end AlgebraicGeometry.Scheme.Etale
