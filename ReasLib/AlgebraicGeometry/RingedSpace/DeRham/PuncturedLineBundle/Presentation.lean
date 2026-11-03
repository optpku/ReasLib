/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.DeRham.Map
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.ClosedImmersion.Complement
public import ReasLib.AlgebraicGeometry.Scheme.VectorBundle.LineBundle.ZeroSection
public import Mathlib.Algebra.Homology.Embedding.Extend
public import Mathlib.Algebra.Homology.HomologicalComplexBiprod
public import Mathlib.Algebra.Homology.HomotopyCategory.Shift

/-!
# Presentations of the weight-zero de Rham complex of a punctured line bundle

This file defines the punctured total space of a line bundle, its pushed-forward relative
de Rham complex, and explicit local-presentation data for its weight-zero subcomplex.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits ComplexShape
open AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.DeRham.PuncturedLineBundle

variable {S X : Scheme.{u}} (f : X ⟶ S) (ℒ : X.Modules)

namespace WeightZeroDeRham

end WeightZeroDeRham

end AlgebraicGeometry.RingedSpace.DeRham.PuncturedLineBundle
