/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.DeRham.PuncturedLineBundle.Exact
public import ReasLib.AlgebraicGeometry.RingedSpace.DeRham.PuncturedLineBundle.LogarithmicNormalization
public import ReasLib.AlgebraicGeometry.Scheme.DeRham.FirstChern
public import Mathlib.Algebra.Homology.DerivedCategory.ShortExact

@[expose] public section

open CategoryTheory ComplexShape
open AlgebraicGeometry Scheme.DeRham Scheme.DeRham.DerivedPushforward

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.DeRham.PuncturedLineBundle

-- Local instance justification (defeq pin): localization and the connecting morphism use the canonical module-sheaf derived category of DerivedPushforward.derivedComplex.

variable {S X : Scheme.{u}} (f : X ⟶ S) (ℒ : X.Modules)

end AlgebraicGeometry.RingedSpace.DeRham.PuncturedLineBundle
