/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.QuasiFinite
public import ReasLib.AlgebraicGeometry.Scheme.PreRelation.QuotientSheaf.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.Size
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Extension.Standard.Sheaf
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Standard.Subcanonical
public import ReasLib.SetTheory.Cardinal.Bound

/-!
# Locally quasi-finite slices of scheme equivalence relations

An equivalence relation on a scheme over a base, with flat and locally finitely
presented projections, admits a slice whose restricted projections are additionally
locally quasi-finite and whose fppf quotient sheaf is unchanged.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open scoped Cardinal AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.PreRelation

end AlgebraicGeometry.Scheme.PreRelation
