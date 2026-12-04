/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.GlobalSections.Additive
public import ReasLib.AlgebraicGeometry.RingedSite.Module.GlobalSections.Derived.Naturality
public import ReasLib.AlgebraicGeometry.Scheme.DeRham.Cohomology.AffineBase
public import ReasLib.AlgebraicGeometry.Scheme.DeRham.CupProduct
public import ReasLib.AlgebraicGeometry.Scheme.DeRham.DerivedPushforward
public import ReasLib.AlgebraicGeometry.Scheme.GlobalSections
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Exact.Homology

/-!
# Imports for pullback in relative de Rham cohomology

This module brings together relative de Rham cohomology over affine bases, the de Rham
cup product imports, and derived direct images. It also re-exports naturality for
derived global sections and the homology comparison for exact functors.
-/

-- Public linear maps retain private proof laws in their exposed implementations.
set_option backward.privateInPublic true

@[expose] public section

open AlgebraicGeometry CategoryTheory ComplexShape
open RingedSite.Hom

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.DeRham.Cohomology

-- Local instance justification (defeq pin): the total-derived direct-image unit must use the `ModuleDerived` presentation of `DerivedPushforward.derivedComplex`.

variable {X Y S T : Scheme.{u}} {f : X ⟶ Y} {a : X ⟶ S} {b : Y ⟶ T} {g : S ⟶ T}

end AlgebraicGeometry.Scheme.DeRham.Cohomology
