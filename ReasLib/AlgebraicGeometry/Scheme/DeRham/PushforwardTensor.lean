/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.DeRham.CoefficientTensor
public import ReasLib.AlgebraicGeometry.Scheme.DeRham.Cohomology.Pullback
public import ReasLib.CategoryTheory.Functor.Derived.TensorComparison
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Pullback.KFlat.Monoidal
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Adjunction
public import ReasLib.CategoryTheory.Functor.Derived.Total.Triangulated

/-!
# Imports for tensor comparisons under de Rham direct image

This module collects tensor products of de Rham coefficient complexes and
pullback on de Rham cohomology. It also reexports the tensor comparison for
derived functors, monoidal pullback via K-flat complexes, and the derived
pullback and direct image adjunction on ringed sites.
-/

@[expose] public section
open AlgebraicGeometry CategoryTheory CategoryTheory.MonoidalCategory ComplexShape
open RingedSite.Hom
-- Local instance justification (defeq pin): the tensor counits use the canonical derived category of the coefficient sheaf presentation.

noncomputable section
universe u
namespace AlgebraicGeometry.Scheme.DeRham.CanonicalTensor

variable {X Y S T : Scheme.{u}} {f : X ⟶ Y} {p : X ⟶ S} {q : Y ⟶ T} {h : S ⟶ T}
variable (sq : CommSq f p q h)

-- Local instance justification (defeq pin): all derived functors below use this one coefficient morphism and its canonical underived adjunction.

-- Local instance justification (defeq pin): use the specified total-derived owners and their canonical units and counits throughout the tensor comparison.

-- Local instance justification (defeq pin): the adjunction mate uses the fixed total-derived pair, not a separately supplied adjunction.

-- Local instance justification (defeq pin): the total-right-derived shift is obtained from the fixed pointwise right-derived functor, whose values are given by K-injective resolutions.

-- Local instance justification (defeq pin): descend the tensor comparison of this concrete module pullback to homotopy objects, using its canonical invertibility theorem.

open Functor.LeftDerived

end AlgebraicGeometry.Scheme.DeRham.CanonicalTensor
