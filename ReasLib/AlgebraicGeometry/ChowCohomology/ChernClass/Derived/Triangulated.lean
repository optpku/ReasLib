/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ChowCohomology.ChernClass.Derived.EnvelopeDescent
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Perfect.Triangulated
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Representative.Morphism
public import ReasLib.AlgebraicGeometry.ChowCohomology.Completion.Integral

/-!
# Triangulated imports for derived Chern classes

This module collects the envelope descent setting for derived Chern classes and
the completed integral Chow cohomology used for total classes. It also re-exports
interfaces for perfect objects in distinguished triangles and for derived
morphisms represented by maps of locally bounded, termwise finite locally free
complexes.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Pretriangulated

noncomputable section

universe u

namespace AlgebraicGeometry.ChernClass.Derived

open RingedSpace.ModuleDerived.Morphism

end AlgebraicGeometry.ChernClass.Derived
