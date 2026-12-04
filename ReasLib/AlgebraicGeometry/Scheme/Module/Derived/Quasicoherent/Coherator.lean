/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Pretriangulated.BrownRepresentability
public import ReasLib.CategoryTheory.Pretriangulated.CompactObject.Generation
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Coproduct
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Perfect.Compact
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.Generation

/-!
# Tools for the derived coherator

This module reexports Brown representability and compact generation, together
with coproducts and the compact and perfect complex interfaces for derived
modules with quasicoherent cohomology. These are the ingredients for studying
the right adjoint to the inclusion of that subcategory in the ambient derived
category of modules.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.DerivedQCoh

end AlgebraicGeometry.Scheme.DerivedQCoh
