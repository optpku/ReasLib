/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Perfect.LocallyFree
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Perfect
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Quasicoherent
public import ReasLib.AlgebraicGeometry.Scheme.Module.ResolutionProperty
import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Perfect.Bounded
import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Perfect.Characterization
import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.PseudoCoherent.Cohomology
import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.Comparison.AffineDiagonal
import ReasLib.AlgebraicGeometry.Scheme.Module.ResolutionProperty.AffineDiagonal

/-!
# Perfect complexes and the resolution property

This module re-exports perfectness for derived modules and bounded cochain
complexes with finite free or finite locally free terms. It also exposes the
resolution property of a scheme, which asks that every finite-type
quasi-coherent module be a quotient of a finite locally free module.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme

end AlgebraicGeometry.Scheme
