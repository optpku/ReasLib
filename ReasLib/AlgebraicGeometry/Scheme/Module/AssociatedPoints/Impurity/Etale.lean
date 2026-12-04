/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import ReasLib.AlgebraicGeometry.Scheme.Module.AssociatedPoints.Impurity
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.QuasiFinite
import ReasLib.AlgebraicGeometry.Scheme.Module.AssociatedPoints.Relative.BaseChange
import ReasLib.AlgebraicGeometry.Scheme.Morphism.QuasiFinite.EtaleNeighborhood

/-!
# Imports for étale-local impurity

This module re-exports quasi-coherent sheaves of modules, the associated-point
and étale neighbourhood tools for impurity, and quasi-finite morphisms of
schemes. The quasi-finite API combines the finite type and local quasi-finiteness
conditions and includes criteria at individual source points.
-/

@[expose] public section

open CategoryTheory
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Modules.Impurity

end AlgebraicGeometry.Scheme.Modules.Impurity
