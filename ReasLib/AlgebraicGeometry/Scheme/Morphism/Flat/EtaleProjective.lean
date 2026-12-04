/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.FiniteLocallyFree.Rank
public import ReasLib.AlgebraicGeometry.Scheme.Module.Flat.EtaleProjective
public import ReasLib.AlgebraicGeometry.Scheme.Module.Pullback.Monoidal
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Flat


/-!
# Scheme flatness and projectivity in étale neighborhoods

This module re-exports pointwise flatness for scheme morphisms, together with
pointed étale refinement squares, relative flatness of scheme modules, and
projectivity for modules over rings. It also exposes constant rank for finite
locally free module sheaves and the unit and tensor comparisons for pullback
of scheme modules.
-/

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Hom

end AlgebraicGeometry.Scheme.Hom
