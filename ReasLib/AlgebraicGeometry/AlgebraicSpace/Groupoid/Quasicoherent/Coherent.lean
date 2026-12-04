/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.ObjectProperty.Ind
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid.Quasicoherent
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Noetherian
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Flat
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Coherent.Category

/-!
# Coherence and quasi-coherent modules on groupoids

This module re-exports equivariant quasi-coherent modules on groupoids in algebraic
spaces and coherent module sheaves on the small étale presentation site. It also
exposes locally Noetherian algebraic spaces, flat morphisms, and the category-theoretic
construction of ind-objects for an object property.
-/

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace CategoryTheory SheafOfModules

universe u

namespace AlgebraicGeometry.GroupoidAlgebraicSpace.QCoh

end AlgebraicGeometry.GroupoidAlgebraicSpace.QCoh
