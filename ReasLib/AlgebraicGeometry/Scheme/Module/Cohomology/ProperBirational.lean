/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Birational.GenericPoints
public import ReasLib.AlgebraicGeometry.Scheme.Module.Cohomology.FiniteDescent

/-!
# Birational morphisms and scheme cohomology

This module re-exports the generic-point formulation of birationality.
A birational morphism bijects the generic points of the irreducible
components and induces isomorphisms on their local rings. The cohomology
imports also provide proper morphisms and the global-functions action on
scheme cohomology.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

namespace AlgebraicGeometry
namespace Scheme.Hom.ProperBirational

end Scheme.Hom.ProperBirational
end AlgebraicGeometry
