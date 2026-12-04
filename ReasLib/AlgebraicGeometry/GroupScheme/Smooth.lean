/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Group.Differentials
public import ReasLib.AlgebraicGeometry.Scheme.Algebraic
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Smooth.Differentials
public import ReasLib.AlgebraicGeometry.Scheme.OverField

/-!
# Imports for smoothness of group schemes

This module re-exports schemes over a field and their finite-type predicates,
along with the modules for group scheme differentials and differentials of
smooth morphisms. The group differential construction includes the section
of the first projection given by `g ↦ (g, e)`, where `e` is the unit.
-/

@[expose] public section

universe u

open AlgebraicGeometry CategoryTheory

namespace AlgebraicGeometry.GroupScheme

end AlgebraicGeometry.GroupScheme
