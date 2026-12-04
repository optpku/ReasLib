/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Cohomology.Restriction
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Cohomology.ConstantPullback
public import ReasLib.AlgebraicGeometry.Scheme.FieldExtension.Basic
public import ReasLib.CategoryTheory.Sites.AbelianSheaf.Torsion
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.FieldTheory.IsSepClosed

/-!
# Étale cohomology setup for proper schemes under field extension

This module re-exports base change of a scheme along the map of spectra of
a field extension. It also exposes restriction of abelian étale sheaves and
the identification of the pullback of a constant sheaf with the constant
sheaf on the source. Proper morphisms, separably closed fields, and locally
torsion sheaves complete the setup.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.Scheme CategoryTheory.Sheaf

universe u

namespace AlgebraicGeometry.Scheme.Etale

end AlgebraicGeometry.Scheme.Etale

end
