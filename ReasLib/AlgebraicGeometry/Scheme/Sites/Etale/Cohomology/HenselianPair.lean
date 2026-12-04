/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Cohomology.Restriction
public import ReasLib.CategoryTheory.Sites.AbelianSheaf.Torsion
public import Mathlib.RingTheory.Henselian

/-!
# Étale cohomology background for Henselian pairs

This module brings together Henselian pairs, restriction of abelian étale
sheaves along a scheme morphism, and locally torsion coefficients. A sheaf is
locally torsion when each section becomes torsion after restriction to a cover.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry AlgebraicGeometry.Scheme

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Etale

end AlgebraicGeometry.Scheme.Etale
