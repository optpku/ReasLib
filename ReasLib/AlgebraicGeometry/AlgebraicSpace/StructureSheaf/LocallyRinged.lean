/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.StructureSheaf.CommRing
public import ReasLib.Algebra.Category.Ring.Sheaf.LocallyRinged
public import Mathlib.CategoryTheory.Sites.LeftExact

/-!
# Structure sheaves and locally ringed sites

This module brings together the commutative-ring-valued structure presheaf on the small étale
site of an algebraic space and the site-theoretic local unit condition for sheaves of
commutative rings. The presheaf assigns to each étale scheme its ring of global sections.
The local unit condition says that each section is locally a unit or has unit complement.
The module also re-exports left exactness results for sheafification.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

end AlgebraicGeometry.AlgebraicSpace
