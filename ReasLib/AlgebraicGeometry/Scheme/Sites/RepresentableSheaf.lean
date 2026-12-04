/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.CategoryTheory.MorphismProperty.Representable
public import Mathlib.CategoryTheory.Sites.Over
public import Mathlib.CategoryTheory.Sites.Sheaf

/-!
# Representable sheaves on schemes

This module re-exports the fpqc and fppf topologies on schemes and their subcanonicality,
which makes the functor of points of every scheme a sheaf for both topologies. It also
re-exports the general theory of relatively representable morphisms, along with sheaves
and the induced topologies on over categories.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace AlgebraicGeometry

end AlgebraicGeometry
