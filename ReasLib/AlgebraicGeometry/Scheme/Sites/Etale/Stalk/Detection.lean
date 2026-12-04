/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Sites.EtalePoint
public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.CategoryTheory.Sites.Sheafification

/-!
# Detection by stalks on the small étale site

This module reexports the conservative family of site points defined by
maps from spectra of separably closed fields. The associated stalk
functors jointly detect isomorphisms of sheaves. The module also exposes
the general sheafification API and the abelian category results for
abelian groups.
-/

open CategoryTheory AlgebraicGeometry

@[expose] public section

universe u

namespace AlgebraicGeometry.Scheme.Etale

variable {S : Scheme.{u}}

end AlgebraicGeometry.Scheme.Etale
