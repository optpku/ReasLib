/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Sheaf
public import Mathlib.CategoryTheory.MorphismProperty.Local

/-!
# Sheaf conditions and target locality for monomorphism arguments

This module reexports categorical locality for morphism properties and the sheaf
conditions on the fpqc and Zariski sites of schemes. In particular, it exposes
the fpqc sheaf property for representable presheaves over a base scheme, so maps
over the base can be compared after an fpqc cover.
-/

@[expose] public section

universe u

open CategoryTheory

namespace AlgebraicGeometry.Monomorphisms

end AlgebraicGeometry.Monomorphisms
