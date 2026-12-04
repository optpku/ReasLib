/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Submersive
public import Mathlib.AlgebraicGeometry.Sites.Fpqc

/-!
# Universal submersiveness and the fpqc site

This module reexports the definition of a submersive morphism, one whose underlying
map of topological spaces is a quotient map. Universal submersiveness requires
this condition after every base change. The module also reexports the fpqc site
of schemes.
-/

@[expose] public section

universe u

open CategoryTheory

namespace AlgebraicGeometry.UniversallySubmersive

end AlgebraicGeometry.UniversallySubmersive
