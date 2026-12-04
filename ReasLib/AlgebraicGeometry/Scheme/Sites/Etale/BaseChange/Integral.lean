/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Integral
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.BaseChange.Set

/-!
# Integral morphisms and set-valued étale base change

This module re-exports integral morphisms of schemes and the canonical base-change map
for set-valued sheaves on small étale sites. For a cartesian square, that map compares
inverse image of direct image with direct image of inverse image.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Etale.BaseChange

end AlgebraicGeometry.Scheme.Etale.BaseChange
