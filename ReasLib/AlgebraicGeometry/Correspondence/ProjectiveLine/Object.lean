/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Correspondence.Category
public import ReasLib.AlgebraicGeometry.Correspondence.ProjectiveLine

/-!
# The projective line in correspondence geometry

This module brings together Chow and graph correspondence imports with the geometry
of the projective line over a field. The projective-line imports provide its
self-product over the field and the constant endomorphism associated to a rational
point.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.Correspondence.ProjectiveLine

variable {k : Type u} [Field k]

end AlgebraicGeometry.Correspondence.ProjectiveLine
