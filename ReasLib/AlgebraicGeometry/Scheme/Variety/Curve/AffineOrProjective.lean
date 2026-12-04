/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Variety.Curve
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Projective.Basic

/-!
# Curves and projective presentations

This module re-exports the definition of a curve as a variety over a field of
Krull dimension one. It also exports projective presentations of morphisms by
closed immersions into projective bundles over the target.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

namespace AlgebraicGeometry.Curve

variable {k : Type u} [Field k]

end AlgebraicGeometry.Curve
