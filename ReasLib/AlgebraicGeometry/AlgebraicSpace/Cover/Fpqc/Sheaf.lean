/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Cover.Fpqc
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Fpqc
public import Mathlib.CategoryTheory.Sites.EffectiveEpimorphic

/-!
# Fpqc coverings and sheaves on algebraic spaces

This module reexports the definitions of fpqc covering families of algebraic
spaces and the functor-of-points infrastructure for fpqc descent, together
with Mathlib's site theory for effective epimorphic families. An fpqc covering
family consists of flat morphisms whose pullback along every map from an
affine scheme admits a standard fpqc refinement.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicSpace Limits

universe u v w

namespace AlgebraicGeometry.AlgebraicSpace

namespace FpqcCovering

end FpqcCovering

end AlgebraicGeometry.AlgebraicSpace
