/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Normalization.BaseChange
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Smooth
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.QuasiCompact.BaseChange
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Separation.BaseChange

/-!
# Smooth base change of relative normalization

Formation of the relative-normalization factorization of a quasi-compact
quasi-separated morphism of algebraic spaces commutes with smooth base change:
the canonical comparison from the normalization of the pulled-back morphism to
the pullback of the normalization is a unique isomorphism of triangles.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace Limits

universe u

namespace AlgebraicGeometry.AlgebraicSpace

namespace Hom

end Hom

end AlgebraicGeometry.AlgebraicSpace
