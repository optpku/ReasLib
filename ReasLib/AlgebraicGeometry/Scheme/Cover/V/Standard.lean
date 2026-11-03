/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Cover.Ph
public import ReasLib.AlgebraicGeometry.Scheme.Cover.StandardFpqc.Presentation
public import ReasLib.AlgebraicGeometry.Scheme.Cover.V.Basic

/-!
# Standard-cover bridges for valuative covers

This module relates the standard finite chart presentations already used for
fpqc and proper-surjective covers to the standard valuative-cover predicate.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

namespace StandardFpqcCover

variable {T : Scheme.{u}}

end StandardFpqcCover

namespace StandardPhCovering

variable {T : Scheme.{u}} [IsAffine T]

end StandardPhCovering

end AlgebraicGeometry
