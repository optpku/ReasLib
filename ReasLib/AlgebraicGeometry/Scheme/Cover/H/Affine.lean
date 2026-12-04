/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Cover.H
public import ReasLib.AlgebraicGeometry.Scheme.Cover.V.Covering
public import ReasLib.AlgebraicGeometry.Scheme.Cover.V.Standard
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FinitePresentation

/-!
# h covers over affine bases

This module re-exports h covering families, whose maps are locally of finite
presentation and form a proper-hypercovering family. It also exports valuative
covers described by standard refinements over affine opens, comparisons with
standard fpqc and proper-surjective covers, and finite presentation for scheme
morphisms.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.AffineFamilyOver

variable {T : Scheme.{u}} [IsAffine T]

end AlgebraicGeometry.AffineFamilyOver
