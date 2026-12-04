/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Pullback
public import ReasLib.CategoryTheory.Sites.LocallyConstant.Finite

/-!
# Étale direct image and finite locally constant sheaves

This module re-exports finite morphisms of schemes, base change on small
étale sites, and the associated direct image of sheaves. It also re-exports
finite locally constant sheaves of sets, groups, and abelian groups, and
locally constant sheaves of modules with finite-type models.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u v w

namespace AlgebraicGeometry.Scheme

end AlgebraicGeometry.Scheme
