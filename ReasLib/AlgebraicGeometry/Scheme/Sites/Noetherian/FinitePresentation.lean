/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.CategoryTheory.Yoneda
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Extension.Conditions
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Noetherian
import Mathlib.Tactic.CrossRefAttribute

/-!
# Finite-presentation conditions for locally Noetherian sites

This module brings together locally Noetherian sites and the conditions for
extending presheaves from full subcategories of schemes over a base. These
conditions include containing, up to isomorphism over the base, affine schemes
locally of finite presentation over its affine opens.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Over

end AlgebraicGeometry.Scheme.Over
