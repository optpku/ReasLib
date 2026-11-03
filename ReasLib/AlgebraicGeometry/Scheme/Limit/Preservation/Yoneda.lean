/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import Mathlib.AlgebraicGeometry.AffineTransitionLimit

public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.CategoryTheory.Yoneda
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.AlgebraicGeometry.Scheme.Limit.Preservation

/-!
# Limit preservation of a scheme's functor of points

This leaf records the canonical bridges between local finite presentation of a
scheme morphism and preservation by its functor of points of directed affine
limits, as well as directed limits with affine transition morphisms and
quasi-compact, quasi-separated stages. The underlying affine-limit-preservation
predicate lives in the sibling `Preservation` leaf and is independent of
representability.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Scheme.Over.Yoneda

end AlgebraicGeometry.Scheme.Over.Yoneda
