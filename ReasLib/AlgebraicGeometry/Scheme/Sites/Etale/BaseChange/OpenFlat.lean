/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.ConnectedFiberOpens
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.BaseChange.Flat
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.FiniteOpenDecomposition

/-!
# Connected fiber opens and étale covering conditions

This module collects conditions used with set-valued étale base change. They ask that
nonempty opens in each fiber be connected, that étale coverings admit factorizations
through étale objects over the base by quasi-compact morphisms with geometrically
connected fibers, or that affine étale objects decompose over the base as finite
disjoint unions of open subschemes.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Scheme.Etale.BaseChange

variable {X Y S T : Scheme.{u}}

end AlgebraicGeometry.Scheme.Etale.BaseChange
