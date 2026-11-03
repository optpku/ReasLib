/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.ConnectedFiberOpens
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.BaseChange.Flat
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.FiniteOpenDecomposition

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Scheme.Etale.BaseChange

variable {X Y S T : Scheme.{u}}

end AlgebraicGeometry.Scheme.Etale.BaseChange
