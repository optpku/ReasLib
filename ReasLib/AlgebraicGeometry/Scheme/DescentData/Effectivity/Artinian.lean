/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Artinian
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import ReasLib.AlgebraicGeometry.Scheme.DescentData.Effectivity

/-!
# Effectivity of Artinian scheme descent data

A descent datum along a quasi-compact flat surjective morphism is effective when
the scheme in its single covering-family component is locally Artinian.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u v

namespace AlgebraicGeometry.Scheme.DescentData
namespace IsEffective

end IsEffective
end AlgebraicGeometry.Scheme.DescentData
