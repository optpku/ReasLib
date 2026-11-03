/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.SimplicialScheme.QCoh.Pullback
public import ReasLib.AlgebraicGeometry.SimplicialScheme.QCoh.Pushforward
public import ReasLib.CategoryTheory.ObjectProperty.FullSubcategory.Restriction.Adjunction

/-!
# Adjunction for quasi-coherent modules on simplicial schemes

The pullback-pushforward adjunction for quasi-coherent modules along a
cartesian morphism of simplicial schemes with flat cofaces and quasi-compact
quasi-separated components.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.ObjectProperty Opposite
open scoped Simplicial

noncomputable section

universe u

namespace AlgebraicGeometry.SimplicialObject

end AlgebraicGeometry.SimplicialObject
