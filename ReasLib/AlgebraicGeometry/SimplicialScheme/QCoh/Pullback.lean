/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.SimplicialScheme.QCoh.Basic
public import ReasLib.CategoryTheory.ObjectProperty.FullSubcategory.Restriction

/-!
# Quasi-coherent pullback along a morphism of simplicial schemes

Restriction of `modulePullback` to the full subcategory of quasi-coherent
modules on the Zariski ringed site of a simplicial scheme.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.ObjectProperty

noncomputable section

universe u

namespace AlgebraicGeometry.SimplicialObject

namespace QCoh

end QCoh

end AlgebraicGeometry.SimplicialObject
