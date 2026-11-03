/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Pullback.Triangulated
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.NaiveCotangent.Transitivity
public import ReasLib.CategoryTheory.DerivedCategory.Ext
public import ReasLib.CategoryTheory.DerivedCategory.Functor.TotalLeftDerived

/-!
# Functoriality of derived Ext¹ along ringed-space pullback and coefficient maps

The maps `L(g)^*` and `L(g)^* F[0] ⟶ G[0]` induced by `g : Y ⟶ X` and an
`𝒪_Y`-linear coefficient map `c` act on `Ext⁽1⁾(Q NL[f], Q(F[0]))`, while
precomposition along `L(g)^* NL[f] ⟶ NL[g ≫ f]` acts on
`Ext⁽1⁾(Q NL[g ≫ f], Q(G[0]))`.
-/

@[expose] public section

open CategoryTheory
open AlgebraicGeometry.RingedSpace
open AlgebraicGeometry.RingedSpace.Hom
open scoped AlgebraicGeometry DerivedExt RingedSpaceDerivedPullback

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.Thickening

variable {S X Y : RingedSpace.{u}}

variable {F : X.Modules} {G : Y.Modules}

end AlgebraicGeometry.RingedSpace.Thickening
