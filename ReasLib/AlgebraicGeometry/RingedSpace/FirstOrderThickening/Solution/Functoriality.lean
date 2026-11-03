/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.NaiveCotangent.Ext
public import ReasLib.AlgebraicGeometry.RingedSpace.FirstOrderThickening.Solution.AlgebraExtension
public import ReasLib.AlgebraicGeometry.RingedSpace.FirstOrderThickening.FittingMap

/-!
# Functoriality of square-zero f⁻¹𝒪_S-algebra extensions of ringed spaces

A morphism of ringed spaces over `(S, 𝒪_S)` compatible with `g` and a
coefficient map `c : g^* F ⟶ G` exists if and only if the Ext¹ classes of
the two identity-base extensions agree in `Ext⁽1⁾(L(g)^* NL[f], G)`.
-/

@[expose] public section

open CategoryTheory
open AlgebraicGeometry.RingedSpace
open AlgebraicGeometry.RingedSpace.Hom
open AlgebraicGeometry.RingedSpace.Thickening
open AlgebraicGeometry.RingedSpace.Thickening.Solution
open scoped AlgebraicGeometry DerivedExt RingedSpaceDerivedPullback

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.Thickening

variable {S X Y : RingedSpace.{u}}
variable {f : X ⟶ S} {g : Y ⟶ X}
variable {F : X.Modules} {G : Y.Modules}

namespace RelativeDiagram

end RelativeDiagram

namespace Solution

end Solution

end AlgebraicGeometry.RingedSpace.Thickening
