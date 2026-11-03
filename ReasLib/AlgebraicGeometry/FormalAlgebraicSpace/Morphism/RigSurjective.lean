/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.AdicSpfSquare
public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.Morphism.FiniteType
public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.Pullback

/-!
# Rig-surjective morphisms of formal algebraic spaces

A locally of finite type morphism of locally Noetherian formal algebraic spaces
is rig-surjective when every adic test map from the formal spectrum of a complete
discrete valuation ring lifts after an extension of complete discrete valuation
rings.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FormalAlgebraicSpace
  CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.FormalAlgebraicSpace

namespace RigSurjective

end RigSurjective

end AlgebraicGeometry.FormalAlgebraicSpace
