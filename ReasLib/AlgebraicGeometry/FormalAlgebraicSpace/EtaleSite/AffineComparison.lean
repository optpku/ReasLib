/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.Reduction.Affine
public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.AffineEtaleOver
public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.EtaleSite.Comparison
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.Affine

/-! # Affine étale comparison for formal algebraic spaces -/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty
open AlgebraicGeometry.AffineFormalAlgebraicSpace

noncomputable section

universe u

namespace AlgebraicGeometry.FormalAlgebraicSpace

variable {S : Scheme.{u}} {X : (Over S)ᵒᵖ ⥤ Type u} 

namespace ReductionData

end ReductionData

end AlgebraicGeometry.FormalAlgebraicSpace
