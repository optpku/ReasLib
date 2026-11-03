/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Module.AffineFppf
public import ReasLib.CategoryTheory.DerivedCategory.Functor.TotalRightDerived.Cochain

@[expose] public section

open CategoryTheory CategoryTheory.Functor Opposite ComplexShape

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.AffineFppf

variable (A : CommRingCat.{u})
variable [HasSheafify (bigAffineFppfTopology (Spec A)) AddCommGrpCat.{u}]

variable [HasDerivedCategory (AbelianSheaf A)] [HasDerivedCategory AddCommGrpCat.{u}]

end AlgebraicGeometry.Scheme.AffineFppf
