/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ChowGroup.Subspace

/-!
# Localization of Chow groups on algebraic spaces

Fixed-degree Chow maps associated to an open subspace and its reduced closed
complement, packaged as a short complex of abelian groups.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Hom.ChowLocalization

variable {S : Scheme.{u}} {B X : AlgebraicSpace S}
   [IsQuasiSeparated B]
variable (f : X ⟶ B) [QuasiSeparated f] [LocallyOfFiniteType f]

variable (δ : Points B → ℤ) 
variable (U : OpenSubspace X) (k : ℤ)

end AlgebraicGeometry.AlgebraicSpace.Hom.ChowLocalization
