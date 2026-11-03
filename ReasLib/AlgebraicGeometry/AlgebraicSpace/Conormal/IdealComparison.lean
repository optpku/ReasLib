/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Conormal.Basic
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Conormal.ClosedMap
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Pullback

/-!
# Comparison of the conormal sheaf with the restricted ideal sheaf

For an immersion of algebraic spaces, the coborder projection `I ⟶ I/I²` pulls
back to a morphism into the conormal sheaf. For a closed immersion this
assembles with the coborder factorization to a comparison
`(Modules.pullback i).obj (Hom.idealSheaf i) ⟶ Hom.conormalSheaf i`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

namespace Hom.Conormal

variable {S : Scheme.{u}}

end Hom.Conormal

end AlgebraicGeometry.AlgebraicSpace
