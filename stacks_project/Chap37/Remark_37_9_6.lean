/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Deformation.IdentityTarget
import StacksCheckRecall

@[expose] public section

open CategoryTheory TopologicalSpace
open scoped AlgebraicGeometry

noncomputable section

universe u

/- Remark 37.9.6 (1): when the target thickening is `𝟙 Y`, every prescribed conormal
map is zero. -/

/- Remark 37.9.6 (2): for the identity target thickening, local deformations are exactly
the `S`-morphisms whose restriction along `i` agrees with `a`. -/

section

variable {X X' Y : AlgebraicGeometry.Scheme.{u}}
variable (S : AlgebraicGeometry.Scheme.{u}) (i : X ⟶ X') (a : X ⟶ Y)
  [X.Over S] [X'.Over S] [Y.Over S]
  [AlgebraicGeometry.IsFirstOrderThickening i]
  [i.IsOver S] [a.IsOver S]

/- Remark 37.9.6 (3): the internal-Hom parameter sheaf acts on the specialized
deformation sheaf through its canonical pseudo-torsor. -/

end
