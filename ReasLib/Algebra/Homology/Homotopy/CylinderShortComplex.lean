/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Algebra.Homology.Homotopy.Cylinder
public import ReasLib.Algebra.Homology.Homotopy.CofiberShortComplex
import Mathlib.Tactic.CrossRefAttribute

/-!
@stack 01A3

# The degreewise split short complex of a chain-complex cylinder

The cylinder of a chain complex fits into a canonical degreewise split short complex
`A ⊞ A ⟶ A.cylinder ⟶ A⟦-1⟧`. This file exposes its structure maps, chosen splitting, and
connecting map. The universal property belongs to the generic `ShortComplex.DegreewiseSplitting`
API.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

noncomputable section

universe v u

namespace ChainComplex.cylinder

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasBinaryBiproducts C]

/-- The canonical inclusion `A ⊞ A ⟶ A.cylinder`. -/
@[stacks 01A3 "cylinder short-complex inclusion"]
def inclusion (A : ChainComplex C ℤ) : A ⊞ A ⟶ A.cylinder :=
  homotopyCofiber.inclusion (biprod.lift (𝟙 A) (-𝟙 A))

/-- The retraction of the cylinder inclusion in degree `n`. -/
@[stacks 01A3 "cylinder short-complex retraction component"]
def retractionApp (A : ChainComplex C ℤ) (n : ℤ) :
    A.cylinder.X n ⟶ (A ⊞ A).X n :=
  homotopyCofiber.retractionApp (biprod.lift (𝟙 A) (-𝟙 A)) n

end ChainComplex.cylinder

namespace ChainComplex.cylinder.shortComplex

variable {C : Type u} [Category.{v} C] [Abelian C]

end ChainComplex.cylinder.shortComplex
