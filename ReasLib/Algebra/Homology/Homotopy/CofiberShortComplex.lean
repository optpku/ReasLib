/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Homology.HomotopyCofiber
public import ReasLib.CategoryTheory.Homology.DegreewiseSplit.Chain
import Mathlib.Tactic.CrossRefAttribute

/-!
# The degreewise split short complex of a homotopy cofiber

For a chain map `φ : K ⟶ L`, its homotopy cofiber fits into the canonical degreewise split
short complex

`L ⟶ HomologicalComplex.homotopyCofiber φ ⟶ K⟦-1⟧`.

The chosen splitting identifies the associated chain connecting map with `φ⟦-1⟧'`.  This is the
generic owner underlying mapping-cone and cylinder long exact sequences.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

noncomputable section

universe v u

namespace ChainComplex.homotopyCofiber

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasBinaryBiproducts C]
variable {K L : ChainComplex C ℤ}

/-- The canonical inclusion `L ⟶ HomologicalComplex.homotopyCofiber φ`. -/
@[stacks 01A3 "homotopy-cofiber short-complex inclusion"]
def inclusion (φ : K ⟶ L) : L ⟶ HomologicalComplex.homotopyCofiber φ :=
  HomologicalComplex.homotopyCofiber.inr φ

/-- The retraction of the homotopy-cofiber inclusion in degree `n`. -/
@[stacks 01A3 "homotopy-cofiber short-complex retraction component"]
def retractionApp (φ : K ⟶ L) (n : ℤ) :
    (HomologicalComplex.homotopyCofiber φ).X n ⟶ L.X n :=
  HomologicalComplex.homotopyCofiber.sndX φ n

end ChainComplex.homotopyCofiber

namespace ChainComplex.homotopyCofiber.shortComplex

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {K L : ChainComplex C ℤ}

end ChainComplex.homotopyCofiber.shortComplex
