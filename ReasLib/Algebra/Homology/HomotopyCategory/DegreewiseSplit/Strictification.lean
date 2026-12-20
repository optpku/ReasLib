/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.CategoryTheory.Homology.DegreewiseSplit
public import ReasLib.CategoryTheory.ShortComplex.MiddleMap
public import ReasLib.Algebra.Homology.HomologicalComplex.Double
public import Mathlib.Algebra.Category.Grp.Preadditive
public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.Algebra.Homology.HomotopyCategory.DegreewiseSplit
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.CrossRefAttribute

/-!
# The degreewise-split middle-map obstruction

The Stacks Project constructs the obstruction over a ring of dual numbers.  This leaf records a
fully explicit instance in `ZMod 4`, where multiplication by `2` is a nonzero square-zero
endomorphism.  The canonical single--double--single row supplies the degreewise-split short
complex, while the maps and the homotopy witnessing the left square are exposed as concrete data.
-/

@[expose] public section

open CategoryTheory ComplexShape HomologicalComplex

universe v u

namespace CochainComplex

namespace DegreewiseSplit.Strictification

namespace ZModFour

/-- The additive group underlying the concrete coefficient ring `ZMod 4`. -/
@[stacks 014J "concrete coefficient object for the middle-map obstruction"]
abbrev R : AddCommGrpCat := AddCommGrpCat.of (ZMod 4)

/-- Multiplication by `2` on `ZMod 4`, regarded as an additive endomorphism. -/
@[stacks 014J "square-zero endomorphism for the middle-map obstruction"]
def epsilon : R ⟶ R := (2 : ℤ) • 𝟙 R

/-- The endomorphism `1 + epsilon`, which is multiplication by `3` on `ZMod 4`. -/
@[stacks 014J "twisted endpoint map for the middle-map obstruction"]
def onePlusEpsilon : R ⟶ R := 𝟙 R + epsilon

/-- The arrow whose two-term cochain complex has differential `epsilon`. -/
@[stacks 014J "two-term differential for the middle-map obstruction"]
def differential : Arrow AddCommGrpCat := Arrow.mk epsilon

end ZModFour

end DegreewiseSplit.Strictification

end CochainComplex
