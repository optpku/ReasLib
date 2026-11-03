/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Compactification.UpperShriek.Composition
import StacksCheckRecall

@[expose] public section

open CategoryTheory
open AlgebraicGeometry

noncomputable section

universe u

/- Lemma 48.16.3: for composable morphisms `f : X ⟶ Y` and `g : Y ⟶ Z` in
`Scheme.FiniteTypeSeparatedOver S`, there is a canonical natural isomorphism
`(f ≫ g) ! ≅ g ! ⋙ f !`. -/

/- The comparison maps in these statements satisfy the geometric mate
specifications of 0AA0; their compatibility is a theorem of 0ATQ/0ATR. -/

