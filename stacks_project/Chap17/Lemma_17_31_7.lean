/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.NaiveCotangent.Transitivity
import StacksCheckRecall

@[expose] public section

/-! Lemma 17.31.7 (0E1Z): composable morphisms `X ⟶ Y ⟶ Z` of ringed spaces have a canonical
map from `f^* NL(Y/Z)` to the mapping cocone of `NL(X/Z) ⟶ NL(X/Y)`.  It is an isomorphism on
`H⁰` and an epimorphism on `H⁻¹`, producing the canonical six-term exact sequence. -/

