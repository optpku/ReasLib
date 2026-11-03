/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.Perfect.Pushforward
import StacksCheckRecall

universe u

/- Lemma 75.14.3: Let `S` be a scheme. Let `(U ⊂ X, j : V → X)` be an elementary
distinguished square of algebraic space over `S`. Let `E` be a perfect object of
`D(𝒪_V)` supported on `j⁻¹(T)` where `T = |X| \ |U|`. Then `Rj_*E` is a perfect object
of `D(𝒪_X)`. -/

