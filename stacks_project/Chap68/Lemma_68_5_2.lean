/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ZariskiLocalConditions

/-!
# Zariski locality of conditions on algebraic spaces

If `P` is one of the properties (α), (β), (γ), (δ), (ε), (ζ), or (θ) of
algebraic spaces from Lemma 68.5.1, and `X = ⋃ 𝒰.X i` is a Zariski open
covering with each `𝒰.X i` satisfying `P`, then `X` satisfies `P`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u v

/- Lemma 68.5.2 (1): let `S` be a scheme and `X` an algebraic space over `S`.
If `X = ⋃ 𝒰.X i` is a Zariski open covering and each `𝒰.X i` has property (α),
then `X` has property (α). -/

/- Lemma 68.5.2 (2): let `S` be a scheme and `X` an algebraic space over `S`.
If `X = ⋃ 𝒰.X i` is a Zariski open covering and each `𝒰.X i` has property (β),
then `X` has property (β). -/

/- Lemma 68.5.2 (3): let `S` be a scheme and `X` an algebraic space over `S`.
If `X = ⋃ 𝒰.X i` is a Zariski open covering and each `𝒰.X i` is decent
(property (γ)), then `X` is decent. -/

/- Lemma 68.5.2 (4): let `S` be a scheme and `X` an algebraic space over `S`.
If `X = ⋃ 𝒰.X i` is a Zariski open covering and each `𝒰.X i` is reasonable
(property (δ)), then `X` is reasonable. -/

/- Lemma 68.5.2 (5): let `S` be a scheme and `X` an algebraic space over `S`.
If `X = ⋃ 𝒰.X i` is a Zariski open covering and each `𝒰.X i` is very reasonable
(property (ε)), then `X` is very reasonable. -/

/- Lemma 68.5.2 (6): let `S` be a scheme and `X` an algebraic space over `S`.
If `X = ⋃ 𝒰.X i` is a Zariski open covering and each `𝒰.X i` is absolutely
Zariski locally quasi-separated (property (ζ)), then `X` is absolutely
Zariski locally quasi-separated. -/

/- Lemma 68.5.2 (7): let `S` be a scheme and `X` an algebraic space over `S`.
If `X = ⋃ 𝒰.X i` is a Zariski open covering and each `𝒰.X i` is a scheme
(property (θ)), then `X` is a scheme. -/

