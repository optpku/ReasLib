/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.ChosenFppf.AffineAscent
import StacksCheckRecall

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.GrothendieckTopology
open AlgebraicGeometry

universe u v

/- Lemma 87.19.9 (1): Let `S` be a scheme. Let `Y` be an affine formal
algebraic space. Let `f : X ⟶ Y` be a map of sheaves on `(Sch/S)_fppf` which
is representable and affine. Then `X` is an affine formal algebraic space. -/

/- Lemma 87.19.9 (2): Let `S` be a scheme. Let `Y` be an affine formal
algebraic space. Let `f : X ⟶ Y` be a map of sheaves on `(Sch/S)_fppf` which
is representable and affine. If `Y` is countably indexed, then `X` is
countably indexed. -/

/- Lemma 87.19.9 (3): Let `S` be a scheme. Let `Y` be an affine formal
algebraic space. Let `f : X ⟶ Y` be a map of sheaves on `(Sch/S)_fppf` which
is representable and affine. If `Y` is countably indexed and classical, then
`X` is countably indexed and classical. -/

/- Lemma 87.19.9 (4): Let `S` be a scheme. Let `Y` be an affine formal
algebraic space. Let `f : X ⟶ Y` be a map of sheaves on `(Sch/S)_fppf` which
is representable and affine. If `Y` is weakly adic, then `X` is weakly adic. -/

/- Lemma 87.19.9 (5): Let `S` be a scheme. Let `Y` be an affine formal
algebraic space. Let `f : X ⟶ Y` be a map of sheaves on `(Sch/S)_fppf` which
is representable and affine. If `Y` is adic*, then `X` is adic*. -/

/- Lemma 87.19.9 (6): Let `S` be a scheme. Let `Y` be an affine formal
algebraic space. Let `f : X ⟶ Y` be a map of sheaves on `(Sch/S)_fppf` which
is representable and affine. If `Y` is Noetherian and `f` is locally of finite
type, then `X` is Noetherian. -/

