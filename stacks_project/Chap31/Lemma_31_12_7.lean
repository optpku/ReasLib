/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Reflexive.Exact
import StacksCheckRecall

@[expose] public section

universe u

/- Lemma 31.12.7: let `X` be an integral locally Noetherian scheme and let
`0 → S.X₁ → S.X₂ → S.X₃` be exact with monic first map and coherent terms. If `S.X₂` is
reflexive and `S.X₃` is torsion-free, then `S.X₁` is reflexive. -/

