/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.FinitePresentation.FilteredColimit
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.QuasiCompact
import StacksCheckRecall

/-!
# Lemma 69.5.3

Hom out of a finitely presented module on a qcqs algebraic space commutes with filtered
colimits of `𝒪_X`-modules, and in particular with filtered colimits in `QCoh(𝒪_X)`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open AlgebraicGeometry.AlgebraicSpace

universe u

/- Lemma 69.5.3 (1): let `S` be a scheme. Let `X` be a quasi-compact and quasi-separated
algebraic space over `S`. Let `G` be a finitely presented `𝒪_X`-module. Then
`Hom_X(G, -)` commutes with filtered colimits of arbitrary `𝒪_X`-modules. -/

/- Lemma 69.5.3 (2): in particular, `Hom_X(G, -)` commutes with filtered colimits in
`QCoh(𝒪_X)`. -/

