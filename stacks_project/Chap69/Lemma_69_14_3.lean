/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Coherent.Devissage
import StacksCheckRecall

/-!
# Lemma 69.14.3

On a Noetherian algebraic space, every coherent module admits a finite filtration by
coherent subsheaves whose successive quotients are pushforwards of ideal sheaves on
reduced closed subspaces with irreducible underlying space.
-/

@[expose]
public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.Modules

noncomputable section

universe u

/- Lemma 69.14.3: let `S` be a scheme, let `X` be a Noetherian algebraic space over
`S`, and let `F` be a coherent `𝒪_X`-module. There exists a filtration
`0 = F_0 ⊂ ⋯ ⊂ F_m = F` by coherent subsheaves such that for each `j` there is a
reduced closed subspace `Z_j ⊂ X` with `|Z_j|` irreducible and an ideal sheaf
`I_j ⊂ 𝒪_{Z_j}` with `F_j / F_{j-1} ≅ (Z_j ⟶ X)_* I_j`. -/

