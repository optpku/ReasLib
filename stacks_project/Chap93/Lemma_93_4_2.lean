/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalDeformation.FiniteProjective.RimSchlessinger
import StacksCheckRecall

/-!
# Rim-Schlessinger condition for finite projective modules

Example 93.4.1 satisfies (RS), so each residue-fibre slice `Def_V` is a deformation
category.
-/

@[expose] public section

open CategoryTheory Functor

universe u

/- Lemma 93.4.2 (1): the category `F` of finite projective modules from Example 93.4.1
satisfies the Rim-Schlessinger condition (RS). -/

/- Lemma 93.4.2 (2): in particular, `Def_V` is a deformation category for any
finite-dimensional vector space `V` over `k`. -/

