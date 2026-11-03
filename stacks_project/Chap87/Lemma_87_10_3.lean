/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.ChosenFppf.TypeConditions
import StacksCheckRecall

/-!
# Lemma 87.10.3

Implications among types of affine formal algebraic spaces: Noetherian implies
adic*, adic* implies adic, adic implies weakly adic, weakly adic implies
classical, weakly adic implies countably indexed, and countably indexed
implies McQuillan.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.GrothendieckTopology
open AlgebraicGeometry.ChosenBigFppfSite

noncomputable section

universe u v

namespace AlgebraicGeometry

/- Lemma 87.10.3 (1): Let `X` be an affine formal algebraic space over a
scheme `S`. If `X` is Noetherian, then `X` is adic*. -/

/- Lemma 87.10.3 (2): Let `X` be an affine formal algebraic space over a
scheme `S`. If `X` is adic*, then `X` is adic. -/

/- Lemma 87.10.3 (3): Let `X` be an affine formal algebraic space over a
scheme `S`. If `X` is adic, then `X` is weakly adic. -/

/- Lemma 87.10.3 (4): Let `X` be an affine formal algebraic space over a
scheme `S`. If `X` is weakly adic, then `X` is classical. -/

/- Lemma 87.10.3 (5): Let `X` be an affine formal algebraic space over a
scheme `S`. If `X` is weakly adic, then `X` is countably indexed. -/

/- Lemma 87.10.3 (6): Let `X` be an affine formal algebraic space over a
scheme `S`. If `X` is countably indexed, then `X` is McQuillan. -/

end AlgebraicGeometry
