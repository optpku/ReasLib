/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Quasicoherent.InjectiveAcyclic
import StacksCheckRecall

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

universe u

open AlgebraicGeometry.AlgebraicSpace

/- Lemma 75.12.4 (1). Let `S` be a scheme. Let `X` be a Noetherian algebraic space
over `S`. If `J` is an injective object of `QCoh X`, then
`IsZero (cohomology U (Modules.restrict ((QCoh.inclusion X).obj J) j) p)` for `0 < p`
and every quasi-compact and quasi-separated algebraic space `U` étale over `X`. -/

section

-- Local instance justification (defeq pin): `HasInjectiveResolutions` and `higherDirectImage` pin the Abelian-induced `Preadditive`/`HasZeroMorphisms` instances for defeq of `higherDirectImage`.
attribute [local instance 2000] Abelian.toPreadditive Preadditive.preadditiveHasZeroMorphisms

/- Lemma 75.12.4 (2). Let `S` be a scheme. Let `X` be a Noetherian algebraic space
over `S`. If `J` is an injective object of `QCoh X`, then for any morphism
`f : X ⟶ Y` of algebraic spaces over `S` with `Y` quasi-separated we have
`IsZero (Modules.higherDirectImage f ((QCoh.inclusion X).obj J) p)` for `0 < p`. -/

end
