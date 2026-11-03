/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RelativeHom.Etale
import StacksCheckRecall

/-!
# Étale covering of relative Hom

If `Z ⟶ B` is finite locally free and `X' ⟶ X` is étale over `B`, then
`Mor_B(Z, X') ⟶ Mor_B(Z, X)` is representable by algebraic spaces and étale,
and is surjective when `X' ⟶ X` is.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits
open AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.RelativeHom

universe u

/- Lemma 97.10.3 (1): let `S` be a scheme and let `Z ⟶ B` and `X' ⟶ X ⟶ B` be
morphisms of algebraic spaces over `S`. If `X' ⟶ X` is étale and `Z ⟶ B` is
finite locally free, then `Mor_B(Z, X') ⟶ Mor_B(Z, X)` is representable by
algebraic spaces and étale. -/

/- Lemma 97.10.3 (2): if in addition `X' ⟶ X` is surjective, then
`Mor_B(Z, X') ⟶ Mor_B(Z, X)` is surjective. -/

