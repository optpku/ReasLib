/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Cancellation
import StacksCheckRecall

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace

universe u

/- Lemma 67.12.2 (1): let `S` be a scheme and let `Z ⟶ Y ⟶ X` be morphisms of
algebraic spaces over `S`. If `Z ⟶ X` is representable, locally of finite type,
locally quasi-finite, separated, and a monomorphism, then so is `Z ⟶ Y`. -/

/- Lemma 67.12.2 (2): if `Z ⟶ X` is an immersion and `Y ⟶ X` is locally
separated, then `Z ⟶ Y` is an immersion. -/

/- Lemma 67.12.2 (3): if `Z ⟶ X` is a closed immersion and `Y ⟶ X` is
separated, then `Z ⟶ Y` is a closed immersion. -/

