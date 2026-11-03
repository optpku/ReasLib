/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.ProperHenselian

open CategoryTheory Opposite
open CategoryTheory.Limits
open AlgebraicGeometry AlgebraicGeometry.Scheme

universe u

/- Lemma 59.91.2: if `(A, I)` is a henselian pair and `f : X ⟶ Spec A` is proper,
then restriction to the closed special fibre induces a bijection on étale global
sections for every sheaf of sets on `X`. -/

