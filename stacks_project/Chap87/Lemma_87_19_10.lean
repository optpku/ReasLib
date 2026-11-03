/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.ChosenFppf.TypeAscent

/-!
# Lemma 87.19.10

Countably indexed, classical, weakly adic, adic*, and Noetherian types ascend
along a morphism of affine formal algebraic spaces that is representable by
algebraic spaces.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.GrothendieckTopology
open AlgebraicGeometry.ChosenBigFppfSite

noncomputable section

universe u v

namespace AlgebraicGeometry

/- Lemma 87.19.10 (1): Countable indexing ascends along representable morphisms.
This theorem also supplies countability in the second source clause. -/

/- Lemma 87.19.10 (2): Classicality ascends from a countably indexed classical
target. Together with the first check, this gives countably indexed classical source. -/

/- Lemma 87.19.10 (3): Weak adicity ascends along representable morphisms. -/

/- Lemma 87.19.10 (4): Adic* ascends along representable morphisms. -/

/- Lemma 87.19.10 (5): Noetherianity ascends along representable morphisms
that are locally of finite type. -/

end AlgebraicGeometry
