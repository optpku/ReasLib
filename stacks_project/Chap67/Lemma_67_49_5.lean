/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Normalization.Absolute
import StacksCheckRecall

/-!
# Absolute normalization morphisms of algebraic spaces

The reusable construction and its properties are provided by the absolute
normalization owner; this file is the source-facing, tagged bridge.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme Limits

universe u

namespace AlgebraicGeometry.AlgebraicSpace

/- Lemma 67.49.5 (1): the normality assertion in source clause (1). -/

/- Lemma 67.49.5 (2): the integrality assertion in source clause (1). -/

/- Lemma 67.49.5 (3): agreement with scheme normalization. -/

/- Lemma 67.49.5 (4): the unique induced normalization map. -/

/- Lemma 67.49.5 (5): compatibility with smooth base change. -/

end AlgebraicGeometry.AlgebraicSpace
