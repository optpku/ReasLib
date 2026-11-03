/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.MorphismAlgebraization

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme

universe u

/- Lemma 30.28.3: A compatible system of morphisms on adic stages over a complete
Noetherian affine base algebraizes uniquely when the source is proper and the target
is separated of finite type. -/

