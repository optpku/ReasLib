/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.CommRingCat.Under.ModuleValuedFunctor.Tangent
import StacksCheckRecall

universe u

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct ZeroObject

variable {A : CommRingCat.{u}}

/- Lemma 46.4.3 (1): `F(B[N])` canonically decomposes as `F(B) ⊞ TF(B, N)`. -/

/- Lemma 46.4.3 (2): `TF(B, N)` is the kernel of `F(B[N]) ⟶ F(B)`. -/

/- Lemma 46.4.3 (3): the tangent kernel is a `B`-module whose inclusion into
`F(B[N])` is `B`-linear. -/

/- Lemma 46.4.3 (4): `TF` is functorial in algebra-module pairs `(B, N)`. -/

/- Lemma 46.4.3 (5): the maps `N ⊗[B] F(B) ⟶ TF(B, N)` form a transformation
of functors on algebra-module pairs. -/

/- Lemma 46.4.3 (6): `TF(B, 0)` is a zero object. -/

/- Lemma 46.4.3 (7): a zero map `N ⟶ N'` induces the zero tangent map. -/

