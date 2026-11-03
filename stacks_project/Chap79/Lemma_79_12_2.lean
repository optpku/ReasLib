/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FinitePart.OpenImmersion
import StacksCheckRecall

/-! # Canonical injectivity of finite-part sheaves along open immersions -/

open CategoryTheory AlgebraicGeometry AlgebraicSpace Limits Opposite

universe u

/- Lemma 79.12.2. An open immersion over the target induces a canonical injective
map of finite-part fppf sheaves, sending each pair `(a, Z)` to `(a, j(Z))`. -/

