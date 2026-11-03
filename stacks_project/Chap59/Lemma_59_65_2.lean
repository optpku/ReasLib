/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.FiniteTypeMonodromy
import StacksCheckRecall

public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme

universe u

/- Lemma 59.65.2: finite-type locally constant sheaves of `Λ`-modules on the small
étale site of an irreducible geometrically unibranch scheme `X` are equivalent to
finite `Λ`-modules with a continuous `π₁(X, x̄)`-action, for an arbitrary ring `Λ`. -/

