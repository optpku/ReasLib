/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.FormalCompletion

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.ModuleDerived.FormalCompletion

universe u

/- Situation 77.13.1: `A_lim` realizes `A = lim Aₙ`, the transition maps of `A`
are surjective with locally nilpotent kernels, and `SchemeRealization.toBase X` is proper, flat,
and of finite presentation. Each square defining `Xn n` is cartesian and
`p n : Xn n ⟶ X` is a closed immersion. The pseudo-coherent objects `K n` are
linked by derived-pullback isomorphisms `L(i n)^* K (n + 1) ≅ K n`. -/

