/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.AdicCompletion.Polynomial
public import ReasLib.Algebra.Category.CommAlgCat.TopologicallyFiniteType

/-!
# Polynomial completions as topologically finite type algebras

The `I`-adic completions `A[x_1, …, x_r]^∧` of finite-variable polynomial
rings, realized as `IAdicRestrictedPowerSeries (Fin r) I`, and the existence
of presentations of topologically finite type algebras as quotients of such completions.
-/

@[expose] public section

open CommAlgCat.TopologicallyFiniteType

noncomputable section

universe u

namespace Algebra.TopologicallyFiniteType

variable {A : Type u} [CommRing A]

end Algebra.TopologicallyFiniteType

namespace CommAlgCat.TopologicallyFiniteType

variable {A : Type u} [CommRing A]

end CommAlgCat.TopologicallyFiniteType
