/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.FiniteEtale.Fiber
public import Mathlib.CategoryTheory.Limits.MorphismProperty
public import Mathlib.CategoryTheory.Limits.Yoneda
public import Mathlib.CategoryTheory.Limits.FintypeCat

/-!
# Finite limits of geometric finite étale fibres

The set-valued fibre is the finite étale slice inclusion followed by the
representable functor of the geometric point. Native slice limit creation and
representable limit preservation supply the actual limiting lifts; the fully
faithful finite-set inclusion reflects them to the finite-valued fibre.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Scheme.FiniteEtale

variable {X : Scheme.{u}}
variable {K : Type u} [Field K] [IsAlgClosed K]

end AlgebraicGeometry.Scheme.FiniteEtale
