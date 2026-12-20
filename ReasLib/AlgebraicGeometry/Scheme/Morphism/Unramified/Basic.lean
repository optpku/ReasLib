/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified

/-!
# Unramified scheme morphisms

This file owns the scheme-level unramified and G-unramified properties, built
from Mathlib's formal-unramifiedness and local finite-type/presentation APIs.
-/

@[expose] public section

open AlgebraicGeometry

universe u

namespace AlgebraicGeometry

variable {X S : Scheme.{u}} {f : X ⟶ S}

/-- A scheme morphism is unramified when it is formally unramified and locally of finite type. -/
class Unramified (f : X ⟶ S) : Prop extends FormallyUnramified f, LocallyOfFiniteType f

/-- A scheme morphism is G-unramified when it is formally unramified and locally of finite
presentation. -/
class GUnramified (f : X ⟶ S) : Prop extends FormallyUnramified f, LocallyOfFinitePresentation f

end AlgebraicGeometry
