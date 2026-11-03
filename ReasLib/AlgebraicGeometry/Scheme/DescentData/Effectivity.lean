/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.EssentialImage
public import ReasLib.AlgebraicGeometry.Scheme.DescentData

/-!
# Effective scheme descent data

Effectivity is expressed as membership in the essential image of the canonical
pullback descent functor.
-/

@[expose] public section

open CategoryTheory

universe u v

namespace AlgebraicGeometry.Scheme.DescentData

variable {I : Type v} {S : Scheme.{u}}
variable {X : I → Scheme.{u}} {f : ∀ i, X i ⟶ S}

namespace IsEffective

end IsEffective

end AlgebraicGeometry.Scheme.DescentData
