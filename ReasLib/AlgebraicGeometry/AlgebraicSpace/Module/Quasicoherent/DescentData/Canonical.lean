/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.EssentialImage
public import ReasLib.CategoryTheory.ObjectProperty.FullSubcategory.Restriction
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Quasicoherent.DescentData.Pullback

/-!
# Canonical descent data for quasi-coherent modules on algebraic spaces

Quasi-coherent modules on an algebraic space restrict to canonical descent data along any
indexed family of morphisms of algebraic spaces. Effectivity is membership in the essential
image of this restriction functor.
-/

@[expose] public section

open CategoryTheory CategoryTheory.ObjectProperty
open AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace

noncomputable section

universe u v

namespace AlgebraicGeometry.AlgebraicSpace.QCoh

variable {I : Type v} {S : Scheme.{u}} {X : AlgebraicSpace S}

section
variable (Xᵢ : I → AlgebraicSpace S) (f : ∀ i, Xᵢ i ⟶ X)

namespace canonicalFunctor

end canonicalFunctor

namespace DescentData

end DescentData

end

namespace DescentData

variable {Xᵢ : I → AlgebraicSpace S} {f : ∀ i, Xᵢ i ⟶ X}

namespace IsEffective

end IsEffective

end DescentData

end AlgebraicGeometry.AlgebraicSpace.QCoh
