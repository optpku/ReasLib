/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Group.Equiv.Defs
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Restrict
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.AbelianSupport

/-!
# Excision for supported étale sections

An étale morphism identifying a closed subscheme with a closed image induces
a canonical additive equivalence of sections supported in those subschemes.
-/

public section

open CategoryTheory Opposite
open AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Etale

variable {X : Scheme.{u}} (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u})
variable {U U' : X.Etale} (φ : U' ⟶ U) {Z' : Scheme.{u}} (ι : Z' ⟶ U'.left)
variable [IsClosedImmersion ι] [IsClosedImmersion (ι ≫ φ.left)]

namespace SupportExcision

/-- The portion of the inverse image of the composite closed image outside the original image. -/
private def residualClosedSet : Set U'.left :=
  (φ.left ⁻¹' Set.range (ι ≫ φ.left)) \ Set.range ι

end SupportExcision

variable {X : Scheme.{u}} (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u})

end AlgebraicGeometry.Scheme.Etale

end
