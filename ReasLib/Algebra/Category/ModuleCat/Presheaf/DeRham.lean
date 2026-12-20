/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Presheaf.CommRing
public import ReasLib.RingTheory.Kaehler.DeRham.Map
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.ChangeOfRings

/-!
# De Rham complexes of commutative-ring presheaves

For a morphism `φ : O₁ ⟶ O₂` of commutative-ring presheaves, relative `p`-forms form a
presheaf of `O₂`-modules.  Restriction of scalars along `φ` gives the `O₁`-module presheaf which is
the degree-`p` term of the de Rham complex.
-/

@[expose] public section

noncomputable section

open CategoryTheory ComplexShape

universe u v

namespace PresheafOfModules.DeRham

variable {C : Type u} [Category.{v} C]
variable {O₁ O₂ : Cᵒᵖ ⥤ CommRingCat.{max u v}}

/-- Restriction from `O₂`-module presheaves to `O₁`-module presheaves along `φ`. -/
@[stacks 0FKM "restriction along a morphism of commutative-ring presheaves"]
abbrev restriction (φ : O₁ ⟶ O₂) :=
  PresheafOfModules.restrictScalars (presheafStructureMap φ)

end PresheafOfModules.DeRham
