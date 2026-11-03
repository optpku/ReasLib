/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Quot.Numerical
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.SchemeOver.Flat
public import stacks_project.Chap99.«99_8_1_1_Functor»

/-! # Numerical Quot loci and the legacy schemes-over interface -/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open CategoryTheory.MonoidalCategory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Quot

variable {S : Scheme.{u}} {X B : AlgebraicSpace S}

/-- Flatness of a presheaf morphism on schemes over an algebraic space. -/
abbrev IsFlatOnSchemesOver {F G : (SchemesOver B)ᵒᵖ ⥤ Type (u + 1)}
    (φ : F ⟶ G) : Prop := SchemeOver.IsFlat φ

variable (f : X ⟶ B) [FinitePresentation f] [Separated f]
variable   {I : Type u}
variable  (P : I → ℤ) 

variable   (Pℤ : ℤ → ℤ)

end AlgebraicGeometry.AlgebraicSpace.Quot
