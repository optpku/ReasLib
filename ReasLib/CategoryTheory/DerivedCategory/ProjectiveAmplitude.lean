/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.CategoryTheory.ObjectProperty.CompleteLattice
public import Mathlib.CategoryTheory.ObjectProperty.ClosedUnderIsomorphisms
public import ReasLib.Algebra.Homology.CochainComplex.Projective.Bounded
import Mathlib.Tactic.CrossRefAttribute

/-!
# Projective amplitude in a derived category

Projective amplitude is an isomorphism-stable object property of an arbitrary derived category.  The
source-facing representative formulation remains explicit, while the companion bundled statement
uses `CochainComplex.ProjectiveIn` so later constructions inherit support and projectivity
automatically.
@stack 0A5N
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe w v u

namespace CategoryTheory.DerivedCategory

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

/-- Definition 15.69.1 (2), abstract form: a derived object represented by projectives supported
in `[a, b]`. -/
@[stacks 0A5N "projective amplitude in a fixed interval"]
def projectiveAmplitudeIn (a b : ℤ) : ObjectProperty (DerivedCategory C) :=
  fun K ↦ ∃ (P : CochainComplex C ℤ) (_ : K ≅ DerivedCategory.Q.obj P),
    P.IsStrictlyGE a ∧ P.IsStrictlyLE b ∧ ∀ i : ℤ, Projective (P.X i)

/-- Object-level spelling of membership in a fixed projective-amplitude interval. -/
@[stacks 0A5N "object-level projective amplitude"]
abbrev HasProjectiveAmplitudeIn (K : DerivedCategory C) (a b : ℤ) : Prop :=
  projectiveAmplitudeIn (C := C) a b K

/-- Definition 15.69.1 (1), abstract form: objects with projective amplitude in some finite
interval. -/
@[stacks 0A5N "finite projective dimension"]
def finiteProjectiveDimension : ObjectProperty (DerivedCategory C) :=
  ⨆ a : ℤ, ⨆ b : ℤ, projectiveAmplitudeIn (C := C) a b

/-- Object-level spelling of the finite-projective-dimension property. -/
@[stacks 0A5N "object-level finite projective dimension"]
abbrev HasFiniteProjectiveDimension (K : DerivedCategory C) : Prop :=
  finiteProjectiveDimension (C := C) K

end CategoryTheory.DerivedCategory
