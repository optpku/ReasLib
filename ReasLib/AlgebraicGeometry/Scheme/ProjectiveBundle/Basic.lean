/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import ReasLib.CategoryTheory.Monoidal.InvertibleQuotient.IsoClass
public import ReasLib.AlgebraicGeometry.Scheme.Module.Invertible.Basic
public import ReasLib.AlgebraicGeometry.Scheme.ProjectiveBundle.UniversalProperty
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Projective-bundle models

The universal property is the concrete map
`SymmetricPresentation.liftToQuotientClass`, with compatible target-isomorphism classes as its
codomain. A supplied `Representation` additionally records explicit lifts of these classes.
No raw-quotient equivalence is asserted, and no inverse is extracted from a representability
or bijectivity theorem.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.MonoidalCategory
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.ProjectiveBundle

variable {X P : Scheme.{u}} {ℰ : X.Modules} {π : P ⟶ X}

end AlgebraicGeometry.Scheme.ProjectiveBundle
