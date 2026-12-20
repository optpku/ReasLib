/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.AlgebraicGeometry.ResidueField

/-!
# Completely decomposed families of scheme morphisms

A family of morphisms to a scheme is completely decomposed if, for each point of the
target, its canonical morphism from the spectrum of its residue field lifts to some
member of the family. Thus some member has a rational point over the residue field
in the fiber over each target point.

`CompletelyDecomposedFamily` expresses this condition for an indexed family, and
`Scheme.Hom.CompletelyDecomposed` specializes it to a single morphism.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open AlgebraicGeometry
open scoped AlgebraicGeometry

universe u v w

namespace AlgebraicGeometry

/-- A family of scheme morphisms to `T` is completely decomposed if every canonical
residue-field point of `T` lifts through some member of the family. -/
class CompletelyDecomposedFamily {I : Type v} {T : Scheme.{u}}
    (X : I → Scheme.{u}) (π : ∀ i, X i ⟶ T) : Prop where
  /-- Every canonical residue-field point of the target lifts through a family member. -/
  exists_lift : ∀ t : T, ∃ i, ∃ s : Spec (T.residueField t) ⟶ X i,
    s ≫ π i = T.fromSpecResidueField t

namespace CompletelyDecomposedFamily

end CompletelyDecomposedFamily

namespace Scheme.Hom

/-- A scheme morphism is completely decomposed when its singleton family is completely
decomposed. -/
abbrev CompletelyDecomposed {X T : Scheme.{u}} (f : X ⟶ T) : Prop :=
  CompletelyDecomposedFamily
    (fun _ : PUnit.{1} ↦ X)
    (fun _ : PUnit.{1} ↦ f)

namespace CompletelyDecomposed

end CompletelyDecomposed

end Scheme.Hom

end AlgebraicGeometry
