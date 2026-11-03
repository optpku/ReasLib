/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Cone.Construction
import StacksCheckRecall

@[expose] public section

universe u

open CategoryTheory
open TopologicalSpace

/- Definition 27.7.1: let `S` be a scheme and let `𝒜` be a quasi-coherent graded
`𝒪_S`-algebra such that `𝒪_S ≅ 𝒜 0`. Its associated cone, or affine cone, is
`C(𝒜) = underlineSpec_S(𝒜)`, the relative spectrum of its underlying quasi-coherent
`𝒪_S`-algebra. Here `P` is an explicit chosen relative-spectrum model. -/

/- The affine-cone construction from a valid chosen relative-spectrum model. -/

/- The explicit grading data includes the degree-zero identification and unit compatibility. -/
#check
  (AlgebraicGeometry.Scheme.GradedQcAlgebra :
    AlgebraicGeometry.Scheme.{u} → Type (u + 1))

/- The proposition that total-algebra multiplication agrees with homogeneous multiplication. -/
#check (AlgebraicGeometry.Scheme.GradedQcAlgebra.algebraRespectsGradingProp :
    ∀ (S : AlgebraicGeometry.Scheme.{u})
      (A : AlgebraicGeometry.Scheme.GradedQcAlgebra S), Prop)

/- The proposition that the chosen degree-zero identification preserves the unit. -/
#check (AlgebraicGeometry.Scheme.GradedQcAlgebra.degreeZeroUnitCompatibleProp :
    ∀ (S : AlgebraicGeometry.Scheme.{u})
      (A : AlgebraicGeometry.Scheme.GradedQcAlgebra S), Prop)

/- The canonical degree component of a quasi-coherent-algebra morphism. -/
#check (AlgebraicGeometry.Scheme.GradedQcAlgebra.degreeMap :
    ∀ (S : AlgebraicGeometry.Scheme.{u})
      {A B : AlgebraicGeometry.Scheme.GradedQcAlgebra S}
      (f : A.algebra ⟶ B.algebra) (n : ℕ),
      A.degreePiece n ⟶ B.degreePiece n)

/- The proposition that a fixed algebra morphism preserves two explicit gradings. -/
#check (AlgebraicGeometry.Scheme.GradedQcAlgebra.IsGradedHom :
    ∀ (S : AlgebraicGeometry.Scheme.{u})
      {A B : AlgebraicGeometry.Scheme.GradedQcAlgebra S}
      (f : A.algebra ⟶ B.algebra), Prop)

/- The explicit data owner for a chosen relative-spectrum model. -/
#check
  (AlgebraicGeometry.Scheme.RelativeSpectrumOver :
    {S : AlgebraicGeometry.Scheme.{u}} → S.QcAlgebraUnder → Type (u + 1))

/- The universal relative-spectrum point carried by a chosen model. -/
#check (AlgebraicGeometry.Scheme.RelativeSpectrumOver.point :
    ∀ {S : AlgebraicGeometry.Scheme.{u}} {A : S.QcAlgebraUnder}
      (P : AlgebraicGeometry.Scheme.RelativeSpectrumOver A),
      AlgebraicGeometry.Scheme.relativeSpectrumPair A P.scheme)

/- The validity predicate for a fixed chosen relative-spectrum model. -/

/- The scheme underlying a chosen relative-spectrum model. -/
#check
  (AlgebraicGeometry.Scheme.relativeSpec :
    ∀ {S : AlgebraicGeometry.Scheme.{u}} {A : S.QcAlgebraUnder}
      (_P : AlgebraicGeometry.Scheme.RelativeSpectrumOver A),
      AlgebraicGeometry.Scheme.{u})

/- The universal point of a chosen relative-spectrum model. -/
#check (AlgebraicGeometry.Scheme.relativeSpecPoint :
    ∀ {S : AlgebraicGeometry.Scheme.{u}} {A : S.QcAlgebraUnder}
      (P : AlgebraicGeometry.Scheme.RelativeSpectrumOver A),
      AlgebraicGeometry.Scheme.relativeSpectrumPair A
        (AlgebraicGeometry.Scheme.relativeSpec P))

/- The structural morphism of a chosen relative-spectrum model. -/
#check (AlgebraicGeometry.Scheme.relativeSpecπ :
    ∀ {S : AlgebraicGeometry.Scheme.{u}} {A : S.QcAlgebraUnder}
      (P : AlgebraicGeometry.Scheme.RelativeSpectrumOver A),
      P.scheme ⟶ S)

/- The complete laws satisfied by an explicit nonnegative grading. -/

/- The identity algebra morphism preserves an explicit grading. -/

/- Composition preserves grading-compatible algebra morphisms. -/

/- The universal point of a valid chosen model represents the relative-spectrum functor. -/

/- The structural morphism of a valid chosen model realizes the relative spectrum. -/

