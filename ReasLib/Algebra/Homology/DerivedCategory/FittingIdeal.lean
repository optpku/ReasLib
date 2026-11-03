/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Data.Int.Range
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import ReasLib.Algebra.Homology.DerivedCategory.PseudoCoherent.Model
public import ReasLib.LinearAlgebra.Matrix.MinorIdeal.Basic

@[expose] public section

open CategoryTheory

noncomputable section

namespace CategoryTheory.DerivedCategory

/-- A bounded-above finite-free coordinate presentation of an object of `D(R)`. -/
structure FittingPresentation.{u} {R : Type u} [CommRing R]
    (E : DerivedCategory (ModuleCat R)) where
  /-- The bounded-above cochain complex representing the derived object. -/
  model : CochainComplex (ModuleCat R) ℤ
  /-- A degree above which the model vanishes. -/
  upperBound : ℤ
  /-- The model vanishes strictly above `upperBound`. -/
  vanishesAbove : ∀ i : ℤ, upperBound < i → Limits.IsZero (model.X i)
  /-- The ranks of the chosen finite-free coordinates. -/
  rank : ℤ → ℕ
  /-- Chosen coordinates on every term of the model. -/
  termIso : ∀ i : ℤ, model.X i ≅ ModuleCat.of R (Fin (rank i) → R)
  /-- The comparison identifying the model with the derived object. -/
  represents : DerivedCategory.Q.obj model ≅ E

universe u

variable {R : Type u} [CommRing R]

namespace FittingPresentation

/-- Build a fitting presentation from a bounded-above model and explicit finite-free
coordinates. -/
def ofModel {E : DerivedCategory (ModuleCat R)}
    (model : CochainComplex (ModuleCat R) ℤ) (upperBound : ℤ)
    (vanishesAbove : ∀ i : ℤ, upperBound < i → Limits.IsZero (model.X i))
    (rank : ℤ → ℕ)
    (termIso : ∀ i : ℤ, model.X i ≅ ModuleCat.of R (Fin (rank i) → R))
    (represents : DerivedCategory.Q.obj model ≅ E) : FittingPresentation E :=
  { model, upperBound, vanishesAbove, rank, termIso, represents }

/-- The alternating sum of the displayed ranks from degree `p + 1` through the upper bound. -/
def alternatingTailRank {E : DerivedCategory (ModuleCat R)}
    (P : FittingPresentation E) (p : ℤ) : ℤ :=
  ((Int.range (p + 1) (P.upperBound + 1)).map fun j ↦
    (-1 : ℤ) ^ Int.toNat (j - (p + 1)) * (P.rank j : ℤ)).sum

/-- The minor size `Int.toNat (-k + P.alternatingTailRank p)`, with the alternating tail
computed from the ranks `P.rank (p + 1)`, `P.rank (p + 2)`, and so on. -/
def minorSize {E : DerivedCategory (ModuleCat R)}
    (P : FittingPresentation E) (p k : ℤ) : ℕ :=
  Int.toNat (-k + P.alternatingTailRank p)

/-- The matrix of the degree-`p` differential in the chosen finite-free coordinates. -/
def matrix {E : DerivedCategory (ModuleCat R)}
    (P : FittingPresentation E) (p : ℤ) :
    Matrix (Fin (P.rank (p + 1))) (Fin (P.rank p)) R :=
  LinearMap.toMatrix' <|
    ((P.termIso p).inv ≫ P.model.d p (p + 1) ≫ (P.termIso (p + 1)).hom).hom

/-- The determinantal ideal attached to a finite-free presentation in degrees `p` and `p + 1`. -/
def ideal {E : DerivedCategory (ModuleCat R)}
    (P : FittingPresentation E) (p k : ℤ) : Ideal R :=
  Matrix.minorIdeal (P.minorSize p k) (P.matrix p)

end FittingPresentation

/-- The canonical fitting ideal of a derived module, obtained as the infimum of the ideals
computed from all bounded-above finite-free coordinate presentations. -/
def fittingIdeal (E : DerivedCategory (ModuleCat R)) (p k : ℤ) : Ideal R :=
  sInf (Set.range fun P : FittingPresentation E ↦ P.ideal p k)

end CategoryTheory.DerivedCategory
