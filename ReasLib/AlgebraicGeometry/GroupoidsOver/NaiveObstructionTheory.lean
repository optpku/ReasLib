/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidsOver.ObjectOverAffineOpen
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Lifts
public import ReasLib.AlgebraicGeometry.GroupoidsOver.InfinitesimalDeformation.Functoriality
public import ReasLib.AlgebraicGeometry.GroupoidsOver.CanonicalElement
public import ReasLib.RingTheory.Extension.Cotangent.NaiveComplex.Augmentation
public import ReasLib.RingTheory.Extension.Cotangent.NaiveComplex.DerivedFunctoriality
public import ReasLib.RingTheory.Extension.Cotangent.NaiveComplex.SquareZeroComparison
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.Ext.Restriction
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.Restriction.Composition
public import ReasLib.Algebra.Category.ModuleCat.Ulift.Restriction
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure

/-! # Naive obstruction theories for categories fibred in groupoids -/

@[expose] public section

open CategoryTheory AlgebraicGeometry Functor DerivedCategory

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidsOver

variable {S : Scheme.{u}} {X : GroupoidsOver S}

namespace NaiveObstructionTheory

variable [IsLocallyNoetherian S] 

end NaiveObstructionTheory

end AlgebraicGeometry.GroupoidsOver
