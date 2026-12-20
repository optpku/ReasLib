/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.CategoryTheory.Functor.PointwiseBifunctor
public import Mathlib.Algebra.Homology.Bifunctor
public import Mathlib.Algebra.Homology.HomologySequence
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.Tactic.CrossRefAttribute

/-!
@stack 07MC

# Cohomology products for heterogeneous coefficient bifunctors

This is the bifunctor-level core of the cup-product boundary formalism.  The coefficient
operation is an explicit `T : A ⥤ B ⥤ D`; in particular, a module tensor product may have input
categories in different universes.  The concrete cocycle map is exposed first, while its chain
compatibility and descent laws remain proposition-valued statements.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open ComplexShape HomologicalComplex

noncomputable section

universe uA vA uB vB uD vD

namespace HomologicalComplex.CohomologyCup.Bifunctor

variable {A : Type uA} [Category.{vA} A] [Abelian A]
variable {B : Type uB} [Category.{vB} B] [Abelian B]
variable {D : Type uD} [Category.{vD} D] [Abelian D]
variable {T : A ⥤ B ⥤ D}
variable [T.PreservesZeroMorphisms] [∀ X, (T.obj X).PreservesZeroMorphisms]
variable {K : CochainComplex A ℤ} {L : CochainComplex B ℤ} {H : CochainComplex D ℤ}
variable [HomologicalComplex.HasMapBifunctor K L T (up ℤ)]

/-! ### Cocycles and induced cohomology maps -/

/-- The concrete map on two cocycles associated to a heterogeneous chain pairing. -/
@[stacks 07MC "heterogeneous chain pairing on cocycles"]
noncomputable abbrev cocycleMap
    (γ : HomologicalComplex.mapBifunctor K L T (up ℤ) ⟶ H) (p q : ℤ) :
    (T.obj (K.cycles p)).obj (L.cycles q) ⟶ H.X (p + q) :=
  (T.map (K.iCycles p)).app (L.cycles q) ≫
    (T.obj (K.X p)).map (L.iCycles q) ≫
    HomologicalComplex.ιMapBifunctor K L T (up ℤ) p q (p + q) rfl ≫ γ.f (p + q)

/-! ### Boundary compatibility -/

variable {SF : ShortComplex (CochainComplex A ℤ)} {SG : ShortComplex (CochainComplex B ℤ)}
variable [HomologicalComplex.HasMapBifunctor SF.X₁ SG.X₂ T (up ℤ)]
variable [HomologicalComplex.HasMapBifunctor SF.X₁ SG.X₃ T (up ℤ)]
variable [HomologicalComplex.HasMapBifunctor SF.X₂ SG.X₁ T (up ℤ)]
variable [HomologicalComplex.HasMapBifunctor SF.X₂ SG.X₂ T (up ℤ)]
variable [HomologicalComplex.HasMapBifunctor SF.X₃ SG.X₁ T (up ℤ)]

end HomologicalComplex.CohomologyCup.Bifunctor

end
