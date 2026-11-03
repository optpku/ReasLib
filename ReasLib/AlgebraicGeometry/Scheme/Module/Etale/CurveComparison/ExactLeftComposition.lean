/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Abelian.Projective.Resolution
public import Mathlib.CategoryTheory.Abelian.LeftDerived
public import ReasLib.Algebra.Homology.HomologicalComplex.PreservesHomology

@[expose] public section
open CategoryTheory CategoryTheory.Limits
noncomputable section

namespace ActualExactLeftComposition
variable {A B C : Type*} [Category* A] [Category* B] [Category* C]
variable [Abelian A] [Abelian B] [Abelian C]
variable (F : A ⥤ B) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
variable {M : A} (P : ProjectiveResolution M) (Q : ProjectiveResolution (F.obj M))

/-- Apply the actual exact coefficient functor to a projective resolution. -/
abbrev complex : ChainComplex B ℕ := (F.mapHomologicalComplex (ComplexShape.down ℕ)).obj P.complex

variable [HasProjectiveResolutions A] [HasProjectiveResolutions B] (G : B ⥤ C) [G.Additive]

end ActualExactLeftComposition

namespace ActualLeftDerived
variable {A B C : Type*} [Category* A] [Category* B] [Category* C]
variable [Abelian A] [Abelian B] [Abelian C] [HasProjectiveResolutions A]

/-- Exact postcomposition is compared using the actual projective-resolution homology maps. -/
def postcompObjIso (F : A ⥤ B) (G : B ⥤ C) [F.Additive] [G.Additive] [G.PreservesHomology]
    (n : ℕ) (M : A) : ((F ⋙ G).leftDerived n).obj M ≅ G.obj ((F.leftDerived n).obj M) :=
  let P := projectiveResolution M
  P.isoLeftDerivedObj (F ⋙ G) n ≪≫
    (HomologicalComplex.homologyFunctor C (ComplexShape.down ℕ) n).mapIso
      ((Functor.mapHomologicalComplexCompIso (Iso.refl (F ⋙ G)) (ComplexShape.down ℕ)).symm.app P.complex) ≪≫
    ((F.mapHomologicalComplex (ComplexShape.down ℕ)).obj P.complex).mapHomologyIso G n ≪≫
    G.mapIso (P.isoLeftDerivedObj F n).symm

end ActualLeftDerived
