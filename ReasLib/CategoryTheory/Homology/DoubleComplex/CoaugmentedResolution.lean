/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Homology.Embedding.Extend
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
public import ReasLib.CategoryTheory.Homology.DoubleComplex.ProductTotal

/-!
# Total Complexes of Coaugmented Coresolutions

@stack 0H0Q
@stack 0EYX
@stack 0E1Q
@stack 09J0

This file specializes the axis-comparison API to a cochain complex of cochain complexes reindexed
along `ComplexShape.embeddingUpNat`. Both coproduct and product totalizations use the same
zeroth-column map, so the coaugmentation relation is stated once and reused by both constructions.
-/

@[expose] public section

open CategoryTheory Limits ComplexShape HomologicalComplex
open scoped HomologicalComplex₂

noncomputable section

universe v u

namespace HomologicalComplex₂.CoaugmentedResolution

section ComparisonMaps

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C]

/-- The cohomological double complex obtained by extending the outer degree of a cochain complex
of cochain complexes from `ℕ` to `ℤ`. -/
@[stacks 0E1Q, stacks 09J0 "reindexed coaugmented coresolution"]
abbrev bicomplex (A : CochainComplex (CochainComplex C ℤ) ℕ) :
    HomologicalComplex₂ C (up ℤ) (up ℤ) :=
  A.extend embeddingUpNat

/-- Reindexing a cochain complex of cochain complexes from outer degree `ℕ` to the
cohomological double-complex grading `ℤ`. -/
@[stacks 0E1Q, stacks 09J0 "functorial reindexing of a coaugmented coresolution"]
abbrev bicomplexFunctor :
    CochainComplex (CochainComplex C ℤ) ℕ ⥤ HomologicalComplex₂ C (up ℤ) (up ℤ) :=
  embeddingUpNat.extendFunctor (CochainComplex C ℤ)

/-- The map of reindexed double complexes induced by a map of cochain complexes of cochain
complexes. -/
@[stacks 0E1Q, stacks 09J0 "map of reindexed coaugmented coresolutions"]
abbrev bicomplexMap {A B : CochainComplex (CochainComplex C ℤ) ℕ} (f : A ⟶ B) :
    bicomplex A ⟶ bicomplex B :=
  bicomplexFunctor.map f

/-- The canonical identification between the zeroth column of the reindexed coresolution and its
original degree-zero cochain complex. -/
@[stacks 0E1Q, stacks 09J0 "coaugmented zeroth-column identification"]
noncomputable abbrev zeroColumnIso
    (A : CochainComplex (CochainComplex C ℤ) ℕ) :
    (bicomplex A).X 0 ≅ A.X 0 :=
  A.extendXIso embeddingUpNat rfl

/-- The map into the zeroth column of the reindexed coresolution induced by a coaugmentation
`M ⟶ A.X 0`. -/
@[stacks 0E1Q, stacks 09J0 "coaugmentation zeroth-column map"]
noncomputable abbrev zeroColumnMap
    {M : CochainComplex C ℤ} (A : CochainComplex (CochainComplex C ℤ) ℕ)
    (coaugmentation : M ⟶ A.X 0) :
    M ⟶ (bicomplex A).X 0 :=
  coaugmentation ≫ (zeroColumnIso A).inv

/-- The short complex consisting of a coaugmentation and the first differential of its
coresolution. -/
@[stacks 0E1Q "the initial short complex of a coaugmented coresolution"]
abbrev shortComplex
    {M : CochainComplex C ℤ} (A : CochainComplex (CochainComplex C ℤ) ℕ)
    (coaugmentation : M ⟶ A.X 0) (h_coaugmentation : coaugmentation ≫ A.d 0 1 = 0) :
    ShortComplex (CochainComplex C ℤ) :=
  { X₁ := M
    X₂ := A.X 0
    X₃ := A.X 1
    f := coaugmentation
    g := A.d 0 1
    zero := h_coaugmentation }

namespace ToTotal

end ToTotal

namespace ToProductTotal

end ToProductTotal

end ComparisonMaps

section Opcycles

variable {C : Type u} [Category.{v} C] [Preadditive C] [CategoryWithHomology C]

/-- The shifted rowwise cokernel complex associated to a cochain complex of cochain complexes. -/
@[stacks 09J0 "shifted rowwise cokernel complex"]
abbrev opcycles (A : CochainComplex (CochainComplex C ℤ) ℕ) (q : ℤ) :
    CochainComplex C ℕ :=
  ((opcyclesFunctor C (up ℤ) (q + 1)).mapHomologicalComplex (up ℕ)).obj A

end Opcycles

section Abelian

variable {C : Type u} [Category.{v} C] [Abelian C]

namespace ToTotal

end ToTotal

namespace ToProductTotal

end ToProductTotal

namespace ProductTotal

end ProductTotal

end Abelian

end HomologicalComplex₂.CoaugmentedResolution
