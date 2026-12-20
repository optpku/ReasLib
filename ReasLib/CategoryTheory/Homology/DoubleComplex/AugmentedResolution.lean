/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.Algebra.Homology.Embedding.Extend
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
public import ReasLib.CategoryTheory.Homology.DoubleComplex.ProductTotal
public import ReasLib.CategoryTheory.Homology.DoubleComplex.TotalComparison.Descent

/-!
# Total Complexes of Augmented Resolutions

This file specializes the axis-comparison API to a chain complex of cochain complexes reindexed
along `ComplexShape.embeddingDownNat`.  The augmentation relation is explicit input to every map;
there is no fallback map when that relation is absent.
-/

@[expose] public section

open CategoryTheory Limits ComplexShape HomologicalComplex
open scoped HomologicalComplex₂

noncomputable section

universe v u

namespace HomologicalComplex₂.AugmentedResolution

section ComparisonMaps

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C]

/-- The cohomological double complex obtained by extending the outer degree of a chain complex
of cochain complexes from `ℕ` to `ℤ`. -/
@[stacks 09IZ, stacks 0E1R "reindexed augmented resolution"]
abbrev bicomplex (A : ChainComplex (CochainComplex C ℤ) ℕ) :
    HomologicalComplex₂ C (up ℤ) (up ℤ) :=
  A.extend embeddingDownNat

/-- The canonical identification between the zeroth column of the reindexed resolution and its
original degree-zero cochain complex. -/
@[stacks 09IZ, stacks 0E1R "augmented zeroth-column identification"]
noncomputable abbrev zeroColumnIso
    (A : ChainComplex (CochainComplex C ℤ) ℕ) :
    (bicomplex A).X 0 ≅ A.X 0 :=
  A.extendXIso embeddingDownNat (neg_zero : -(0 : ℤ) = 0)

/-- The map from the zeroth column of the reindexed resolution induced by an augmentation
`A.X 0 ⟶ M`. -/
@[stacks 09IZ, stacks 0E1R "augmentation zeroth-column map"]
noncomputable abbrev zeroColumnMap
    {M : CochainComplex C ℤ} (A : ChainComplex (CochainComplex C ℤ) ℕ)
    (augmentation : A.X 0 ⟶ M) :
    (bicomplex A).X 0 ⟶ M :=
  (zeroColumnIso A).hom ≫ augmentation

/-- The short complex consisting of the first differential of a resolution and its
augmentation. -/
@[stacks 09IZ "the initial short complex of an augmented resolution"]
abbrev shortComplex
    {M : CochainComplex C ℤ} (A : ChainComplex (CochainComplex C ℤ) ℕ)
    (augmentation : A.X 0 ⟶ M) (h_augmentation : A.d 1 0 ≫ augmentation = 0) :
    ShortComplex (CochainComplex C ℤ) :=
  { X₁ := A.X 1
    X₂ := A.X 0
    X₃ := M
    f := A.d 1 0
    g := augmentation
    zero := h_augmentation }

namespace FromTotal

end FromTotal

namespace FromProductTotal

end FromProductTotal

end ComparisonMaps

section Cycles

variable {C : Type u} [Category.{v} C] [Preadditive C] [CategoryWithHomology C]

/-- The chain complex obtained by applying degree-`p` cycles to every cochain complex in an
outer chain complex. -/
abbrev cycles (A : ChainComplex (CochainComplex C ℤ) ℕ) (p : ℤ) : ChainComplex C ℕ :=
  ((cyclesFunctor C (up ℤ) p).mapHomologicalComplex (down ℕ)).obj A

end Cycles

section Abelian

variable {C : Type u} [Category.{v} C] [Abelian C]

namespace FromTotal

end FromTotal

end Abelian

namespace FromProductTotal

end FromProductTotal

end HomologicalComplex₂.AugmentedResolution
