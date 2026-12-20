/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.Homology.PageTower
public import ReasLib.CategoryTheory.Homology.SpectralSequence.PageShift
public import ReasLib.CategoryTheory.Homology.ShiftedDifferentialObject

/-!
# Spectral Sequences with Page-Dependent Shifts

This module models a spectral sequence whose differential on page `r` has target `T r`, where
`T r` is an autoequivalence of the ambient abelian category.  Each such sequence supplies a
`HomologyPageTower`; consequently its cycle, boundary, quotient, and infinity-page API is shared
with ordinary spectral sequences.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe v u

namespace CategoryTheory

variable {A : Type u} [Category.{v} A] [Abelian A]

/-- Remark 12.20.3 (Variant) (tag `0AMI`): a shifted spectral sequence with page-dependent
autoequivalences `T r`. Its `r`-th page is a shifted differential object for `T r`, and the
homology of that page is identified with the underlying object of page `r + 1`. -/
@[stacks 0AMI]
structure ShiftedSpectralSequence (T : ℕ+ → (A ≌ A)) where
  /-- The shifted differential object on page `r`. -/
  page (r : ℕ+) : ShiftedDifferentialObject (T r).functor
  /-- The canonical identification of page-`r` homology with the next page object. -/
  iso (r : ℕ+) : (page r).homology ≅ (page (r + 1)).obj

namespace ShiftedSpectralSequence

variable {T : ℕ+ → (A ≌ A)}

/-! ## Morphisms and page functors -/

/-- A morphism of shifted spectral sequences is a pagewise morphism commuting with the
specified homology identifications. -/
@[ext, stacks 0AMI "shifted spectral-sequence morphism"]
structure Hom (S S' : ShiftedSpectralSequence T) where
  /-- The morphism on page `r`. -/
  app (r : ℕ+) : S.page r ⟶ S'.page r
  /-- Compatibility of the pagewise maps with passage to homology. -/
  comm (r : ℕ+) :
    ShiftedDifferentialObject.homologyMap (app r) ≫ (S'.iso r).hom =
      (S.iso r).hom ≫ (app (r + 1)).hom

namespace Hom

end Hom

namespace PageFunctor

end PageFunctor

namespace Page

namespace ObjFunctor

end ObjFunctor

end Page

/-! ## The underlying homology page tower -/

namespace Page

/-- The cycles subobject on shifted page `r`. -/
@[stacks 0AMI "shifted page cycles"]
abbrev cycles (S : ShiftedSpectralSequence T) (r : ℕ+) :
    Subobject (S.page r).obj :=
  kernelSubobject (S.page r).d

/-- The boundaries subobject on shifted page `r`. -/
@[stacks 0AMI "shifted page boundaries"]
abbrev boundaries (S : ShiftedSpectralSequence T) (r : ℕ+) :
    Subobject (S.page r).obj :=
  imageSubobject
    (ShiftedDifferentialObject.Differential.previous (T r).functor (S.page r).d)

/-- The canonical map from cycles on shifted page `r` to page `r + 1`. -/
@[stacks 0AMI "shifted page cycles-to-next map"]
noncomputable def toNext (S : ShiftedSpectralSequence T) (r : ℕ+) :
    (cycles S r : A) ⟶ (S.page (r + 1)).obj :=
  ShortComplex.Cycles.toHomology (S.page r).shortComplex ≫ (S.iso r).hom

end Page

namespace HomologyTower

namespace Map

end Map

end HomologyTower

/-! ## Cycle and boundary filtrations -/

namespace Cycle

end Cycle

namespace Boundary

end Boundary

/-! ## Filtration order and functoriality -/

namespace LimitStages

variable {S : ShiftedSpectralSequence T}

namespace InfinityPage

end InfinityPage

end LimitStages

section Infinity

variable [LocallySmall.{v} A] [WellPowered.{v} A]
  [HasWidePullbacks.{v} A] [HasCoproducts.{v} A]

namespace InfinityPage

end InfinityPage

namespace InfinityPage

end InfinityPage

end Infinity

end ShiftedSpectralSequence

end CategoryTheory
