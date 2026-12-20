/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.Algebra.Homology.TotalComplexSymmetry
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Comparison Maps from an Axis to a Total Complex

@stack 0133

This file constructs the canonical maps from a complex mapping into the zeroth row or zeroth
column of a cohomological double complex to its total complex.  The construction only requires
the component maps to land in cycles.  Quasi-isomorphism criteria live in the higher
`TotalComparison/QuasiIso` leaf.
-/

@[expose] public section

open CategoryTheory Limits ComplexShape HomologicalComplex
open scoped HomologicalComplex₂

noncomputable section

universe v u

namespace HomologicalComplex₂

section AxisFunctors

variable (C : Type u) [Category.{v} C] [HasZeroMorphisms C]

/-- Evaluation of a cohomological double complex on its zeroth row. -/
abbrev zeroRowFunctor :
    HomologicalComplex₂ C (up ℤ) (up ℤ) ⥤ CochainComplex C ℤ :=
  (HomologicalComplex.eval C (up ℤ) (0 : ℤ)).mapHomologicalComplex (up ℤ)

/-- Evaluation of a cohomological double complex on its zeroth column. -/
abbrev zeroColumnFunctor :
    HomologicalComplex₂ C (up ℤ) (up ℤ) ⥤ CochainComplex C ℤ :=
  HomologicalComplex.eval (CochainComplex C ℤ) (up ℤ) (0 : ℤ)

/-- The zeroth row of a cohomological double complex. -/
abbrev zeroRow (A : HomologicalComplex₂ C (up ℤ) (up ℤ)) : CochainComplex C ℤ :=
  (zeroRowFunctor C).obj A

/-- The zeroth column of a cohomological double complex. -/
abbrev zeroColumn (A : HomologicalComplex₂ C (up ℤ) (up ℤ)) : CochainComplex C ℤ :=
  (zeroColumnFunctor C).obj A

namespace ZeroColumn

namespace ToFlipRow

end ToFlipRow

end ZeroColumn

namespace ZeroRow

end ZeroRow

end AxisFunctors

section ComparisonMaps

variable {C : Type u} [Category.{v} C] [Preadditive C]

namespace ZeroRow

namespace ToTotal

/-- The degree-`n` component of the map to the total complex induced from the zeroth row. -/
noncomputable def component
    {K : CochainComplex C ℤ} {A : HomologicalComplex₂ C (up ℤ) (up ℤ)}
    [A.HasTotal (up ℤ)] (f : K ⟶ A.zeroRow) (n : ℤ) :
    K.X n ⟶ (A.total (up ℤ)).X n :=
  f.f n ≫ A.ιTotal (up ℤ) n 0 n (Int.add_zero n)

end ToTotal

end ZeroRow

namespace ZeroColumn

namespace ToFlipRow

end ToFlipRow

namespace ToTotal

/-- The degree-`n` component of the map to the total complex induced from the zeroth column. -/
noncomputable def component
    {K : CochainComplex C ℤ} {A : HomologicalComplex₂ C (up ℤ) (up ℤ)}
    [A.HasTotal (up ℤ)] (f : K ⟶ A.zeroColumn) (n : ℤ) :
    K.X n ⟶ (A.total (up ℤ)).X n :=
  f.f n ≫ A.ιTotal (up ℤ) 0 n n (Int.zero_add n)

end ToTotal

end ZeroColumn

end ComparisonMaps

section Naturality

variable {C : Type u} [Category.{v} C] [Preadditive C]
variable {K L : CochainComplex C ℤ}
variable {A B : HomologicalComplex₂ C (up ℤ) (up ℤ)}

namespace ZeroRow

namespace ToTotal

end ToTotal

end ZeroRow

namespace ZeroColumn

namespace ToTotal

end ToTotal

end ZeroColumn

end Naturality

section HomologyData

variable {C : Type u} [Category.{v} C] [Preadditive C] [CategoryWithHomology C]

namespace ZeroRow

namespace Cycles

/-- The map to vertical cycles induced by a cycle-compatible map to the zeroth row. -/
noncomputable def map
    {K : CochainComplex C ℤ} {A : HomologicalComplex₂ C (up ℤ) (up ℤ)}
    (f : K ⟶ A.zeroRow) (hf : ∀ p : ℤ, f.f p ≫ (A.X p).d 0 1 = 0) (p : ℤ) :
    K.X p ⟶ (A.X p).cycles 0 :=
  (A.X p).liftCycles' (f.f p) 1 rfl (hf p)

end Cycles

end ZeroRow

namespace ZeroColumn

namespace Cycles

/-- The map to horizontal cycles induced by a zeroth-column map together with an explicit
cycle condition on the flipped double complex. -/
@[stacks 0133 "zeroth-column cycle lift with explicit flipped condition"]
noncomputable def mapOf
    {K : CochainComplex C ℤ} {A : HomologicalComplex₂ C (up ℤ) (up ℤ)}
    (f : K ⟶ A.zeroColumn)
    (hf : ∀ q : ℤ, f.f q ≫ (A.flip.X q).d 0 1 = 0) (q : ℤ) :
    K.X q ⟶ (A.flip.X q).cycles 0 :=
  (A.flip.X q).liftCycles' (f.f q) 1 rfl (hf q)

end Cycles

end ZeroColumn

namespace ZeroRow

namespace Homology

/-- The map on degree-zero vertical homology induced by a cycle-compatible map to the zeroth
row.  This is the canonical input for comparison theorems that do not assume negative vertical
degrees vanish. -/
noncomputable def map
    {K : CochainComplex C ℤ} {A : HomologicalComplex₂ C (up ℤ) (up ℤ)}
    (f : K ⟶ A.zeroRow) (hf : ∀ p : ℤ, f.f p ≫ (A.X p).d 0 1 = 0) (p : ℤ) :
    K.X p ⟶ (A.X p).homology 0 :=
  ZeroRow.Cycles.map f hf p ≫ (A.X p).homologyπ 0

end Homology

end ZeroRow

namespace ZeroColumn

namespace Homology

/-- The map on degree-zero horizontal homology induced by a zeroth-column map and an explicit
cycle condition on the flipped double complex. -/
@[stacks 0133 "zeroth-column homology map with explicit flipped condition"]
noncomputable def mapOf
    {K : CochainComplex C ℤ} {A : HomologicalComplex₂ C (up ℤ) (up ℤ)}
    (f : K ⟶ A.zeroColumn)
    (hf : ∀ q : ℤ, f.f q ≫ (A.flip.X q).d 0 1 = 0) (q : ℤ) :
    K.X q ⟶ (A.flip.X q).homology 0 :=
  ZeroColumn.Cycles.mapOf f hf q ≫ (A.flip.X q).homologyπ 0

end Homology

end ZeroColumn

end HomologyData

end HomologicalComplex₂
