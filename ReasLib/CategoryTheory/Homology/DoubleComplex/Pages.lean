/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Algebra.Homology.HomologicalComplex.DifferentialRescale
public import Mathlib.CategoryTheory.Center.Linear
public import Mathlib.Algebra.Homology.HomologicalBicomplex
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.Algebra.Ring.NegOnePow
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Initial Pages Associated to a Double Complex

This file owns the two canonical page-zero presentations and the cochain complexes obtained after
taking homology in either direction.  The second page-one complex is the signed rescaling of the
first construction applied to the flipped double complex.
-/

@[expose] public section

open CategoryTheory ComplexShape HomologicalComplex

noncomputable section

universe v u

namespace HomologicalComplex₂

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- The first page-zero entry of a cohomological double complex. -/
@[stacks 0130 "the first page-zero entries"]
abbrev First.PageZero.entry (K : HomologicalComplex₂ C (up ℤ) (up ℤ)) (p q : ℤ) : C :=
  (K.X p).X q

/-- The signed vertical differential on the first page-zero presentation. -/
@[stacks 0130 "the first page-zero differential"]
abbrev First.PageZero.differential (K : HomologicalComplex₂ C (up ℤ) (up ℤ)) (p q : ℤ) :
    First.PageZero.entry K p q ⟶ First.PageZero.entry K p (q + 1) :=
  p.negOnePow • (K.X p).d q (q + 1)

/-- The second page-zero entry, obtained by flipping the two directions. -/
@[stacks 0130 "the second page-zero entries"]
abbrev Second.PageZero.entry (K : HomologicalComplex₂ C (up ℤ) (up ℤ)) (p q : ℤ) : C :=
  (K.flip.X p).X q

/-- The horizontal differential on the second page-zero presentation. -/
@[stacks 0130 "the second page-zero differential"]
abbrev Second.PageZero.differential
    (K : HomologicalComplex₂ C (up ℤ) (up ℤ)) (p q : ℤ) :
    Second.PageZero.entry K p q ⟶ Second.PageZero.entry K p (q + 1) :=
  (K.flip.X p).d q (q + 1)

section Homology

variable [CategoryWithHomology C]

/-- The first page-one cochain complex, obtained by taking vertical homology in degree `q`. -/
@[stacks 0130 "the first page-one complex"]
abbrev First.PageOne.complex (K : HomologicalComplex₂ C (up ℤ) (up ℤ)) (q : ℤ) :
    CochainComplex C ℤ :=
  ((HomologicalComplex.homologyFunctor C (up ℤ) q).mapHomologicalComplex (up ℤ)).obj K

/-- The first page-one entry at bidegree `(p,q)`. -/
@[stacks 0130 "the first page-one entries"]
abbrev First.PageOne.entry (K : HomologicalComplex₂ C (up ℤ) (up ℤ)) (p q : ℤ) : C :=
  (First.PageOne.complex K q).X p

/-- The first page-one differential at bidegree `(p,q)`. -/
@[stacks 0130 "the first page-one differential"]
abbrev First.PageOne.differential
    (K : HomologicalComplex₂ C (up ℤ) (up ℤ)) (p q : ℤ) :
    First.PageOne.entry K p q ⟶ First.PageOne.entry K (p + 1) q :=
  (First.PageOne.complex K q).d p (p + 1)

/-- The first page-two entry, obtained by taking horizontal homology of the first page-one
complex. -/
@[stacks 0130 "the first page-two entries"]
abbrev First.PageTwo.entry (K : HomologicalComplex₂ C (up ℤ) (up ℤ)) (p q : ℤ) : C :=
  (First.PageOne.complex K q).homology p

end Homology

end HomologicalComplex₂
