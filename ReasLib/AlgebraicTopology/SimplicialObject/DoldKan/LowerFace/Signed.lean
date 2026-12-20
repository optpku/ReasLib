/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.AlgebraicTopology.SimplicialObject.DoldKan.LowerFace
public import ReasLib.Algebra.Homology.HomologicalComplex.DifferentialRescale
public import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
public import Mathlib.CategoryTheory.Center.NegOnePow
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Signed lower-face normalized Moore complexes

The lower-face Dold--Kan functor has the right normalized subobjects but uses the raw last face as
its differential.  The source convention for the normalized complex multiplies the differential
out of degree `n` by `(-1)^n`.  This leaf owns that signed functor, its comparison with the raw
lower-face Dold--Kan owner, and the canonical inclusion into the alternating-face complex.
@stack 0194
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicTopology
open scoped Simplicial

noncomputable section

universe v u

namespace AlgebraicTopology

variable {A : Type u} [Category.{v} A]

namespace normalizedMooreComplex

namespace lowerFace

section Sign

variable [Preadditive A]

/-- The central unit `(-1)^n` used to rescale a differential out of degree `n`. -/
@[stacks 0194 "source-degree lower-face sign"]
noncomputable def sign (n : ℕ) : (CatCenter A)ˣ :=
  (-1 : (CatCenter A)ˣ) ^ n

end Sign

section Differential

variable [Abelian A]

/-- The source-signed lower-face differential out of degree `m + 1`. -/
@[stacks 0194 "signed lower-face normalized Moore differential"]
noncomputable def d (U : SimplicialObject A) (m : ℕ) :
    (SimplicialObject.normalizedMoore.lowerFace.subobject U (m + 1) : A) ⟶
      (SimplicialObject.normalizedMoore.lowerFace.subobject U m : A) :=
  HomologicalComplex.Rescale.Units.scalar (sign (A := A)) (m + 1) •
    SimplicialObject.normalizedMoore.lowerFace.lastFace U m

end Differential

section Sign

variable [Preadditive A]

/-- The triangular central-unit potential comparing the signed and raw lower-face complexes. -/
@[stacks 0194 "lower-face sign potential"]
noncomputable def potential (n : ℕ) : (CatCenter A)ˣ :=
  (-1 : (CatCenter A)ˣ) ^ Nat.choose (n + 1) 2

/-- The source-degree rescaling functor used by the signed lower-face convention. -/
@[stacks 0194 "source-degree lower-face rescaling functor"]
noncomputable def rescaleFunctor : ChainComplex A ℕ ⥤ ChainComplex A ℕ :=
  HomologicalComplex.Rescale.Units.functor (C := A) (c := ComplexShape.down ℕ)
    (sign (A := A))

end Sign

end lowerFace

section Abelian

variable [Abelian A]

/-- The signed lower-face normalized Moore functor, defined by source-degree rescaling of the raw
lower-face Dold--Kan functor. -/
@[stacks 0194 "signed lower-face normalized Moore functor"]
noncomputable abbrev lowerFace : SimplicialObject A ⥤ ChainComplex A ℕ :=
  CategoryTheory.Abelian.DoldKan.N.lowerFace (A := A) ⋙
    lowerFace.rescaleFunctor (A := A)

/-- Source-facing notation for the lower-face normalized Moore complex, whose differential uses the
last face and the source-degree sign convention. -/
scoped[DoldKan] notation "Nₗ[" X "]" =>
  AlgebraicTopology.normalizedMooreComplex.lowerFace.obj X

namespace lowerFace

namespace inclusion

end inclusion

end lowerFace

end Abelian

end normalizedMooreComplex

end AlgebraicTopology
