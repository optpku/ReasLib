/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.CommSq
public import Mathlib.CategoryTheory.Monoidal.NaturalTransformation
public import ReasLib.CategoryTheory.Adjunction.BaseChange
public import ReasLib.CategoryTheory.Monoidal.Adjunction.ProjectionFormula
import Mathlib.Tactic.CrossRefAttribute

/-!
# Projection formulas and base change

Projection-formula mates commute with right mates of monoidal squares.  Monoidality of the square
is expressed by Mathlib's `NatTrans.IsMonoidal`, rather than by an objectwise family of tensor
comparisons and a separate compatibility square.
-/

@[expose] public section

open CategoryTheory.MonoidalCategory
open CategoryTheory.Functor.OplaxMonoidal

noncomputable section

universe uX uX' uY uY' vX vX' vY vY'

namespace CategoryTheory

variable {DX : Type uX} [Category.{vX} DX]
variable {DX' : Type uX'} [Category.{vX'} DX']
variable {DY : Type uY} [Category.{vY} DY]
variable {DY' : Type uY'} [Category.{vY'} DY']
variable [MonoidalCategory DX] [MonoidalCategory DX']
variable [MonoidalCategory DY] [MonoidalCategory DY']
variable (Lf : DY ⥤ DX) (Lf' : DY' ⥤ DX')
variable (Lg : DY ⥤ DY') (Lg' : DX ⥤ DX')
variable (Rf : DX ⥤ DY) (Rf' : DX' ⥤ DY')
variable [Lf.Monoidal] [Lf'.Monoidal] [Lg.Monoidal] [Lg'.Monoidal]
variable (adj_f : Lf ⊣ Rf) (adj_f' : Lf' ⊣ Rf')
variable (squareIso : Lg ⋙ Lf' ≅ Lf ⋙ Lg')
variable [NatTrans.IsMonoidal squareIso.hom]

end CategoryTheory
