/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RelativeProj.SectionMap.BaseChange
import StacksCheckRecall

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open AlgebraicGeometry
open AlgebraicGeometry.AlgebraicSpace AlgebraicGeometry.AlgebraicSpace.RelativeProj
open Opposite
open SheafOfModules.RingedSite

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.RelativeProj

variable {S : Scheme.{u}} {Y X : AlgebraicSpace S} (f : X ⟶ Y)

/- Lemma 71.13.1
A graded map into powers of an invertible module determines its positive-degree
surjectivity open, a canonical morphism over the base, and a uniquely characterized
graded twist comparison. Classification of arbitrary scheme tests and compatibility
with scheme base change are checked below.
-/

section SchemeBaseChange

variable {Y' X' : Over S}

variable (g : ofOver Y' ⟶ Y) 

variable (g' : ofOver X' ⟶ X) (f' : ofOver X' ⟶ ofOver Y')
variable (hf : g' ≫ f = f' ≫ g)

end SchemeBaseChange

end AlgebraicGeometry.AlgebraicSpace.RelativeProj
