/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.CotangentComplex.Transitivity
import StacksCheckRecall

open CategoryTheory
open CategoryTheory.Pretriangulated

universe u

/- Proposition 92.7.4. Let A → B → C be ring maps. There is a canonical distinguished
triangle
tensor A B C ⟶ derived A C ⟶ derived B C ⟶ (tensor A B C)⟦1⟧
in D(C). -/

variable (A B C : Type u) [CommRing A] [CommRing B] [CommRing C]
  [Algebra A B] [Algebra B C] [Algebra A C] [IsScalarTower A B C]

/- The canonical comparison identifies the first vertex with derived scalar extension. -/

