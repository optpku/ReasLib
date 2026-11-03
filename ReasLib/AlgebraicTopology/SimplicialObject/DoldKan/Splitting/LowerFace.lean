/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicTopology.SimplicialObject.DoldKan.Splitting.Decomposition

/-!
@stack 017U

# The canonical lower-face Dold--Kan splitting

This file packages the lower-face decomposition as a monic splitting and records its functorial
map and the resulting functor from simplicial objects to split simplicial objects.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicTopology
open scoped Simplicial

noncomputable section

universe u v

namespace CategoryTheory.SimplicialObject

variable {A : Type u} [Category.{v} A] [Abelian A]

namespace normalizedMoore.lowerFace

namespace cofan

end cofan

namespace splitting

namespace map

end map

namespace map

end map

end splitting

end normalizedMoore.lowerFace

end CategoryTheory.SimplicialObject
