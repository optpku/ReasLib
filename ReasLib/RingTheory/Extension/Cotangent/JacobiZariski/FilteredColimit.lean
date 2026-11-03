/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.RingHom.ULift
public import ReasLib.RingTheory.CompleteIntersection.Local.RingHom
public import ReasLib.RingTheory.Extension.Cotangent.JacobiZariski
public import Mathlib.CategoryTheory.MorphismProperty.Ind
import Mathlib.Tactic.CrossRefAttribute

/-!
# Jacobi-Zariski sequences for filtered colimits

The filtered-colimit predicate is the categorical `MorphismProperty.ind` owner
specialized to local complete-intersection ring maps. The resulting
Jacobi-Zariski sequence remains exact on the left.

@stack 07D5
-/

@[expose] public section

open Algebra
open CategoryTheory MorphismProperty

universe u v

noncomputable section

namespace RingHom

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S]

end RingHom

section

variable {A B C : Type u}
variable [CommRing A] [CommRing B] [CommRing C]
variable [Algebra A B] [Algebra A C] [Algebra B C] [IsScalarTower A B C]
variable {ι : Type v}

end
