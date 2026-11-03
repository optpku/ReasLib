/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.CompleteIntersection.RelativeGlobal.Basic
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Stability of Relative Global Complete Intersections

This module records the functorial operations on relative global complete
intersection presentations and algebras.

@stack 00SS
-/

open scoped TensorProduct

universe u v w

namespace Algebra

namespace Presentation

section

variable {R : Type u} {R' : Type v} {S : Type w}
variable [CommRing R] [CommRing R'] [CommRing S]
variable [Algebra R S] [Algebra R R']

end

end Presentation

namespace IsRelativeGlobalCompleteIntersection

section

variable {R : Type u} {A : Type v} {B : Type w}
variable [CommRing R] [CommRing A] [CommRing B]
variable [Algebra R A] [Algebra R B]

end

section

variable {R : Type u} {R' : Type v} {S : Type w}
variable [CommRing R] [CommRing R'] [CommRing S]
variable [Algebra R S] [Algebra R R']

end

section

variable {R : Type u} {Rf : Type v} {S : Type w}
variable [CommRing R] [CommRing Rf] [CommRing S]
variable [Algebra R S] [Algebra R Rf] [Algebra Rf S] [IsScalarTower R Rf S]

end

end IsRelativeGlobalCompleteIntersection

end Algebra
