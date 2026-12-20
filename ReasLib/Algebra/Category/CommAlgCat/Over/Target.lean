/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Maps to a fixed commutative algebra

This leaf owns the map, kernel, and contraction data carried by an object of
`CategoryTheory.Over (CommAlgCat.of R T)`.  It deliberately does not assume
that the source object is etale, or that the target is a field.  More
specialized owners may build localization or residue-field constructions from
this interface.

@stack 04GV
-/

open CategoryTheory

universe u v

namespace CommAlgCat.Over.Target

variable {R : Type u} {T : Type v} [CommRing R] [CommRing T] [Algebra R T]

/-- The structural map from an object over the fixed target. -/
@[stacks 04GV "structural map of an over-object"]
abbrev map (A : CategoryTheory.Over (CommAlgCat.of R T)) : A.left →+* T :=
  A.hom.hom.toRingHom

/-- The underlying ring map of a morphism over the fixed target. -/
@[stacks 04GV "underlying map of an over-object morphism"]
abbrev hom {A B : CategoryTheory.Over (CommAlgCat.of R T)} (f : A ⟶ B) :
    A.left →+* B.left :=
  f.left.hom.toRingHom

/-- The kernel of the structural map to the fixed target. -/
@[stacks 04GV "kernel of an over-object target map"]
noncomputable abbrev kernel (A : CategoryTheory.Over (CommAlgCat.of R T)) : Ideal A.left :=
  RingHom.ker (map A)

end CommAlgCat.Over.Target
