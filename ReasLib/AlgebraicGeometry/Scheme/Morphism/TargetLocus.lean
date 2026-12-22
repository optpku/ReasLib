/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
public import Mathlib.AlgebraicGeometry.Sites.Etale
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Smooth.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Syntomic
public import ReasLib.AlgebraicGeometry.Scheme.Sites.ChosenPresentation.Standard

/-!
# Target loci of scheme-morphism properties

This module defines the largest candidate open in the target of a scheme
morphism on which a given morphism property holds, together with its locality
and standard-topology base-change interfaces.
-/

@[expose] public section

open AlgebraicGeometry
open CategoryTheory
open CategoryTheory.Limits
open scoped AlgebraicGeometry

universe u

namespace CategoryTheory.MorphismProperty

variable (P : MorphismProperty Scheme.{u}) {X Y Y' : Scheme.{u}}

/-- The supremum of the target opens over which `f` has property `P`. -/
def targetLocus (f : X ⟶ Y) : Y.Opens :=
  sSup {U : Y.Opens | P (f ∣_ U)}

end CategoryTheory.MorphismProperty
