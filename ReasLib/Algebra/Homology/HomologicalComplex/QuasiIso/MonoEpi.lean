/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Monomorphic and Epimorphic Quasi-Isomorphisms

This file packages the intersections of quasi-isomorphisms with categorical monomorphisms and
epimorphisms.  Degreewise characterizations belong in the separate `HomologicalComplex.MonoEpi`
API and are not built into these denominator systems.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe v u w

namespace HomologicalComplex

variable (C : Type u) [Category.{v} C] [HasZeroMorphisms C] [CategoryWithHomology C]
variable {I : Type w} (c : ComplexShape I)

/-- Quasi-isomorphisms that are also monomorphisms of homological complexes. -/
@[stacks 05T6 "monomorphic quasi-isomorphisms of complexes"]
def quasiIsoMono : MorphismProperty (HomologicalComplex C c) :=
  HomologicalComplex.quasiIso C c ⊓ MorphismProperty.monomorphisms _

/-- Quasi-isomorphisms that are also epimorphisms of homological complexes. -/
@[stacks 05T7 "epimorphic quasi-isomorphisms of complexes"]
def quasiIsoEpi : MorphismProperty (HomologicalComplex C c) :=
  HomologicalComplex.quasiIso C c ⊓ MorphismProperty.epimorphisms _

end HomologicalComplex

