/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.Bounded.Termwise.Minus
public import ReasLib.Algebra.Homology.DerivedCategory.PseudoCoherent
import Mathlib.Tactic.CrossRefAttribute

/-!
# Bounded models for pseudo-coherent complexes

This leaf owns the model-level form of Stacks `064U`.  The model carrier is the neutral
`CochainComplex.Minus.TermsIn`; no Chapter 15 alias is needed.  The two term properties below are
kept as explicit predicates so that later developments can replace finite projectives by another
termwise class without rebuilding the pseudo-coherence layer.

@stack 064U
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace CategoryTheory.CochainComplex

variable {R : Type u} [Ring R]

/-- Finite free `R`-modules, as an object property used by bounded models. -/
@[stacks 064U "finite free term property for pseudo-coherent models"]
abbrev finiteFreeTerms : ObjectProperty (ModuleCat R) :=
  fun M ↦ Module.Free R M ∧ Module.Finite R M

/-- Finite projective `R`-modules, as an object property used by bounded models. -/
@[stacks 064U "finite projective term property for pseudo-coherent models"]
abbrev finiteProjectiveTerms : ObjectProperty (ModuleCat R) :=
  fun M ↦ Module.Finite R M ∧ Projective M

namespace IsPseudoCoherent

end IsPseudoCoherent

end CategoryTheory.CochainComplex
