/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Module.FinitePresentation
public import ReasLib.Algebra.Homology.HomologicalComplex.Termwise
import Mathlib.Tactic.CrossRefAttribute

/-!
# Termwise finite-presentation complexes

This leaf owns the shape-independent finite-presentation condition for complexes of modules.
The condition is explicit and degreewise, so it can be combined with support bounds without
installing noncanonical instances.
@stack 0E1U
-/

@[expose] public section

universe u v

namespace HomologicalComplex

variable {R : Type u} [Ring R]
variable {ι : Type v} {c : ComplexShape ι}

/-- Stacks `058R`: a module-valued homological complex is termwise finitely presented when every component is a
finitely presented module. -/
@[stacks 0E1U "termwise finite-presentation complexes"]
def IsTermwiseFinitePresentation
    (K : HomologicalComplex (ModuleCat R) c) : Prop :=
  ∀ i : ι, Module.FinitePresentation R (K.X i)

namespace IsTermwiseFinitePresentation

variable {K : HomologicalComplex (ModuleCat R) c}

/- Proof strategy: specialize the defining degreewise predicate at `i`. -/

end IsTermwiseFinitePresentation

/- Proof strategy: unfold `HomologicalComplex.IsTermwiseFinitePresentation` and use the identity
implications in the two directions. -/

end HomologicalComplex

namespace ChainComplex

variable {R : Type u} [Ring R]

/-- Stacks `058R`: the chain-complex specialization of termwise finite presentation. -/
@[stacks 0E1U "chain-complex termwise finite presentation"]
abbrev IsTermwiseFinitePresentation
    (K : ChainComplex (ModuleCat R) ℕ) : Prop :=
  HomologicalComplex.IsTermwiseFinitePresentation K

end ChainComplex

namespace CochainComplex

variable {R : Type u} [Ring R]

/-- Stacks `058R`: the integer cochain-complex specialization of termwise finite presentation. -/
@[stacks 0E1U "cochain-complex termwise finite presentation"]
abbrev IsTermwiseFinitePresentation
    (K : CochainComplex (ModuleCat R) ℤ) : Prop :=
  HomologicalComplex.IsTermwiseFinitePresentation K

end CochainComplex
