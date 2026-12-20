/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat
public import Mathlib.Algebra.Homology.HomotopyCategory.KProjective
public import ReasLib.Algebra.Homology.CochainComplex.Bounded.Fixed.Termwise.Minus
public import ReasLib.CategoryTheory.DerivedCategory.ProjectiveAmplitude
import Mathlib.Tactic.CrossRefAttribute

/-!
# Projective amplitude of derived module complexes

@stack 0A5N

The generic owner is `CategoryTheory.DerivedCategory`.  This leaf keeps the historical Chapter 15
spellings for `D(R)` while exposing the raw representative formulation used by existing consumers
and the bundled representative view for new developments.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace CategoryTheory

variable {R : Type u} [Ring R]

/-- Definition 15.69.1 (2), tag `0A5N`: projective amplitude in `[a, b]` for `D(R)`. -/
@[stacks 0A5N "module-category projective amplitude"]
abbrev HasProjectiveAmplitudeIn
    (K : DerivedCategory (ModuleCat R)) (a b : ℤ) : Prop :=
  DerivedCategory.HasProjectiveAmplitudeIn K a b

/-- Definition 15.69.1 (1), tag `0A5N`: finite projective dimension for `D(R)`. -/
@[stacks 0A5N "module-category finite projective dimension"]
abbrev HasFiniteProjectiveDimension
    (K : DerivedCategory (ModuleCat R)) : Prop :=
  DerivedCategory.HasFiniteProjectiveDimension K

end CategoryTheory
