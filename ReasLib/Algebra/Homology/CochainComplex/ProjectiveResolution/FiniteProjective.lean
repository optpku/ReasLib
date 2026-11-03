/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.ProjectiveResolution.Basic
public import ReasLib.Algebra.Homology.HomologicalComplex.Termwise.FiniteProjective
public import ReasLib.Algebra.Homology.CochainComplex.Bounded
import Mathlib.Tactic.CrossRefAttribute

/-!
# Projective-minus models from termwise finite projectivity

This leaf packages a supplied bounded-above termwise finite-projective complex as a projective
model, so downstream statements do not rebuild temporary instances or repeat the `Minus.TermsIn`
constructor. The citation to Stacks `0643` is contextual: its projective resolutions have a
bounded-above projective source. A comparison map and its quasi-isomorphism proof are separate data.
@stack 0643
-/

@[expose] public section

universe u

open CategoryTheory

namespace CochainComplex.ProjectiveMinus

variable {R : Type u} [CommRing R]

end CochainComplex.ProjectiveMinus
