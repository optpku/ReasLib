/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.ChainComplex.FreeResolution
public import ReasLib.Algebra.Homology.DerivedCategory.PseudoCoherent.Cohomology
public import ReasLib.Algebra.Homology.DerivedCategory.PseudoCoherent.Triangulated
public import ReasLib.Algebra.Module.FiniteFreeResolution
public import ReasLib.Algebra.Module.FinitePresentation.Exact
import Mathlib.Tactic.CrossRefAttribute

/-!
# Pseudo-coherent modules

For modules concentrated in degree zero, pseudo-coherence records the length of a finite-free
resolution.  The first two bounds recover finite generation and finite presentation, while all
bounds together recover an infinite termwise finite-free resolution.

@stack 064T
-/

@[expose] public section

noncomputable section

open CategoryTheory

universe u

namespace CategoryTheory.ModuleCat.IsMPseudoCoherent

variable {R : Type u} [Ring R]

end CategoryTheory.ModuleCat.IsMPseudoCoherent

namespace CategoryTheory.ModuleCat.IsPseudoCoherent

variable {R : Type u} [Ring R]

end CategoryTheory.ModuleCat.IsPseudoCoherent
