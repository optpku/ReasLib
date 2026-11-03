/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.PseudoCoherent.Module
public import ReasLib.Algebra.Homology.DerivedCategory.PseudoCoherent.Relative.Presentation
public import ReasLib.Algebra.Module.FinitePresentation.Relative.Presentation
import Mathlib.Tactic.CrossRefAttribute

/-!
# Relative pseudo-coherence for modules

This leaf gives the module-level forms of the presentationwise relative
pseudo-coherence API.  It avoids requiring applications to pass through the
degree-zero cochain complex explicitly.

@stack 0675
-/

@[expose] public section

noncomputable section

open CategoryTheory

universe u v w

namespace CategoryTheory.ModuleCat

end CategoryTheory.ModuleCat

namespace CategoryTheory.Module

end CategoryTheory.Module

namespace CategoryTheory.Module.IsMPseudoCoherentRelativeTo

variable {R : Type u} {A : Type v} {M : Type w}
variable [CommRing R] [CommRing A] [Algebra R A] [Algebra.FiniteType R A]
variable [AddCommGroup M] [Module A M]

end CategoryTheory.Module.IsMPseudoCoherentRelativeTo

namespace CategoryTheory.Module.IsPseudoCoherentRelativeTo

variable {R : Type u} {A : Type v} {M : Type w}
variable [CommRing R] [CommRing A] [Algebra R A] [Algebra.FiniteType R A]
variable [AddCommGroup M] [Module A M]

end CategoryTheory.Module.IsPseudoCoherentRelativeTo
