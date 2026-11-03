/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.PseudoCoherent.Embedding
public import ReasLib.Algebra.Module.IdealPower.Predicate
import Mathlib.Tactic.CrossRefAttribute

/-!
# Detecting pseudo-coherent homology modulo a maximal ideal

@stack 0A7D
-/

@[expose] public section

noncomputable section

open CategoryTheory

universe u

namespace CategoryTheory.DerivedCategory.IsPseudoCoherent

variable {A : Type u} [CommRing A] [IsNoetherianRing A]
variable {K : DerivedCategory (ModuleCat A)}

-- Proof strategy: use the finite-presentation embedding from Lemma 15.66.6, apply Artin--Rees to
-- its homology image inside the target module, and quotient the target by a sufficiently high
-- power of `𝔪`; Nakayama's criterion preserves a nonzero homology class in the quotient.

end CategoryTheory.DerivedCategory.IsPseudoCoherent
