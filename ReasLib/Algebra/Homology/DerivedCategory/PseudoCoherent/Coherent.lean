/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import ReasLib.Algebra.Homology.DerivedCategory.PseudoCoherent
public import ReasLib.RingTheory.Coherent.FinitePresentation
import ReasLib.Algebra.Homology.DerivedCategory.PseudoCoherent.Coherent.Module
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Coherent-ring criteria for pseudo-coherence

@stack 0EWZ

For a coherent ring, bounded-above pseudo-coherence is measured by finite homology at the cutoff
and coherent (equivalently finitely presented) homology above it.  The API is split into atomic
criteria rather than exposing the source `List.TFAE` packaging.  The degree-zero module bridge is
kept in the narrower `PseudoCoherent.Coherent.Module` leaf.
-/

open CategoryTheory
open DerivedCategory.TStructure

noncomputable section

universe u v

namespace CategoryTheory.DerivedCategory.IsMPseudoCoherent

variable {R : Type u} [Ring R] [Module.Coherent R R]

-- Proof strategy: extract the cutoff and higher homology conditions from a bounded finite-free
-- approximation; conversely apply the bounded-above homology criterion after resolving coherent
-- modules by finite free modules over the coherent ring.

-- Proof strategy: combine `iff_finite_coherent_tail` with
-- `module_coherent_iff_finitePresentation` for every homology module above the cutoff.

end CategoryTheory.DerivedCategory.IsMPseudoCoherent

namespace CategoryTheory.DerivedCategory.IsPseudoCoherent

variable {R : Type u} [Ring R] [Module.Coherent R R]

-- Proof strategy: use the all-degree characterization of pseudo-coherence and apply the coherent
-- tail criterion at a cutoff immediately below each requested homology degree.

end CategoryTheory.DerivedCategory.IsPseudoCoherent
