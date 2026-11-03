/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.CohenMacaulay.Ring
public import ReasLib.RingTheory.RingHom.Fiber.Local
public import ReasLib.RingTheory.LocalRing.BuchsbaumEisenbud
public import ReasLib.Algebra.Homology.ChainComplex.FiniteFree.BaseChange
import StacksCheckRecall

/-!
@stack 00RB
-/

@[expose] public section

-- Declarations for this item will be appended below by the statement pipeline.

noncomputable section

universe u v

section

variable {R : Type u} [CommRing R]
variable {S : Type v} [CommRing S] [Algebra R S]
variable {e : ℕ}

variable [IsNoetherianRing R] [Algebra.FiniteType R S] [Module.Flat R S]

-- Proof sketch: apply the Buchsbaum--Eisenbud exactness criterion on each local fiber ring to
-- translate exactness of the fiber complex into determinantal-ideal conditions. Flatness lets one
-- compare the localized complex with the residue-fiber complex, and Lemma `10.129.2` makes the
-- required regular-sequence conditions open under the assumption that all fibers are
-- Cohen--Macaulay of constant Krull dimension.
namespace FiniteFreeComplex

end FiniteFreeComplex

@[stacks 00RB "underlying scalar-extended complex"]
#check @FiniteFreeComplex.baseChangeComplex

end
