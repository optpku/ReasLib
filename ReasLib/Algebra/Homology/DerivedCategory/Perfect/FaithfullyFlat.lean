/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.RingHom.FaithfullyFlat
public import ReasLib.Algebra.Homology.DerivedCategory.Perfect
public import ReasLib.Algebra.Homology.DerivedCategory.ScalarExtension.PseudoCoherent.FaithfullyFlat
import Mathlib.Tactic.CrossRefAttribute

/-!
# Perfectness and faithfully flat extension

@stack 068T

The ring homomorphism is explicit so downstream statements do not need an ambient `Algebra`
instance.  The derived extension object is the canonical scalar-change carrier; only the descent
propositions are deferred.
-/

@[expose] public section

noncomputable section

open CategoryTheory

universe uR uS v

namespace CategoryTheory.DerivedCategory.IsPerfect

variable {R : Type uR} {S : Type uS} [CommRing R] [CommRing S]

end CategoryTheory.DerivedCategory.IsPerfect
