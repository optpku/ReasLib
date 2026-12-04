/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.Perfect.Characterization
public import ReasLib.Algebra.Homology.DerivedCategory.PseudoCoherent.Noetherian
public import ReasLib.Algebra.Homology.DerivedCategory.TorAmplitude
public import Mathlib.RingTheory.Noetherian.Defs
import Mathlib.Tactic.CrossRefAttribute

/-!
# Perfect complexes over Noetherian rings

This module collects imports for studying perfect complexes over commutative
Noetherian rings. They cover the characterization of perfectness by pseudo-coherence
and finite Tor dimension, the description of pseudo-coherence over Noetherian rings
by bounded-above cohomology with finitely generated cohomology modules, and
Tor-amplitude for derived categories of modules.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace CategoryTheory.DerivedCategory

variable {R : Type u} [CommRing R] [IsNoetherianRing R]

end CategoryTheory.DerivedCategory
