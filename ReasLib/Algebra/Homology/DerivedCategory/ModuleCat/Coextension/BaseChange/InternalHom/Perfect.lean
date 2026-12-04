/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.Coextension.BaseChange.InternalHom
public import ReasLib.Algebra.Homology.DerivedCategory.InternalHom.Functoriality.Perfect

/-!
# Derived coextension, internal Hom, and perfectness

This module reexports the internal Hom interface for base change of derived
coextension. Its finiteness imports supply the tensor–internal Hom comparison
maps and the associated notions of perfectness, pseudo-coherence, Tor amplitude,
and injective amplitude.
-/

@[expose] public section

noncomputable section

open CategoryTheory
open DerivedCategory

universe u

namespace CategoryTheory.ModuleCat

variable {R A R' : Type u} [CommRing R] [CommRing A] [CommRing R']
variable [Algebra R A] [Algebra R R']

end CategoryTheory.ModuleCat
