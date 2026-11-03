/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import Mathlib.RingTheory.Unramified.LocalRing
public import ReasLib.RingTheory.Polynomial.Local
public import ReasLib.RingTheory.LocalRing.AdjoinRoot
public import ReasLib.RingTheory.RingHom.IndEtale.Composition
public import ReasLib.RingTheory.RingHom.IndEtale.Colimit
public import Mathlib.RingTheory.RingHom.Flat
public import ReasLib.RingTheory.LocalRing.ResidueField.Map
public import stacks_project.Chap10.Lemma_10_159_1.ResidueExtensionStage
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

open CategoryTheory MorphismProperty
open CommRingCat
open IsLocalRing
open RingHom

universe u v w

section

variable {R : Type u} [CommRing R] [IsLocalRing R]

variable (R)

end
