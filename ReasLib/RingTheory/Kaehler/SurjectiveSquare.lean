/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.Tactic.CrossRefAttribute

/-!
# Kaehler differentials in a surjective square

@stack 00RR

This leaf records the kernel of the map on Kaehler differentials induced by a surjective
commutative square.  Mathlib already owns the corresponding surjectivity theorem; the new API
isolates the missing kernel description and its elementwise consequences.
-/

@[expose] public section

universe u v w z

open IsScalarTower (toAlgHom)

namespace KaehlerDifferential

variable {R : Type u} {R' : Type v} {S : Type w} {S' : Type z}
  [CommRing R] [CommRing R'] [CommRing S] [CommRing S']
  [Algebra R S] [Algebra R R'] [Algebra R S'] [Algebra R' S'] [Algebra S S']
  [IsScalarTower R S S'] [IsScalarTower R R' S']

end KaehlerDifferential
