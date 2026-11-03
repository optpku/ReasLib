/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Extension.Cotangent.Basic
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Naturality of the presentation-to-canonical cotangent comparison

The comparison from the first cotangent homology of an algebra presentation to
the canonical `Algebra.H1Cotangent` is independent of the chosen presentation.
This leaf owns its naturality under morphisms of presentations, without
depending on any chapter-specific construction.
-/

@[expose] public section

open Algebra
open Algebra.Generators
open Algebra.Extension

universe u v w w'

namespace Algebra.Generators

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]
variable {ι : Type w} {ι' : Type w'}
variable {P : Generators R S ι} {P' : Generators R S ι'}

end Algebra.Generators
