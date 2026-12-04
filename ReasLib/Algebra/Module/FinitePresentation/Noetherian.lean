/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Data.List.TFAE
public import Mathlib.RingTheory.LocalRing.Defs
public import Mathlib.RingTheory.Noetherian.Basic
public import ReasLib.Algebra.Module.FinitePresentation.Exact

/-!
# Finite presentation and Noetherian modules

This module re-exports finite presentation and its behavior in exact sequences, together
with the theory of Noetherian rings and modules. Over a Noetherian ring, finite generation
implies finite presentation because the kernel of a finite free presentation is finitely
generated. The exports also include the definition of a local ring and `List.TFAE` for
stating that a list of propositions are all equivalent.
-/

@[expose] public section

universe u v

namespace Module

end Module
