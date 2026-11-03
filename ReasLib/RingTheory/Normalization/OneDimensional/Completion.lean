/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.AdicCompletion.Algebra
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.LocalProperties.Reduced
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.Normal.Nagata
public import ReasLib.RingTheory.Normalization.OneDimensional

/-!
# Completions of one-dimensional normalizations

This leaf records the local, reduced, Nagata, and dimension-one properties of
the maximal-ideal completion of a reduced Nagata local ring.
-/

@[expose] public section

open IsLocalRing

universe u

namespace Normalization.OneDimensional.Completion

variable {A : Type u} [CommRing A] [IsLocalRing A] [NagataRing A] [IsReduced A]

end Normalization.OneDimensional.Completion
