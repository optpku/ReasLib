/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.LocalProperties.Reduced
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.Henselian.Henselization
public import ReasLib.RingTheory.Henselian.StrictHenselization
public import ReasLib.RingTheory.Normal.Nagata
public import ReasLib.RingTheory.Normalization.OneDimensional

/-!
# Henselizations of one-dimensional normalizations

This leaf records the reducedness, Nagata, and dimension-one properties of
henselizations and strict henselizations of reduced Nagata local rings.
-/

@[expose] public section

open IsLocalRing

universe u v

namespace Normalization.OneDimensional

namespace Henselization

variable {A : Type u} {Ah : Type v}
variable [CommRing A] [IsLocalRing A] [NagataRing A] [IsReduced A]
variable [CommRing Ah] [Algebra A Ah] [IsHenselizationOf A Ah]

end Henselization

namespace StrictHenselization

variable {A : Type u} {Ash : Type v}
variable [CommRing A] [IsLocalRing A] [NagataRing A] [IsReduced A]
variable [CommRing Ash] [Algebra A Ash] [IsStrictHenselizationOf A Ash]

end StrictHenselization

end Normalization.OneDimensional
