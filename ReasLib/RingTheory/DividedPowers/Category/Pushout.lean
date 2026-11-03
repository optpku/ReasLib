/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Algebra.TensorProduct.RingHom
public import ReasLib.RingTheory.DividedPowers.Category.Colimits
public import ReasLib.RingTheory.DividedPowers.Category.Quotient
public import Mathlib.Algebra.Category.Ring.Constructions
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import Mathlib.RingTheory.DividedPowers.SubDPIdeal
public import Mathlib.RingTheory.TensorProduct.Maps
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Pushouts of Divided Power Rings

This module records the quotient and tensor-product descriptions attached to a pushout of
divided power rings.  Algebra structures depending on the two legs of the span are confined to
the concrete data definitions below.
-/

open CategoryTheory CategoryTheory.Limits
open DividedPowers

universe u

noncomputable section

namespace DividedPowerRing.Pushout

namespace tensorIdeal

end tensorIdeal

namespace tensorProductTo

end tensorProductTo

end DividedPowerRing.Pushout
