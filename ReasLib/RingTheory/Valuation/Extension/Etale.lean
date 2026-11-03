/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import ReasLib.RingTheory.Valuation.Extension
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Etale branches of valuation rings

An etale algebra localized at a prime over the source maximal ideal is again a valuation-ring
extension, and its induced value-group map is bijective.

@stack 0ASJ
-/

open IsLocalRing

universe u v

namespace Algebra.Etale

-- Proof strategy: valuation rings have weak dimension at most one; transfer
-- this bound across the etale map and apply the local weak-dimension
-- characterization at `m` to obtain the domain component.

-- Proof strategy: use etale invariance of weak dimension and the equivalence
-- between weak dimension at most one and valuation-ring prime localizations;
-- evaluate it at `m`.

-- Proof strategy: the etale lying-over hypothesis identifies the image of
-- `maximalIdeal A` with the maximal ideal of `Localization.AtPrime m`, giving
-- locality.  Flatness of the etale localization and the target domain give
-- injectivity of the algebra map; package both fields of the extension class.

-- Proof strategy: injectivity of the value-group map follows from its strict
-- monotonicity.  For surjectivity, represent a nonzero target value by a local
-- element; finite etale approximation and finiteness of the value-group quotient
-- give a positive power equal to a source value up to a unit.  Apply the
-- height-one power-descent theorem and cancel that power in the ordered value
-- group.  Handle zero separately.

end Algebra.Etale

end
