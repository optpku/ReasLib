/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.DividedPowers.SquaredOrigin.Algebra
public import ReasLib.RingTheory.DividedPowers.Envelope.Crystalline
public import ReasLib.RingTheory.DividedPowers.DeRham.CrystallineOmega
public import Mathlib.RingTheory.AdicCompletion.Algebra

/-!
# Divided-power envelopes at the squared origin

This module gathers the algebraic presentation of
`𝔽_p[x, y] / (x², xy, y²)` and the crystalline divided-power envelope
infrastructure for studying that presentation. It also re-exports adic
completion for algebras and the construction of the `p`-adically completed
relative divided-power differential module.
-/

@[expose] public section

noncomputable section

open CategoryTheory DividedPowers

namespace Crystalline.SquaredOrigin

end Crystalline.SquaredOrigin
