/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.LocalRing.Quotient
public import ReasLib.RingTheory.LocalRing.ResidueField.Map
public import ReasLib.RingTheory.RingHom.Local.Quotient

@[expose] public section

/-!
# Residue fields of local quotients

@stack 05WQ

This leaf relates the residue fields at the closed points of a local ring and
of a proper quotient.  The general comparison between a prime ideal and the
zero ideal of its quotient is owned by
`ReasLib.RingTheory.Ideal.ResidueField.Quotient`; it has no local-ring
hypotheses and is deliberately not re-exported here.
-/

namespace IsLocalRing.ResidueField

universe u

end IsLocalRing.ResidueField
