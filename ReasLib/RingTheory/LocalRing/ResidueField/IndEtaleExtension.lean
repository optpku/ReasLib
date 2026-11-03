/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.LocalRing.ResidueField.Map
public import ReasLib.RingTheory.RingHom.IndEtale
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Ind-etale local extensions realizing residue-field extensions

This leaf owns the local ind-etale producer for separable algebraic extensions
of a local ring's residue field.  Filtered-system presentations remain proof
infrastructure behind the map-level `RingHom.IndEtale` conclusion.

@stack 09E0
-/

@[expose] public section

universe u v

namespace IsLocalRing.ResidueField

end IsLocalRing.ResidueField
