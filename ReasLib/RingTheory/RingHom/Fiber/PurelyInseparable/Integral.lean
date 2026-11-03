/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.RingHom.Integral
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import ReasLib.RingTheory.RingHom.Fiber.PurelyInseparable
public import ReasLib.RingTheory.RingHom.Spectrum.BaseChange
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Integral maps with purely inseparable residue fields

This leaf combines the independent integral, spectrum, and residue-field
base-change APIs when their conjunction is the natural mathematical datum.  The
individual transports remain available from their smaller owners.
-/

@[expose] public section

open PrimeSpectrum
open Topology
open scoped TensorProduct

universe u v w

namespace RingHom

namespace ResidueField

namespace MapsPurelyInseparable

end MapsPurelyInseparable

end ResidueField

end RingHom
