/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Topology.IrreducibleCloseds.Soberification.Basic
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Sober Targets of the Irreducible-Closed Soberification

This module records the canonical factorization of continuous maps through the
soberification when the target is sober.
-/

@[expose] public section

universe u v

open Set TopologicalSpace

variable {X : Type u} [TopologicalSpace X]

section

variable {Y : Type v} [TopologicalSpace Y] [QuasiSober Y] [T0Space Y]

/-- The underlying function of the canonical factorization of a continuous map through the
soberification. -/
noncomputable def IrreducibleCloseds.soberificationLiftFun (f : C(X, Y))
    (T : IrreducibleCloseds X) : Y :=
  irreducibleSetEquivPoints (IrreducibleCloseds.map f f.continuous T)

end
