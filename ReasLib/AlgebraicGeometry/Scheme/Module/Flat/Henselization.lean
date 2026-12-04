/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.Data.List.TFAE
public import Mathlib.RingTheory.IsTensorProduct
public import ReasLib.Algebra.Module.Flat.Relative
public import ReasLib.RingTheory.Henselian.Henselization
public import ReasLib.RingTheory.Henselian.StrictHenselization
import Mathlib.Tactic.CrossRefAttribute

/-!
# Relative flatness and henselizations

This module re-exports flatness after restriction of scalars along a ring map,
as well as henselization and strict henselization of local rings. The imports
also supply schemes, an interface for recognizing tensor products, and a
predicate for lists of equivalent propositions.
-/

@[expose] public section

open AlgebraicGeometry

universe u v w x y z

namespace IsHenselizationOf

end IsHenselizationOf
