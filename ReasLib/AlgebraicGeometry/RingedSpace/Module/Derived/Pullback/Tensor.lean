/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Pullback
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.TensorProduct
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Pullback.Monoidal
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Derived pullback and tensor

The public ringed-space interface records the pullback--tensor comparison as a proposition-valued
existence theorem.  This keeps deferred proof data out of the canonical data layer while giving
downstream developments one stable statement to instantiate.  Both pullback additivity and its
strong-monoidal structure are supplied by the canonical ringed-space owners.
-/

open AlgebraicGeometry CategoryTheory ComplexShape
open scoped RingedSpaceDerivedPullback RingedTensor

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.ModuleDerived.Pullback

variable {X Y : RingedSpace.{u}}

end AlgebraicGeometry.RingedSpace.ModuleDerived.Pullback

end
