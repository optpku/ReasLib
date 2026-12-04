/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.UpperShriek.BaseChange
public import ReasLib.Algebra.Category.ModuleCat.Tor.Independence.Flat
public import ReasLib.RingTheory.RingHom.Perfect.Flat

/-!
# Base change for upper shriek and perfect maps

This module re-exports the base-change constructions for polynomial presentations used in
upper shriek. It also brings together the theory of flat modules and Tor independence with
the polynomial-presentation criterion for perfect ring maps in the flat, finitely presented
setting.
-/

@[expose] public section

open CategoryTheory
open ModuleCat
open scoped TensorProduct

noncomputable section

universe u

namespace CategoryTheory
namespace ModuleCat
namespace UpperShriek

end UpperShriek
end ModuleCat
end CategoryTheory
