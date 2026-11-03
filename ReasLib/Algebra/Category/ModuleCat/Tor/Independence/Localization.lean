/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Tactic.TFAE
public import ReasLib.Algebra.Category.ModuleCat.Tor.Independence.BaseChange
public import ReasLib.Algebra.Category.ModuleCat.Tor.TensorAction
public import ReasLib.Algebra.Module.LocalizedModule.AtPrime
import Mathlib.Tactic.CrossRefAttribute

/-!
# Tor independence and localization

Tor independence of two commutative algebras can be tested either at compatible prime
localizations of the algebras or by localizing their positive Tor modules over the tensor-product
algebra.

@stack 08HX
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

universe u

namespace CategoryTheory.ModuleCat.Tor.IsIndependent

end CategoryTheory.ModuleCat.Tor.IsIndependent
