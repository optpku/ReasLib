/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import ReasLib.Algebra.Homology.HomotopyCategory.QuasiIso
public import ReasLib.Algebra.Module.LocalizedModule.Away.Cech.Alternating
public import ReasLib.CategoryTheory.Adjunction.HomotopyCategory
public import ReasLib.RingTheory.Sequence.Koszul.Family
import Mathlib.Tactic.CrossRefAttribute

/-!
# Flat base change for Koszul and extended Cech complexes

When a flat ring map is an isomorphism modulo a finitely generated ideal, scalar extension is a
quasi-isomorphism on the Koszul and extended alternating Cech complexes supported on that ideal.

@stack 091M
-/

@[expose] public section

noncomputable section

open CategoryTheory ComplexShape

universe u

namespace KoszulComplex

end KoszulComplex

namespace LocalizedModule.Away.Cech.Alternating

end LocalizedModule.Away.Cech.Alternating
