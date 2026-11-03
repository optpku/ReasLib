/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Monoidal.Bimod.ChangeOfScalars
public import ReasLib.RingTheory.Sequence.Koszul.Map
public import ReasLib.RingTheory.Sequence.Koszul.Monoid
import Mathlib.Tactic.CrossRefAttribute

/-!
# Functoriality of module-valued Koszul algebras

A linear map intertwining two linear forms induces a morphism of their commutative Koszul
algebras. The target Koszul algebra may then be restricted to a canonical bimodule over the
source algebra; its left action is multiplication after applying the Koszul map.

@stack 0624
-/

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory

noncomputable section

universe u

namespace KoszulComplex

variable {R E E' E'' : Type u} [CommRing R]
variable [AddCommGroup E] [Module R E] [AddCommGroup E'] [Module R E']
variable [AddCommGroup E''] [Module R E'']
variable {phi : E →ₗ[R] R} {phi' : E' →ₗ[R] R} {phi'' : E'' →ₗ[R] R}

end KoszulComplex
