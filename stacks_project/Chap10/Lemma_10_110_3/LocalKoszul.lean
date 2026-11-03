/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Monoidal.Tor
public import ReasLib.Algebra.Homology.ChainComplex.FreeResolution.Bounded.LocalRing
public import ReasLib.Algebra.Homology.ChainComplex.ModuleSingle
public import ReasLib.RingTheory.Sequence.Koszul.Family
import StacksCheckRecall

/-!
# Local Koszul support for Lemma 10.110.3

@stack 00OA
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits IsLocalRing

section

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]

@[stacks 00OA "canonical finite-family Koszul linear form"]
#check @koszulLinearForm

local notation "moduleSingle[" R "]" M =>
  CategoryTheory.Functor.obj (ChainComplex.single₀ (ModuleCat R)) (ModuleCat.of R M)

end
