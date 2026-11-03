/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.FGModuleCat.ChangeOfRings
public import ReasLib.RingTheory.Ideal.Principal
public import ReasLib.Algebra.Module.LocalizedModule.Away.Gluing.Formal.Single
import Mathlib.Tactic.CrossRefAttribute

/-!
# Finite modules in single-element formal gluing

Extension of scalars restricts to finitely generated modules.  For the
principal-adic completion of a Noetherian ring, this restriction packages the
completion and localization components into the finite-module pullback and is
an equivalence.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

variable {R : Type u} [CommRing R] (f : R)

