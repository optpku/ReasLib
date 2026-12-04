/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Restrict
public import ReasLib.AlgebraicGeometry.GroupoidsOver.VersalAt
public import ReasLib.AlgebraicGeometry.GroupoidsOver.StrongRimSchlessinger
public import ReasLib.AlgebraicGeometry.Scheme.IdealSubobject
public import ReasLib.AlgebraicGeometry.Scheme.Module.ResidueFieldSkyscraper
public import ReasLib.CategoryTheory.Fibered.ChosenCleavage.Basic.Core
import Mathlib.Tactic.CrossRefAttribute

/-!
# Imports for versality and obstructions

This module re-exports versality at finite type points and the strong Rim–Schlessinger
condition for categories fibred in groupoids. It also brings together scheme restriction,
ideal subobjects, residue-field skyscraper modules, and chosen cleavages for fibred
categories.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Functor
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidsOver

end AlgebraicGeometry.GroupoidsOver
