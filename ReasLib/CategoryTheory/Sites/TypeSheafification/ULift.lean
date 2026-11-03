/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Sites.TypeSheafification
public import Mathlib.CategoryTheory.Limits.Types.Multiequalizer
public import Mathlib.Logic.Small.Basic

/-!
# ULift and type-valued sheafification

This file records the universe-change API for `Type`-valued sheafification.
It contains only statements stable under arbitrary applications of `ULift`;
concrete representative and image-sieve calculations remain implementation
details of their proofs.
-/

@[expose] public section

open CategoryTheory Limits Opposite

universe u v w w'

namespace CategoryTheory.GrothendieckTopology

end CategoryTheory.GrothendieckTopology
