/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Quasicoherent.LargestSubobject
import StacksCheckRecall

/-!
# Lemma 67.14.2

The largest quasicoherent subobject contained in a prescribed subobject of a
quasicoherent module on an algebraic space.

@stack 04CK
-/

@[expose] public section

open CategoryTheory
open AlgebraicGeometry
open AlgebraicGeometry.AlgebraicSpace

universe u

/- Lemma 67.14.2: Every subobject of a quasicoherent module on an algebraic space
contains a unique quasicoherent subobject characterized by unique factorization of
maps from quasicoherent modules. -/

/- The universal-property witness is greatest among quasicoherent subobjects contained in
the prescribed subobject. -/

