/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Quasicoherent.LargestSubobject
import StacksCheckRecall

/-!
# Lemma 29.4.2

The largest quasicoherent subobject contained in a prescribed subobject.

@stack 01QZ
-/

@[expose] public section

open CategoryTheory
open AlgebraicGeometry

universe u

/- Lemma 29.4.2: Every subobject of a quasicoherent module contains a unique quasicoherent
subobject characterized by unique factorization of maps from quasicoherent modules. -/

/- The universal-property witness is greatest among quasicoherent subobjects contained in
the prescribed subobject. -/

