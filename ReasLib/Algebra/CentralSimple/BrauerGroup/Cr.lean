/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.CentralSimple.BrauerGroup.Group
public import ReasLib.FieldTheory.Cr

/-!
# Brauer groups and `C_r` fields

This module reexports the Brauer group of a field, with multiplication induced
by tensor product of central simple algebras. It also reexports the `C_r`
property, which requires a nontrivial zero for each homogeneous polynomial of
positive degree `d` in more than `d ^ r` variables.
-/

@[expose] public section

universe u

namespace BrauerGroup

end BrauerGroup

end
