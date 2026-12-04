/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ChowGroup.Moving

/-!
# Cycle moving on quasi-projective schemes

This module re-exports the cycle-moving imports, which bring together Chow
groups, proper intersection of cycles, and the dimension theory of varieties.
Proper intersection is the condition on cycle representatives that motivates
moving them within their rational equivalence classes.
-/

@[expose] public section

universe u

namespace AlgebraicGeometry.CycleGroup

variable {k : Type u} [Field k]

end AlgebraicGeometry.CycleGroup
