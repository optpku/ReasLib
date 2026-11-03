/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Topology.Sheaf.Cohomology.Cech
import StacksCheckRecall

@[expose] public section

/- Lemma 20.12.6 (0A36): let `𝒰 : U = ⋃ᵢ Uᵢ` be an open covering and let `ℱ` be an
abelian sheaf.  If every restriction map from `ℱ(U)` to an arbitrary union of finite
intersections of the covering opens is surjective, then the positive-degree Čech cohomology
of `(𝒰, ℱ)` vanishes.  The reusable owners are the intrinsic finite-intersection predicate
and the short sheaf-level vanishing theorem in `ReasLib`; this file is only the labeled check.
-/

@[stacks 0A36 "unions of finite Cech intersections"]
#check @TopCat.Presheaf.Cech.IsUnionOfFiniteIntersections

