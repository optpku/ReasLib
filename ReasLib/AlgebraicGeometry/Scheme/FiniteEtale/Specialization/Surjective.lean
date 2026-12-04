/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.FiniteEtale.Specialization
public import Mathlib.AlgebraicGeometry.Geometrically.Reduced

/-!
# Specialization maps and geometrically reduced fibers

This module brings together the finite étale construction of specialization
maps on fundamental groups and the scheme-theoretic API for geometrically
reduced fibers. The specialization maps compare the groups of the more
general and special geometric fibers.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.PreGaloisCategory
open AlgebraicGeometry

universe u w

namespace EtaleFundamentalGroup.IsSpecializationMap

end EtaleFundamentalGroup.IsSpecializationMap
