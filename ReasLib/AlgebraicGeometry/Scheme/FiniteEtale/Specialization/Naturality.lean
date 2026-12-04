/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.FiniteEtale.Specialization
public import ReasLib.AlgebraicGeometry.Scheme.GeometricPoint.FiberMap
public import Mathlib.Topology.Algebra.Category.ProfiniteGrp.Basic

/-!
# Naturality of specialization in finite étale geometry

The imports bring together specialization maps of étale fundamental groups,
maps of geometric fibers, and the category of profinite groups.
Specialization is described in terms of the pullback of finite étale covers
between geometric fibers via a strict henselization.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.PreGaloisCategory
open AlgebraicGeometry

universe u w

namespace EtaleFundamentalGroup.IsSpecializationMap

end EtaleFundamentalGroup.IsSpecializationMap
