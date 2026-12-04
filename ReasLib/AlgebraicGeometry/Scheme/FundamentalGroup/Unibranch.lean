/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.FundamentalGroup.GenericPoint
public import ReasLib.AlgebraicGeometry.Scheme.Unibranch

/-!
# Unibranch schemes and the geometric generic point

This module re-exports the stalkwise unibranch condition and the
constructions at the geometric generic point of an irreducible scheme.
These include the homomorphism from the étale fundamental group of the
generic residue field to that of the scheme, based at the point defined
by a separable closure of the generic residue field.
-/

@[expose] public section
open AlgebraicGeometry CategoryTheory
universe u

namespace AlgebraicGeometry.Scheme

end AlgebraicGeometry.Scheme
