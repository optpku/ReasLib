/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ProjectiveSpace.Twist.Coordinate
public import ReasLib.AlgebraicGeometry.Scheme.Module.Biproduct
public import Mathlib.Algebra.Field.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Topology

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.ProjectiveSpace

/- The scheme carrier is opaque enough that the finite-biproduct API needs its
   concrete finite-biproduct instance pinned before elaborating the public target types. -/

end AlgebraicGeometry.ProjectiveSpace
