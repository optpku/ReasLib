/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.StandardZariskiCover

/-!
# Finite standard Zariski covers

This module re-exports finite covers by principal opens cut out by global
sections, with an arbitrary finite index type. The exported API views the
distinguished opens and their inclusions as a scheme open cover and shows
that its members are affine when the scheme is affine.
-/

@[expose] public section

open AlgebraicGeometry

universe u v w

namespace AlgebraicGeometry.Scheme.OpenCover

end AlgebraicGeometry.Scheme.OpenCover
