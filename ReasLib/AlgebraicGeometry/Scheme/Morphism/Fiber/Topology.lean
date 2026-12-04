/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Fiber

/-!
# Topology of scheme-theoretic fibers

This module re-exports Mathlib's theory of scheme-theoretic fibers. In
particular, `Scheme.Hom.fiberHomeo` identifies the underlying space of the
fiber over a point with the preimage of that point, equipped with the
subspace topology.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Hom

end AlgebraicGeometry.Scheme.Hom
