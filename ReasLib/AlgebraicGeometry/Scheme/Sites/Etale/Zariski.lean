/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Sites.Etale
public import ReasLib.AlgebraicGeometry.Scheme.Cover.Standard

/-!
# Étale sites and standard affine covers

This module re-exports Mathlib's étale sites and the standard cover predicate for
finite affine families. The predicate requires the chart images to cover the target
and imposes a chart condition for the selected topology, including the Zariski and
étale topologies.
-/

@[expose] public section

open AlgebraicGeometry

namespace AlgebraicGeometry.Scheme

end AlgebraicGeometry.Scheme
