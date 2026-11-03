/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Henselian
public import ReasLib.RingTheory.PowerSeries.Etale
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u v

noncomputable section

/- Example 59.32.7 (1): every étale `PowerSeries ℂ`-algebra is a finite product
of trivial factors and factors `ℂ[[t]][T, T⁻¹] / (T ^ n - t)`, with the
displayed product decomposition preserving the base map. -/

/- Example 59.32.7 (2): each Laurent Kummer factor factors through the
localization at `t`, corresponding to the open `D(t) ⊂ Spec(ℂ[[t]])`. -/

/- Example 59.32.7 (3): every étale covering of `Spec (PowerSeries ℂ)` is
refined by the identity covering. -/

/- Example 59.32.7 (4): for a strictly henselian local ring, positive-degree
cohomology on the small étale site of its spectrum vanishes. -/

