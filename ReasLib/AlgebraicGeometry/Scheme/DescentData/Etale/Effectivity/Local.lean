/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Restrict
public import ReasLib.AlgebraicGeometry.Scheme.DescentData.Etale.Effectivity
public import ReasLib.AlgebraicGeometry.Scheme.DescentData.Etale.Pullback

/-!
# Local effectivity of étale descent data

Effectivity of an étale descent datum can be checked on an open cover when the canonical
functors on pairwise intersections are fully faithful and those on triple intersections
are faithful.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace AlgebraicGeometry.Scheme.DescentData.Etale.IsEffective

end AlgebraicGeometry.Scheme.DescentData.Etale.IsEffective
