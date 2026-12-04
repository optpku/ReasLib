/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Limit.CompactOpens
public import ReasLib.AlgebraicGeometry.Scheme.Limit.ClosedImmersion

/-!
# Inverse-limit tools for immersions of schemes

This module re-exports two ingredients used in studying immersions along
inverse systems with affine transition morphisms. It collects the base-change
setup for morphisms over a fixed stage and the results expressing
quasi-compact opens of the limit as inverse images of opens at a stage.
-/

@[expose] public section

open CategoryTheory Limits

universe u

namespace AlgebraicGeometry.Scheme.Limit

namespace QcqsMorphismBaseChange

end QcqsMorphismBaseChange

end AlgebraicGeometry.Scheme.Limit
