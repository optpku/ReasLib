/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.DeRham.LogPole.Boundary
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Invertible

/-!
# Logarithmic boundary constructions and invertible modules

This module re-exports the logarithmic de Rham boundary interface for schemes
and the tensor and duality API for invertible modules on ringed sites. These
provide the boundary and coefficient constructions for log-pole vanishing
questions.
-/

@[expose] public section

open CategoryTheory
open AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.DeRham.LogPole

end AlgebraicGeometry.Scheme.DeRham.LogPole
