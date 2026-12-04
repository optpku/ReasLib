/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Sections.Length
public import ReasLib.AlgebraicGeometry.Scheme.Module.Pullback.Restriction
public import ReasLib.AlgebraicGeometry.Scheme.AffineAlgebraization
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Coherent
public import Mathlib.Algebra.Regular.Defs
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Defs

/-!
# Imports for coherent Euler characteristic comparisons

This module brings together lengths of module sections, affine
algebraization, and coherence on ringed sites. It also reexports the
comparison between pulling back a restricted module and restricting its
pullback, together with regularity and maximal-ideal definitions.
-/

@[expose] public section

open CategoryTheory
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules

end AlgebraicGeometry.Scheme.Modules
