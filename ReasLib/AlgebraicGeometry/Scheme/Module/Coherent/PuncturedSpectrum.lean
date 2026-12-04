/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Pullback.Restriction
public import ReasLib.AlgebraicGeometry.Scheme.AffineAlgebraization
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Coherent
public import ReasLib.Topology.Sheaves.Abelian.Over
public import Mathlib.Algebra.Regular.Defs
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Defs

/-!
# Coherent modules on punctured spectra

This module collects imports for working with coherent sheaves on the
complement of the closed point of a local spectrum. The affine
algebraization setup provides complements of closed loci defined by ideals.
The remaining imports cover restriction along open immersions, coherent
modules on ringed sites, and abelian sheaves on slice sites, together with
regularity and maximal ideals of local rings.
-/

@[expose] public section

open CategoryTheory
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Modules

end AlgebraicGeometry.Scheme.Modules
