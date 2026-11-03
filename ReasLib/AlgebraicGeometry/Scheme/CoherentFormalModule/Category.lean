/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.CoherentFormalModule.Kernel
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Coherent.Closure
public import Mathlib.CategoryTheory.Abelian.FunctorCategory

/-!
# The abelian category of coherent formal modules

Cokernels and finite products are computed stagewise. Kernels are formed by taking the kernel
of the map of inverse-limit sheaves and then its ideal-power quotients; the stagewise kernel
system need not itself be a coherent formal module.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme

end AlgebraicGeometry.Scheme
