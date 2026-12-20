/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.CategoryTheory.Preadditive.Projective.Resolution
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Algebra.Homology.ChainComplex.ModuleSingle
public import ReasLib.Algebra.Homology.HomologicalComplex.Termwise

/-!
# Free Resolutions of Modules

This file owns the chain-complex predicates for free and finite free resolutions of modules.
The more primitive termwise finiteness predicates live in
`ReasLib.Algebra.Homology.HomologicalComplex.Termwise` and apply to arbitrary complex shapes.
-/

@[expose] public section

open CategoryTheory

universe u v

namespace ChainComplex

variable {R : Type u} [Ring R]
variable {M : Type v} [AddCommGroup M] [Module R M]
variable {F : ChainComplex (ModuleCat R) ℕ}

/-- Definition 10.71.2 (2): a free resolution of an `R`-module `M` is an augmentation to
`moduleSingle R M` that is a quasi-isomorphism and whose chain-complex terms are free. -/
@[stacks 00LQ]
class IsFreeResolution (π : F ⟶ moduleSingle R M) : Prop extends QuasiIso π where
  /-- The resolving chain complex is termwise free. -/
  termwise_free : IsTermwiseFree F

namespace IsFreeResolution

end IsFreeResolution

/-- Definition 10.71.2 (3): a finite free resolution is a free resolution whose terms are also
finite `R`-modules. -/
@[stacks 00LQ]
class IsFiniteFreeResolution (π : F ⟶ moduleSingle R M) : Prop extends IsFreeResolution π where
  /-- The resolving chain complex is termwise finite. -/
  termwise_finite : IsTermwiseFinite F

namespace IsFiniteFreeResolution

end IsFiniteFreeResolution

end ChainComplex
