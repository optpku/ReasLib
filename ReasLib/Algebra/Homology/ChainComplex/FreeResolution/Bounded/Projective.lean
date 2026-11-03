/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Algebra.Homology.ChainComplex.FreeResolution.Bounded
public import ReasLib.Algebra.Category.ModuleCat.ProjectiveResolution.Bounded
public import ReasLib.CategoryTheory.Abelian.Projective.Resolution.Syzygy

/-!
# Bounded free resolutions as projective resolutions

This leaf supplies the categorical view of bounded free resolutions. It depends on the canonical
projective-resolution boundedness owner, while the converse constructions requiring local-ring or
finiteness hypotheses remain in commutative-algebra applications.
-/

@[expose] public section

open CategoryTheory

universe u v

namespace ChainComplex.FreeResolution

variable {R : Type u} [Ring R]
variable {M : Type v} [AddCommGroup M] [Module R M]

end ChainComplex.FreeResolution

namespace CategoryTheory.ProjectiveResolution

variable {R : Type u} [Ring R]
variable {M : Type v} [AddCommGroup M] [Module R M]

end CategoryTheory.ProjectiveResolution

namespace ChainComplex.FiniteFreeResolution

variable {R : Type u} [Ring R]
variable {M : Type v} [AddCommGroup M] [Module R M]

end ChainComplex.FiniteFreeResolution
