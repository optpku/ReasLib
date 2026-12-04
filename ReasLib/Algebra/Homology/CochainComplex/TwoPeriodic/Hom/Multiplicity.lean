/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.TwoPeriodic.Hom.Boundary
public import ReasLib.Algebra.Homology.CochainComplex.TwoPeriodic.EulerCharacteristic
public import ReasLib.Algebra.Homology.CochainComplex.TwoPeriodic.ShortExact

/-!
# Multiplicity and morphisms of two-periodic complexes

This module brings together the multiplicity theory of two-periodic cochain
complexes in its Euler characteristic and short exact sequence settings. It also
reexports finite-length results for kernels and cokernels of maps of
two-periodic endomorphism complexes and the homology isomorphism for complexes
with zero differentials.
-/

@[expose] public section

open CategoryTheory Limits

universe u v

namespace CategoryTheory.TwoPeriodicEndomorphism.Hom

variable {R : Type u} [Ring R]
variable {K L : TwoPeriodicEndomorphism (ModuleCat.{v} R)}

end CategoryTheory.TwoPeriodicEndomorphism.Hom
