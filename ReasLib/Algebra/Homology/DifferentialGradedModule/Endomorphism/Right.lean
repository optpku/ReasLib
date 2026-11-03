/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DifferentialGradedModule.Endomorphism
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Opposite

/-!
# Right Actions and Opposite Endomorphism Actions

This leaf identifies right differential graded module structures on fixed data with left
endomorphism actions of the Koszul opposite algebra.  The right-module owner remains the
canonical `DifferentialGradedModule`; handedness is changed only at this API boundary.
-/

@[expose] public section

noncomputable section

universe u v

variable {R : Type u} [CommRing R]

namespace DifferentialGradedModule

namespace WithFixedUnderlying

variable {A : CochainDGAlgebra R} {M : ℤ → ModuleCat.{v} R}
  {dM : ∀ n : ℤ, M n →ₗ[R] M (n + 1)}

end WithFixedUnderlying

end DifferentialGradedModule
