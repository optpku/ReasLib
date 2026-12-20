/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.MappedResolutionComparison
public import Mathlib.CategoryTheory.Abelian.RightDerived

/-!
# Comparing an augmented complex with an injective resolution

Given a cochain complex augmented by a monomorphism from `M` in degree zero,
`ActualAcyclicAugmented.zero` extends the degree-zero augmentation of an
injective resolution of `M` across that monomorphism. The factorization uses
injectivity of the degree-zero term of the resolution and supplies the first
component of an augmented comparison.
-/

@[expose] public section
open CategoryTheory CategoryTheory.Limits
noncomputable section

namespace ActualAcyclicAugmented
variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
variable {M : C} (K : CochainComplex C ℕ) (ι : M ⟶ K.X 0)
variable (hzero : ι ≫ K.d 0 1 = 0) [hmono : Mono ι]
variable (hexact0 : (ShortComplex.mk ι (K.d 0 1) hzero).Exact)
variable (hexact : ∀ n : ℕ,
    (ShortComplex.mk (K.d n (n + 1)) (K.d (n + 1) (n + 2))
      (K.d_comp_d n (n + 1) (n + 2))).Exact)
variable (J : InjectiveResolution M)

/-- Extend the actual target augmentation along the augmented complex's monomorphism. -/
def zero : K.X 0 ⟶ J.cocomplex.X 0 :=
  @Injective.factorThru _ _ _ _ _ _ (J.ι.f 0) ι hmono

variable [HasInjectiveResolutions C]
variable (S : C ⥤ D) [S.Additive] [PreservesFiniteLimits S]

end ActualAcyclicAugmented
