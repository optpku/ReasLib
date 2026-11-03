/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Proetale.Cohomology.Galois

/-!
# Lemma 61.22.1

Pro-étale cohomology of completed Galois sheaves agrees with continuous Galois
cohomology for profinite and adically complete coefficients.
-/

@[expose] public section

open CategoryTheory
open AlgebraicGeometry AlgebraicGeometry.Scheme

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.ProEt

section Profinite

variable (K Ksep : Type u) [Field K] [Field Ksep] [Algebra K Ksep]
  [IsSepClosure K Ksep] (M : Type u) [AddCommGroup M] [TopologicalSpace M]
  [IsTopologicalAddGroup M] [CompactSpace M] [T2Space M]
  [TotallyDisconnectedSpace M] [DistribMulAction (Gal(Ksep / K)) M]
  [ContinuousSMul (Gal(Ksep / K)) M]

/- Lemma 61.22.1 (1) -/

end Profinite

section Adic

variable (K Ksep : Type u) [Field K] [Field Ksep] [Algebra K Ksep]
  [IsSepClosure K Ksep] (Λ : Type u) [CommRing Λ] [IsNoetherianRing Λ]
  (I : Ideal Λ) (M : Type u) [AddCommGroup M] [Module Λ M]
  [IsAdicComplete I M] [DistribMulAction (Gal(Ksep / K)) M]
  [SMulCommClass (Gal(Ksep / K)) Λ M]
  [hcont : @ContinuousSMul (Gal(Ksep / K)) M _ _ (Ideal.adicModuleTopology I M)]

/- Lemma 61.22.1 (2) -/

end Adic

end AlgebraicGeometry.Scheme.ProEt

end
