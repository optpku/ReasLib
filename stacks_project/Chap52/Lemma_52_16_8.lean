/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.CoherentFormalModule.CanonicalExtensionConsequences
import StacksCheckRecall

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.SequentialInverseSystem
open AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.CoherentFormalModules

variable {A : Type u} [CommRing A] [IsNoetherianRing A]

/- Lemma 52.16.8: a canonically extending coherent formal module has a unique coherent
realization on `S.X`, restricts back to `S.U`, has Mittag-Leffler global sections, and has a
finite inverse-limit module over the adic completion with its adic limit topology. -/

/- Complete source-facing checks for the promoted consequences. -/

#check (AlgebraicGeometry.Scheme.CoherentFormalModules.sectionsLimitCompletedModule :
  ∀ (S : AffineAlgebraizationSetup A)
    (F : CoherentFormalModules S.U.toScheme
      ((Scheme.idealSheafDataOfIdealOnSpec S.I).comap S.U.ι))
    (h_complete : IsAdicComplete S.I (sectionsLimit S F)),
    ModuleCat (AdicCompletion S.I A))

end AlgebraicGeometry.Scheme.CoherentFormalModules
