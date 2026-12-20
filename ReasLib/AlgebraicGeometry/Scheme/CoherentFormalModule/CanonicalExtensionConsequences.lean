/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.CoherentFormalModule.CanonicalExtension
import ReasLib.AlgebraicGeometry.Scheme.Module.FiniteLocallyFree.Affine
import ReasLib.AlgebraicGeometry.Scheme.Module.FiniteLocallyFree.Rank
public import ReasLib.AlgebraicGeometry.Scheme.Noetherian.Open
import Mathlib.CategoryTheory.Functor.ReflectsIso.Exact
public import ReasLib.CategoryTheory.InverseSystem.MittagLeffler
public import ReasLib.RingTheory.AdicCompletion.CompleteModule
public import ReasLib.RingTheory.Topology.Adic.InverseLimit

/-!
# The completed scalar action on the limit of sections

The global sections of the stages of a coherent formal module form an inverse
system of `A`-modules. If its limit is `I`-adically complete,
`sectionsLimitCompletedModule` equips that limit with its canonical module
structure over the `I`-adic completion of `A`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.SequentialInverseSystem
open AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.CoherentFormalModules

variable {A : Type u} [CommRing A] [IsNoetherianRing A]

/-- The inverse limit of global sections, equipped with its canonical module structure over
the `S.I`-adic completion of `A`. -/
noncomputable def sectionsLimitCompletedModule (S : AffineAlgebraizationSetup A)
    (F : CoherentFormalModules S.U.toScheme
      ((Scheme.idealSheafDataOfIdealOnSpec S.I).comap S.U.ι))
    (h_complete : IsAdicComplete S.I (sectionsLimit S F)) :
    ModuleCat (AdicCompletion S.I A) :=
  @ModuleCat.of (AdicCompletion S.I A) _ (sectionsLimit S F) _
    (@IsAdicComplete.completedModule A _ S.I (sectionsLimit S F) _ _
      h_complete)

end AlgebraicGeometry.Scheme.CoherentFormalModules
