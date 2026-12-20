/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.CoherentFormalModule.Sections
public import ReasLib.Algebra.Module.IdealPower.Quotient
public import ReasLib.AlgebraicGeometry.Scheme.Module.Tilde.PullbackSections
public import ReasLib.CategoryTheory.InverseSystem.MittagLeffler
public import ReasLib.Algebra.Category.ModuleCat.Topology.Limit
public import Mathlib.Topology.Algebra.Nonarchimedean.AdicTopology

/-!
# Ideal-power quotients of formal sections

For a coherent formal module on the affine algebraization open `U`, let `L` be the
inverse limit of its stagewise global sections. The system `sectionsQuotientSystem`
forms the quotients `L / I^n L` with the canonical transition maps.
`restrictedSectionsQuotientSystem` takes the associated quasicoherent sheaf on
`Spec A` at each stage and restricts it to `U`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry Scheme Scheme.Modules SheafOfModules
open Scheme.Opens

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.CoherentFormalModules

variable {A : Type u} [CommRing A] [IsNoetherianRing A]

/-- The inverse system `n ↦ sectionsLimit S F / S.I ^ n sectionsLimit S F`. -/
noncomputable def sectionsQuotientSystem (S : AffineAlgebraizationSetup A)
    (F : CoherentFormalModules S.U.toScheme
      ((Scheme.idealSheafDataOfIdealOnSpec S.I).comap S.U.ι)) :
  SequentialInverseSystem (ModuleCat A) :=
  @Functor.ofOpSequence (ModuleCat A) inferInstance
    (fun n ↦ Ideal.PowerQuotient.stage S.I (sectionsLimit S F) n) (fun n ↦
    ModuleCat.ofHom
      (AdicCompletion.transitionMap S.I (sectionsLimit S F) (Nat.le_succ n)))

/-- The system of restrictions to `S.U` of the associated sheaves of the quotients
`sectionsLimit S F / S.I ^ n sectionsLimit S F`. -/
noncomputable def restrictedSectionsQuotientSystem (S : AffineAlgebraizationSetup A)
    (F : CoherentFormalModules S.U.toScheme
      ((idealSheafDataOfIdealOnSpec S.I).comap S.U.ι)) :
    SequentialInverseSystem (Modules S.U.toScheme) :=
  sectionsQuotientSystem S F ⋙
    tilde.functor (CommRingCat.of A) ⋙
    Scheme.Modules.pullback S.U.ι

end AlgebraicGeometry.Scheme.CoherentFormalModules
