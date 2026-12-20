/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Algebra.Prod
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import Mathlib.FieldTheory.Separable
public import Mathlib.RingTheory.LocalRing.Pullback
public import ReasLib.AlgebraicGeometry.FormalDeformation.ArtinianLocal.Instances
public import ReasLib.AlgebraicGeometry.FormalDeformation.SmallExtension
public import ReasLib.RingTheory.LocalRing.Length.ResidueImage
public import ReasLib.RingTheory.LocalRing.ResidueField.Surjective
import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.RingTheory.AdicCompletion.Noetherian
import Mathlib.RingTheory.Henselian

/-!
# Fibre products of cospans in `ArtinianLocalAlgCat`

The fibre product of a cospan of residue-identified Artinian local algebras is
the algebra pullback of its underlying maps, with the induced residue-field
identification.
-/

@[expose] public section

open CategoryTheory IsLocalRing

universe u

variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]

namespace ArtinianLocalAlgCat

variable {A A1 A2 : ArtinianLocalAlgCat Λ k}

private theorem exists_root_with_residue (B : ArtinianLocalAlgCat Λ k)
    (p : Polynomial Λ) (hp : p.Monic) (x : k)
    (hx : Polynomial.aeval x p = 0) (hx' : Polynomial.aeval x p.derivative ≠ 0) :
    ∃ b : B.carrier, Polynomial.aeval b p = 0 ∧
      B.residueFieldIso (residue _ b) = x := by
  letI : HenselianLocalRing B.carrier :=
    { toIsLocalRing := inferInstance
      is_henselian := fun f hf a₀ h₀ h' =>
        HenselianRing.is_henselian f hf a₀ h₀ (h'.map (residue B.carrier)) }
  let r : B.carrier →ₐ[Λ] k :=
    B.residueFieldIso.toAlgHom.comp (Ideal.Quotient.mkₐ Λ (IsLocalRing.maximalIdeal B.carrier))
  have hr : Function.Surjective r := B.residueFieldIso.surjective.comp residue_surjective
  obtain ⟨b, hb, hbx⟩ := ((HenselianLocalRing.TFAE B.carrier).out 1 3 rfl rfl).mp
    (inferInstance : HenselianLocalRing B.carrier)
    r.toRingHom hr (p.map (algebraMap Λ B.carrier)) (hp.map _) x
    (by simpa [Polynomial.eval₂_map, Polynomial.aeval_def] using hx)
    (by simpa [Polynomial.derivative_map, Polynomial.eval₂_map, Polynomial.aeval_def] using hx')
  exact ⟨b, by simpa [Polynomial.IsRoot, Polynomial.eval_map_algebraMap] using hb, hbx⟩

end ArtinianLocalAlgCat
