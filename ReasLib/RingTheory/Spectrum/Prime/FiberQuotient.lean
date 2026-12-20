/-
Adapted from AxiomMath/Stacks, revision c496df0d9beea9deaeabcea8492605f9a0a2313b.
Source: https://github.com/AxiomMath/Stacks
Released under Apache 2.0 license as described in LICENSES/Stacks.LICENSE.
  StacksCore/RingTheory/Spectrum/Prime/Fiber.lean
-/

module

public import ReasLib.RingTheory.Algebra.TensorProduct.RightAlgebra
public import Mathlib.RingTheory.LocalRing.ResidueField.Fiber
public import ReasLib.RingTheory.Localization.Ideal

/-! # The fibre of a prime as a quotient of a localization
-/

@[expose] public section

open Algebra

namespace Ideal

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] (p : Ideal R) [p.IsPrime]
variable (Sp : Type*) [CommRing Sp] [Algebra S Sp] [Algebra R Sp] [IsScalarTower R S Sp]
  [IsLocalization (Algebra.algebraMapSubmonoid S p.primeCompl) Sp]

open scoped Algebra.TensorProduct.Right in
/-- The fibre `κ(𝔭) ⊗_R S` is isomorphic to `Sₚ ⧸ 𝔭Sₚ`, for *any* localisation `Sₚ` of `S` at
the image of `R ∖ 𝔭`.

This generalises `Ideal.Fiber.algEquivAux₁`, which is the case `Sₚ = Localization …`, and
restates the ideal as `𝔭 · Sₚ` extended from `R` in one step instead of through `S`. The two
spellings agree by `Ideal.map_map` and `IsScalarTower.algebraMap_eq`. -/
noncomputable def Fiber.ringEquivQuotient :
    p.Fiber S ≃+* (Sp ⧸ p.map (algebraMap R Sp)) :=
  (Fiber.algEquivAux₁ p).toRingEquiv.trans <|
    Ideal.quotientEquiv _ _
      (IsLocalization.algEquiv (Algebra.algebraMapSubmonoid S p.primeCompl)
        (Localization (Algebra.algebraMapSubmonoid S p.primeCompl)) Sp).toRingEquiv <| by
  rw [Ideal.map_map, Ideal.map_map]
  congr 1
  ext r
  simp [← IsScalarTower.algebraMap_apply R S Sp]

/-- **Stacks 00E7**, clause (2) ⇔ clause (3): the fibre `κ(𝔭) ⊗_R S` is nonzero if and only if
`S_𝔭 / 𝔭 S_𝔭` is nonzero.

The corresponding image criterion is `PrimeSpectrum.nontrivial_iff_mem_rangeComap`. -/
@[stacks 00E7 "(2) ⇔ (3)"]
theorem nontrivial_fiber_iff :
    Nontrivial (p.Fiber S) ↔ Nontrivial (Sp ⧸ p.map (algebraMap R Sp)) :=
  (Fiber.ringEquivQuotient p Sp).toEquiv.nontrivial_congr

variable (S)
variable (SpS : Type*) [CommRing SpS] [Algebra (S ⧸ p.map (algebraMap R S)) SpS]
  [IsLocalization (Algebra.algebraMapSubmonoid (S ⧸ p.map (algebraMap R S)) p.primeCompl) SpS]

include S in
/-- **Stacks 00E7**, clause (3) ⇔ clause (4): `S_𝔭 / 𝔭 S_𝔭` is nonzero if and only if
`(S/𝔭S)_𝔭` is nonzero. -/
@[stacks 00E7 "(3) ⇔ (4)"]
theorem nontrivial_quotient_localization_iff :
    Nontrivial SpS ↔ Nontrivial (Sp ⧸ p.map (algebraMap R Sp)) :=
  have : IsLocalization (Algebra.algebraMapSubmonoid (S ⧸ p.map (algebraMap R S))
      (Algebra.algebraMapSubmonoid S p.primeCompl)) SpS := by
    rw [Algebra.algebraMapSubmonoid_map_map]
    infer_instance
  (IsLocalization.quotientEquivOfTower (Algebra.algebraMapSubmonoid S p.primeCompl)
    p Sp SpS).toEquiv.nontrivial_congr

end Ideal
