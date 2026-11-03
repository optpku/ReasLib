/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.SupportedOn.Adjunction
public import ReasLib.Algebra.Category.ModuleCat.SupportedOn.ClosedSupport
import StacksCheckRecall

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace CategoryTheory.ModuleCat.SupportedOn

variable {A : Type u} [CommRing A] [IsNoetherianRing A]

/- Remark 51.5.6 (1): for a Noetherian ring and a specialization-stable subset
`T ⊆ Spec(A)`, bounded-below derived sections `RΓ_T` is right adjoint to the inclusion
`D⁺_T(A) ⥤ D⁺(A)`. -/

/- Remark 51.5.6 (2): after forgetting the support-valued bounded target,
bounded-below derived sections agree canonically with unbounded derived sections on
`DerivedCategory.Plus.ι.obj K`. -/

/- Remark 51.5.6 (3): if the Noetherian ring `A` has finite Krull dimension, then
unbounded derived sections `RΓ_T` is right adjoint to the inclusion
`D_T(A) ⥤ D(A)`. -/

variable (T : Set (PrimeSpectrum A)) [Fact (StableUnderSpecialization T)]
variable (K : DerivedCategory (ModuleCat.{u} A)) (i : ℤ)

/- Remark 51.5.6 (4): `Hⁱ_T(K)` is the degree-`i` cohomology of the total
right-derived supported-sections object `RΓ_T(K)`. -/

/- Remark 51.5.6 (5): `derivedSections T` is the total right-derived functor of
the supported-sections functor `coreflector T`. -/

variable (hT : StableUnderSpecialization T)

/- Remark 51.5.6 (6): `Hⁱ_T(K)` is canonically the filtered colimit of
`Hⁱ_Z(K)` over closed subsets `Z ⊆ T`. -/

end CategoryTheory.ModuleCat.SupportedOn
