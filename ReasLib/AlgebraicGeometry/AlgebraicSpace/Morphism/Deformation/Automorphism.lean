/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Deformation.Parameters
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Deformation.Perturbation.Construction
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Deformation.DifferenceConstruction
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.IdentityChart

/-!
# The actual parameter and automorphism sheaf maps

On an etale algebraic-space test, the parameter is the actual right-Kan family of local
Hom morphisms on its scheme charts. Evaluating those morphisms gives a global Hom map on
the test's reduced space. Its actual diagonal perturbation is the forward sheaf map.
The reverse uses ordered differences and the actual conormal comparison on each chart.
-/

public section

open CategoryTheory AlgebraicGeometry Opposite CategoryTheory.Limits
open AlgebraicGeometry.AlgebraicSpace

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Hom.Deformation

namespace SheafComparison

variable {S : Scheme.{u}} {U U' I I' : AlgebraicSpace S}
variable (iU : U ⟶ U') (iI : I ⟶ I') (p' : I' ⟶ U') (p : I ⟶ U)
variable (Δ' : U' ⟶ I') (Δ : U ⟶ I)
 
variable (hΔ : IsPullback Δ iU iI Δ') (hp : IsPullback p iI iU p')
variable (hsec : Δ' ≫ p' = 𝟙 U')

variable (V' : spacesEtaleSite U') (T : smallEtaleSite U)

-- The chart and pullback comparisons produce deeply nested definitional equalities.

end SheafComparison

variable {S : Scheme.{u}} {U U' I I' : AlgebraicSpace S}
variable (iU : U ⟶ U') (iI : I ⟶ I') (p' : I' ⟶ U') (p : I ⟶ U)
variable (Δ' : U' ⟶ I') (Δ : U ⟶ I)
 
variable (hΔ : IsPullback Δ iU iI Δ') (hp : IsPullback p iI iU p')
variable (hsec : Δ' ≫ p' = 𝟙 U')

end AlgebraicGeometry.AlgebraicSpace.Hom.Deformation
