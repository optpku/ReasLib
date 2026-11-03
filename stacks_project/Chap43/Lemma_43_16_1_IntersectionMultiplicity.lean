/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.IdealSheafData.IntersectionCycle
public import stacks_project.Chap43.Lemma_43_14_3_IntersectionMultiplicity

@[expose] public section

open CategoryTheory TopologicalSpace
open AlgebraicGeometry
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

/- The expected-dimension construction is provided by the reusable intersection-cycle API. -/
#check (AlgebraicGeometry.Scheme.IdealSheafData.expectedIntersectionDimension :
  ∀ {k : Type u} [Field k] (X : SchemeOverField k) [Variety X]
    (V W : X.left.IdealSheafData) [IsIntegral V.subscheme] [IsIntegral W.subscheme], ℤ)

/- The expected-dimension computation law is provided by the reusable intersection-cycle API. -/

/- Local finiteness of intersection-cycle coefficients is provided by the reusable API. -/

/- The intersection-cycle construction is provided by the reusable API. -/

/- The intersection-cycle coefficient formula is provided by the reusable API. -/

end AlgebraicGeometry.Scheme.IdealSheafData
