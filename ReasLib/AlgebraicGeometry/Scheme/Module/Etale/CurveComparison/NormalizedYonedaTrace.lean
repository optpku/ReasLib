/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.NormalizedKummerTrace

/-!
# Étale cohomology imports for the Yoneda trace

This module reexports the normalized Kummer trace prerequisites for smooth
curves over algebraically closed fields. They include étale cohomology,
extension by zero along open immersions, and maps on sheaves of units.
-/

@[expose] public section
open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian
open AlgebraicGeometry.Scheme.AssociatedModule
noncomputable section
universe u

namespace AlgebraicGeometry.SchemeOverField.NormalizedCurveTrace
variable {k : Type u} [Field k] [IsAlgClosed k]
variable (C : SchemeOverField k) [Curve C] [Smooth C.hom] 
variable {U : Scheme.{u}}  [IsOpenImmersion j]

variable [HasSheafify U.smallEtaleTopology AddCommGrpCat.{u + 1}]

variable (n : ℕ) (h_pos : 0 < n) (h_n : IsUnit (n : k))

end AlgebraicGeometry.SchemeOverField.NormalizedCurveTrace
