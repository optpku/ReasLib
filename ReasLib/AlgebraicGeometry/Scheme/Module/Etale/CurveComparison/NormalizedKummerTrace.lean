/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.EtaleCohomology.Curve
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.ExtensionByZero
public import ReasLib.Algebra.Category.Ring.Sheaf.Units.Map
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

/-!
# Étale cohomology imports for the normalized Kummer trace

This module brings together étale cohomology on curves, extension by zero on the
small étale site, maps on sheaves of units, and preservation of kernels. These
imports provide the setting for studying the kernel of the Kummer power map
and extension by zero along an open immersion.
-/

@[expose] public section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.AssociatedModule
noncomputable section
universe u

namespace AlgebraicGeometry.SchemeOverField.NormalizedCurveTrace
variable {k : Type u} [Field k] [IsAlgClosed k]
variable (C : SchemeOverField k) [Curve C] [Smooth C.hom] 
variable {U : Scheme.{u}}  [IsOpenImmersion j]

variable (n : ℕ) (h_pos : 0 < n) (h_n : IsUnit (n : k))

include h_pos h_n

variable [HasSheafify U.smallEtaleTopology AddCommGrpCat.{u + 1}]

end AlgebraicGeometry.SchemeOverField.NormalizedCurveTrace
