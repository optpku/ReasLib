/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.AlgebraSheaf.SymmetricPower
public import ReasLib.AlgebraicGeometry.Scheme.QuasiCoherentAlgebra.Graded

/-!
# Symmetric-power comparisons for graded quasi-coherent algebras

This file characterizes the canonical maps from symmetric powers of the degree-one piece to
the homogeneous pieces of an explicitly graded quasi-coherent algebra.
-/

@[expose] public section

open CategoryTheory
open SheafOfModules.RingedSite
open TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.GradedQcAlgebra

variable {S : Scheme.{u}} (A : GradedQcAlgebra S)

/-- The ordered product of a finite family of degree-one local sections, formed using the
homogeneous unit and multiplication. -/
def iteratedMul (U : (Opens S)ᵒᵖ) :
    (n : ℕ) → (SymmetricPower.UFin n → (A.degreePiece 1).val.obj U) →
      (A.degreePiece n).val.obj U
  | 0, _ => A.one U
  | n + 1, x =>
      A.mul U n 1
        (iteratedMul U n (fun i ↦ x ⟨Fin.castSucc i.down⟩))
        (x ⟨Fin.last n⟩)

end AlgebraicGeometry.Scheme.GradedQcAlgebra
