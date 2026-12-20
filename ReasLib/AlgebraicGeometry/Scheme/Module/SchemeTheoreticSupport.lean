/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Support

/-!
# Scheme-theoretic support of a module sheaf

This leaf owns the scheme-level interface identifying ideal-sheaf data with
the annihilator-defined closed subscheme associated to a finite-type
quasi-coherent module sheaf.  The underlying point-set support remains the
ringed-space module-support owner.
-/

@[expose] public section

open CategoryTheory
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry
namespace Scheme.Modules

variable {X : Scheme.{u}} (ℱ : X.Modules)

/-- The ideal-sheaf datum obtained from the annihilators of the modules of sections of `ℱ`
on affine opens. -/
def schemeTheoreticSupport : X.IdealSheafData :=
  Scheme.IdealSheafData.ofIdeals fun U ↦
    Module.annihilator Γ(X, U.1) (Γ(ℱ, U.1))

/-- Ideal-sheaf data `I` is a scheme-theoretic support of `ℱ` when its ideal on each affine
open is the annihilator of the corresponding module of sections. -/
@[stacks 05JV]
def IsSchemeTheoreticSupport (I : X.IdealSheafData) : Prop :=
  ∀ U : X.affineOpens, I.ideal U = Module.annihilator Γ(X, U.1) (Γ(ℱ, U.1))

/-- The affine-open annihilator characterization of scheme-theoretic support. -/
@[stacks 05JV]
theorem isSchemeTheoreticSupport_iff (I : X.IdealSheafData) :
    IsSchemeTheoreticSupport ℱ I ↔
      ∀ U : X.affineOpens, I.ideal U = Module.annihilator Γ(X, U.1) (Γ(ℱ, U.1)) := Iff.rfl

end Scheme.Modules
end AlgebraicGeometry
