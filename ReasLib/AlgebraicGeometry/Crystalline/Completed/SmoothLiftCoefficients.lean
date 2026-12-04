/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Generators
public import ReasLib.AlgebraicGeometry.Crystalline.SmoothLift.DeRham
public import ReasLib.AlgebraicGeometry.Scheme.Module.AffineSections
public import ReasLib.AlgebraicGeometry.Scheme.Module.Differentials.Affine
public import ReasLib.AlgebraicGeometry.Scheme.Sheaf.AffineBasis
public import ReasLib.AlgebraicGeometry.Crystalline.Completed.SmoothLiftStages
public import ReasLib.AlgebraicGeometry.Scheme.Module.DeRham.Connection
public import ReasLib.AlgebraicGeometry.Scheme.Module.DeRham.Reduction
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Coherent

/-!
# Coefficient imports for completed smooth lifts

These imports bring together the de Rham theory of smooth lifts, reduction of
connections, and coherent sheaves on ringed sites. They also supply affine
charts and the affine descriptions of sections and differentials used to
express coefficients on a smooth lift over a `p`-adically complete base.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry.Scheme.Crystalline
open CrystallineModuleSheaf CrystallineCoefficients AlgebraicGeometry.Scheme.Modules.DeRham
open DividedPowers.PadicBase
open AlgebraicGeometry.Scheme.Modules.DeRham AlgebraicGeometry.Scheme.Modules.DeRham.Reduction
open scoped TensorProduct

universe u

namespace AlgebraicGeometry.Scheme.Crystalline.Complete

variable {p : ℕ} [Fact p.Prime] {A : Type u} [CommRing A]
variable [IsAdicComplete (Ideal.span {(p : A)}) A]
variable {IA : Ideal A} (γA : DividedPowers IA)
variable {Y : Scheme.{u}} (f : Y ⟶ Spec (.of A)) [Smooth f]
variable (I : (Spec (.of A)).IdealSheafData)
variable (γS : ∀ V : (Spec (.of A)).affineOpens, DividedPowers (I.ideal V))
variable (hc : ∀ (V : (Spec (.of A)).affineOpens) (a : Γ(Spec (.of A), V)),
  (γS V).IsDPMorphism (γS ((Spec (.of A)).affineBasicOpen a))
    ((Spec (.of A)).presheaf.map (homOfLE ((Spec (.of A)).basicOpen_le a)).op).hom)
variable (hI : AlgebraicGeometry.Scheme.Crystalline.Affine.idealCompatible IA I) (hγ : AlgebraicGeometry.Scheme.Crystalline.Affine.dividedPowersCompatible IA γA I γS)
variable (hpI : IsNilpotent (Ideal.Quotient.mk IA (p : A)))

section StageIndex

variable (e : ℕ)

end StageIndex

end AlgebraicGeometry.Scheme.Crystalline.Complete
