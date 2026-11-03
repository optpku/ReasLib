/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.Single
public import Mathlib.CategoryTheory.Sites.Abelian
public import ReasLib.AlgebraicGeometry.Crystalline.Connection
public import ReasLib.AlgebraicGeometry.Crystalline.Module.Tensor
public import ReasLib.AlgebraicGeometry.Crystalline.Module.Sections

/-! # De Rham complexes of crystals

The terms are sections of module-sheaf tensors with exterior powers of canonical
divided-power differentials. The differential is induced by the canonical sheaf connection.
-/

@[expose] public section

noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry.Scheme.Crystalline AlgebraicGeometry.Scheme.Modules
open CrystallineModuleSheaf CrystallineModuleSheaf.CrisModuleSheaf
open SheafOfModules.RingedSite
open scoped AlgebraicGeometry RelativeDerivation
universe u

namespace AlgebraicGeometry.Scheme.Crystalline
variable {S : Scheme.{u}} {I : S.IdealSheafData}
variable {γ : ∀ V : S.affineOpens, DividedPowers (I.ideal V)}
variable {h_compatible : ∀ (V : S.affineOpens) (f : Γ(S, V)),
  (γ V).IsDPMorphism (γ (S.affineBasicOpen f))
    (S.presheaf.map (homOfLE (S.basicOpen_le f)).op).hom}
variable {X : Scheme.{u}} {x₀ : X ⟶ I.subscheme}

variable (p : ℕ) [Fact (Nat.Prime p)]
variable (s : S ⟶ Spec (.of (ULift.{u} (Int.LocalizationAtPrime p))))
variable (h_p : ∀ U : X.affineOpens, IsNilpotent (p : Γ(X, U)))

variable {h_I_quasiCoherent : I.toModule.IsQuasicoherent}

end AlgebraicGeometry.Scheme.Crystalline
