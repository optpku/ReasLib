/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Derived.Perfect
import StacksCheckRecall

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme

universe u

noncomputable section

namespace AlgebraicGeometry.SchemeOverField

variable {k : Type u} [Field k]

section RingCoefficients

variable {Λ : Type u} [Ring Λ] [Finite Λ]
variable [∀ Y : Scheme.{u}, HasSheafify Y.smallEtaleTopology (ModuleCat.{u} Λ)]
variable [∀ (Y : Scheme.{u}) (U : Y.Etale),
    HasWeakSheafify (Y.smallEtaleTopology.over U) (ModuleCat.{u} Λ)]
variable [∀ Y : Scheme.{u},
    HasDerivedCategory (Sheaf Y.smallEtaleTopology (ModuleCat.{u} Λ))]
variable [∀ (Y Z : Scheme.{u}) (f : Y ⟶ Z) (P : Z.Etaleᵒᵖ ⥤ ModuleCat.{u} Λ),
    (smallEtalePullback f).op.HasLeftKanExtension P]

/- Proposition 64.13.1. Let X be a projective curve over a field k, Λ a finite
ring, and K ∈ D_ctf(X, Λ). Then RΓ(X_k̄, K) ∈ D_perf(Λ).

The constructible Tor-finite category is represented by bounded constructible
complexes with projective geometric stalks. Geometric derived sections are taken
after inverse image along X_k̄ → X. Coefficients may be noncommutative. -/

end RingCoefficients

section CommutativeCoefficients

variable {Λ : Type u} [CommRing Λ] [Finite Λ]
variable [∀ Y : Scheme.{u}, HasSheafify Y.smallEtaleTopology (ModuleCat.{u} Λ)]
variable [∀ (Y : Scheme.{u}) (U : Y.Etale),
    HasWeakSheafify (Y.smallEtaleTopology.over U) (ModuleCat.{u} Λ)]
variable [∀ Y : Scheme.{u},
    HasDerivedCategory (Sheaf Y.smallEtaleTopology (ModuleCat.{u} Λ))]
variable [∀ (Y Z : Scheme.{u}) (f : Y ⟶ Z) (P : Z.Etaleᵒᵖ ⥤ ModuleCat.{u} Λ),
    (smallEtalePullback f).op.HasLeftKanExtension P]

end CommutativeCoefficients

end AlgebraicGeometry.SchemeOverField
