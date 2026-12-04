/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Crystalline.Diagonal
public import ReasLib.AlgebraicGeometry.Crystalline.Differentials.Affine
public import ReasLib.AlgebraicGeometry.Scheme.IdealSubobject.Quasicoherent
public import ReasLib.AlgebraicGeometry.RingedSpace.IdealSubobject.Kernel

/-!
# Diagonal and affine differential imports for the crystalline site

This module combines the crystalline diagonal and affine differential
imports with scheme-theoretic ideal sheaves and kernels on ringed spaces.
The ideal-sheaf imports provide quasi-coherence and the kernel construction
for maps of structure sheaves, the data used in a conormal description of
differentials along a diagonal.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open AlgebraicGeometry.Scheme.Crystalline
open CrystallineModuleSheaf DividedPowers DividedPowerScheme.RelativeDifferentials
open KaehlerDifferential.DeRham
open SheafOfModules.RingedSite
open scoped AlgebraicGeometry RelativeDerivation

@[expose] public section

universe u

variable {S : Scheme.{u}} {I : S.IdealSheafData}
variable {γ : ∀ V : S.affineOpens, DividedPowers (I.ideal V)}
variable {h_compatible :
    ∀ (V : S.affineOpens) (f : Γ(S, V)),
      (γ V).IsDPMorphism (γ (S.affineBasicOpen f))
        (S.presheaf.map (homOfLE (S.basicOpen_le f)).op).hom}
variable {X : Scheme.{u}} {x₀ : X ⟶ I.subscheme}

namespace AlgebraicGeometry.Scheme.Crystalline.Diagonal

-- Export this private proof dependency for use in exposed data definitions.

-- Export this private proof dependency for use in exposed data definitions.

-- Export this private proof dependency for use in exposed data definitions.

-- Private proof lemmas supply only erased laws in this exposed data definition.

-- Export this private proof dependency for use in exposed data definitions.

-- Export this private proof dependency for use in exposed data definitions.

-- Export this private proof dependency for use in exposed data definitions.

-- Export this private proof dependency for use in exposed data definitions.

-- Private proof lemmas supply only erased laws in this exposed data definition.

end AlgebraicGeometry.Scheme.Crystalline.Diagonal

open AlgebraicGeometry.Scheme.Crystalline.Diagonal

