/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.GeometricPoint
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.LocalRing
public import ReasLib.RingTheory.Henselian.Henselization
public import ReasLib.RingTheory.Henselian.StrictHenselization
public import Mathlib.AlgebraicGeometry.Spec

/-!
# Henselization and strict henselization of schemes

The henselization at a point is the spectrum of a chosen henselization of its Zariski local
ring. At a geometric point, this module takes the spectrum of an intrinsic strict
henselization of the local ring at its image. The geometric point supplies the underlying
point, and the construction requires no choice of a compatible embedding of residue fields.

The canonical map from the strict henselization to the original scheme factors through the
spectrum of the Zariski local ring.
-/

open CategoryTheory AlgebraicGeometry

universe u v

@[expose] public section

noncomputable section

namespace AlgebraicGeometry.Scheme

/-- The spectrum of an arbitrary intrinsic strict henselization of the Zariski local ring
at the image of a geometric point. No compatible residue-field embedding is specified. -/
def strictHenselizationScheme (S : Scheme.{u}) (s : GeometricPoint S) (Rsh : Type v)
    [CommRing Rsh] [Algebra (S.presheaf.stalk s.image) Rsh]
    [IsStrictHenselizationOf (S.presheaf.stalk s.image) Rsh] : Scheme.{v} :=
  Spec (CommRingCat.of Rsh)

/-- The henselization scheme of a point is the spectrum of a chosen henselization
of the Zariski local ring at that point. -/
def henselizationScheme (S : Scheme.{u}) (x : S) (Rh : Type v)
    [CommRing Rh] [Algebra (S.presheaf.stalk x) Rh]
    [IsHenselizationOf (S.presheaf.stalk x) Rh] : Scheme.{v} :=
  Spec (CommRingCat.of Rh)

/-- The canonical morphism from the strict henselization scheme at `sbar` to `S`. -/
noncomputable def strictHenselizationMap (S : Scheme.{u}) (sbar : Scheme.GeometricPoint S)
    (Rsh : Type u) [CommRing Rsh] [Algebra (S.presheaf.stalk sbar.image) Rsh]
    [IsStrictHenselizationOf (S.presheaf.stalk sbar.image) Rsh] :
    strictHenselizationScheme S sbar Rsh ⟶ S :=
  Spec.map (CommRingCat.ofHom (algebraMap (S.presheaf.stalk sbar.image) Rsh)) ≫
    S.fromSpecStalk sbar.image

end AlgebraicGeometry.Scheme
