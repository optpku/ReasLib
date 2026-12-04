/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.BivariantClass.VirtualNormalBundle.NormalSheaf
public import ReasLib.AlgebraicGeometry.Scheme.Module.FiniteLocallyFree.Dual
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.TensorUnit
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.RegularImmersion

/-!
# The open factor of an immersion over a base

For an immersion `s : X ⟶ P` of schemes over `S`, `sectionCoborderOpen`
takes the open subscheme given by the coborder of the range of `s.left`.
Its inclusion into `P` is a morphism over `S` when the open subscheme is
given the structure map induced by `P ⟶ S`.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.BivariantClass.Gysin

open Scheme.Hom Scheme.Hom.VirtualNormalBundle

end AlgebraicGeometry.BivariantClass.Gysin

namespace AlgebraicGeometry.BivariantClass

open Scheme.Hom Scheme.Hom.VirtualNormalBundle

/-- The open coborder factor of a section, as a morphism over `S`. -/
noncomputable def sectionCoborderOpen
    {S : Scheme.{u}} {X P : Over S} (s : X ⟶ P) [IsImmersion s.left] :
    Over.mk (s.left.coborderRange.ι ≫ P.hom) ⟶ Over.mk P.hom :=
  overHom (s.left.coborderRange.ι ≫ P.hom) P.hom s.left.coborderRange.ι rfl

end AlgebraicGeometry.BivariantClass

namespace AlgebraicGeometry.BivariantClass.Gysin

open Scheme.Hom Scheme.Hom.VirtualNormalBundle

end AlgebraicGeometry.BivariantClass.Gysin

namespace AlgebraicGeometry.BivariantClass

open Scheme.Hom Scheme.Hom.VirtualNormalBundle Gysin

end AlgebraicGeometry.BivariantClass
