/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.GlobalSections.KernelIdeal
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Kernel ideals on locally ringed-space global sections

This is the locally ringed-space view of the ringed-space owner.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Opposite

noncomputable section

universe u

namespace AlgebraicGeometry.LocallyRingedSpace.Hom

/-- The global-sections kernel ideal of a morphism of locally ringed spaces to `Spec R`. -/
@[stacks 01IH "global-sections kernel ideal"]
noncomputable abbrev globalSectionsKernelIdeal
    {R : Type u} [CommRing R] {Z : LocallyRingedSpace.{u}}
    (i : Z ⟶ (Spec (CommRingCat.of R)).toLocallyRingedSpace) : Ideal R :=
  RingedSpace.Hom.globalSectionsKernelIdeal i.toShHom

end AlgebraicGeometry.LocallyRingedSpace.Hom
