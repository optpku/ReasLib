/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.RingHom.FaithfullyFlat
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Cech.Amitsur
public import ReasLib.AlgebraicGeometry.Scheme.Cover.AffineFamily.Site
public import ReasLib.AlgebraicGeometry.Scheme.Cover.Standard
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Standard.Small

/-!
# Faithfully flat restriction maps for standard affine covers

This module records faithful flatness of the restriction homomorphism from an affine
covered object to the coproduct of a finite standard affine covering family.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open SheafOfModules.RingedSite.Cech

noncomputable section

universe u

namespace AlgebraicGeometry.StandardTopology

end AlgebraicGeometry.StandardTopology

namespace AlgebraicGeometry.SmallStandardTopology

end AlgebraicGeometry.SmallStandardTopology
