/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Sites.BigZariski
public import Mathlib.CategoryTheory.Sites.Coherent.RegularSheaves
public import Mathlib.CategoryTheory.Sites.EqualizerSheafCondition
public import Mathlib.CategoryTheory.Sites.InducedTopology
public import ReasLib.AlgebraicGeometry.Scheme.Cover.H.Refinement
public import ReasLib.AlgebraicGeometry.Scheme.Sites.H.ChosenPresentation.Affine

/-!
# Sheaf criteria on a chosen big h site

This module records the restricted Zariski topology and the proper-surjective
equalizer conditions used to recognize type-valued sheaves on a chosen big h
site.
-/

@[expose] public section

open CategoryTheory

universe u v w

namespace AlgebraicGeometry.ChosenBigHSite

namespace Equalizer

end Equalizer

namespace Sheaf

end Sheaf

end AlgebraicGeometry.ChosenBigHSite
