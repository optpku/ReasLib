/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.CategoryTheory.MorphismProperty.Comma
public import Mathlib.CategoryTheory.MorphismProperty.Representable
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Unramified.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Over.FormallyLifting

/-!
# Smooth, étale, and unramified transformations are formally so

A representable transformation of functors on schemes over a base that is
smooth, étale, or unramified is respectively formally smooth, formally étale,
or formally unramified.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Over

namespace FormallySmooth

end FormallySmooth

namespace FormallyEtale

end FormallyEtale

namespace FormallyUnramified

end FormallyUnramified

end AlgebraicGeometry.Scheme.Over
