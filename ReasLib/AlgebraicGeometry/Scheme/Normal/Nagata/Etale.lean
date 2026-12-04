/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Normal.Nagata.Basic
public import Mathlib.AlgebraicGeometry.Sites.Etale
public import Mathlib.CategoryTheory.ObjectProperty.SiteLocal

/-!
# Japanese and Nagata schemes and the étale site

This module re-exports the definitions of Japanese, universally Japanese,
and Nagata schemes in terms of rings of sections on affine opens. It
also brings in the étale site and the framework for expressing locality
of scheme properties with respect to its covers.
-/

@[expose] public section

universe u

open CategoryTheory

namespace AlgebraicGeometry.Scheme.Nagata

end AlgebraicGeometry.Scheme.Nagata
