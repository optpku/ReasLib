/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
public import ReasLib.AlgebraicGeometry.Scheme.GlobalSections
public import ReasLib.AlgebraicGeometry.Scheme.OverField

/-!
# Spectra of global sections over a field

For a scheme `X` over `k`, the structure morphism induces a ring map
`k → Γ(X, 𝒪_X)`. Taking its spectrum gives the morphism to `Spec k` that
`globalSectionsSpec` uses to view the spectrum of the global section ring
as a scheme over `k`.
-/

@[expose] public section

noncomputable section

open CategoryTheory

universe u

namespace AlgebraicGeometry.SchemeOverField

/-- The spectrum of the global sections of a scheme over `k`, equipped with its canonical
structure morphism to `Spec k`. -/
noncomputable def globalSectionsSpec {k : Type u} [Field k] (X : SchemeOverField k) :
    SchemeOverField k :=
  Over.mk (Scheme.Hom.globalSectionsSpecMap X.hom)

end AlgebraicGeometry.SchemeOverField
