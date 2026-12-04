/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.FGModuleCat.Abelian
public import ReasLib.Algebra.Module.MatlisDuality.Artinian
public import ReasLib.CategoryTheory.Monoidal.RightInternalHom.Bidual

/-!
# Imports for Matlis duality on finitely generated modules

This module brings together the abelian category of finitely generated
modules, the imports for the Artinian case of Matlis duality, and the
canonical map to the bidual for a right internal Hom. The local setup uses
an injective hull of the residue field of an Artinian local ring.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory Opposite

namespace Module.Finite

variable (R E : Type u) [CommRing R] [IsLocalRing R] [IsArtinianRing R]
  [AddCommGroup E] [Module R E] [Module.Injective R E]
  (ι : IsLocalRing.ResidueField R →ₗ[R] E) (hι : ι.IsInjectiveHull)

include hι

end Module.Finite

namespace LinearMap.IsInjectiveHull

variable (R E : Type u) [CommRing R] [IsLocalRing R] [IsArtinianRing R]
  [AddCommGroup E] [Module R E] [Module.Injective R E]
  (ι : IsLocalRing.ResidueField R →ₗ[R] E) (hι : ι.IsInjectiveHull)

include hι

end LinearMap.IsInjectiveHull
