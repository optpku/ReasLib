/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.CategoryTheory.Functor.OfSequence
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
public import Mathlib.CategoryTheory.Limits.Types.Colimits
public import Mathlib.CategoryTheory.Sites.LeftExact
public import Mathlib.CategoryTheory.Yoneda
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.AlgebraicGeometry.Noetherian
public import ReasLib.RingTheory.Topology.WeaklyAdmissible
public import ReasLib.RingTheory.Topology.Adic.Weakly
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.CategoryTheory.MorphismProperty.Representable
public import Mathlib.CategoryTheory.Sites.Over
public import ReasLib.AlgebraicGeometry.Scheme.Cover.StandardFppf
public import ReasLib.AlgebraicGeometry.Scheme.Sites.ChosenPresentation
public import ReasLib.CategoryTheory.Sites.SheafifiedRepresentable
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Thickening
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Fppf.Full

/-!
# The p-adic formal spectrum

The formal spectrum of the p-adic integers is the fppf sheafification of the
colimit of the affine schemes `Spec (ZMod (p ^ (n + 1)))`.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

noncomputable section

namespace AlgebraicGeometry.AffineFormalAlgebraicSpace

/-- The base scheme `Spec ℤ` of the p-adic thickening system. -/
abbrev padicBase := Spec (CommRingCat.of ℤ)

/-- The affine scheme `Spec (ZMod (p ^ (n + 1)))` as an object over `Spec ℤ`. -/
def padicOver (p : ℕ) [Fact p.Prime] (n : ℕ) : Over padicBase :=
  Over.mk (Spec.map (CommRingCat.ofHom (Int.castRingHom (ZMod (p ^ (n + 1))))))

end AlgebraicGeometry.AffineFormalAlgebraicSpace
