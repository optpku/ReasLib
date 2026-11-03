/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Flat.Locus.WeaklyAssociated
public import ReasLib.AlgebraicGeometry.Scheme.Module.WeaklyAssociatedPoints.Affine
public import ReasLib.AlgebraicGeometry.Scheme.Module.FiniteLocallyFree.Affine
public import ReasLib.AlgebraicGeometry.Scheme.Module.Tilde.BasicOpen
public import ReasLib.RingTheory.Flat.Locus

/-!
# Flat loci for finite modules over affine schemes

For a finite module over a finitely presented algebra, finiteness of the weakly associated
primes of the base ring makes the relative flatness locus open. On each principal open in this
locus, the localized module is finitely presented over the localized target and flat over the
original base.
-/

@[expose] public section

universe u v w

namespace Module.FlatLocus

end Module.FlatLocus
