/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Gorenstein.Ring
public import ReasLib.RingTheory.GlobalDimension.Injective
public import ReasLib.RingTheory.GlobalDimension.RegularLocal

/-!
# Gorenstein rings, regular local rings, and global dimension

This module re-exports the Gorenstein condition at prime localizations,
the theory of regular local rings and global dimension, and the injective
dimension theory associated with global dimension bounds. The imports also
provide the finiteness of the residue field's projective dimension over a
Noetherian local ring of finite global dimension.
-/

@[expose] public section

universe u

