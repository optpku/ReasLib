/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.AffineOver
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Extension.Conditions
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Extension.Zariski
public import Mathlib.Order.Directed
public import ReasLib.AlgebraicGeometry.Scheme.Cover.AffineFamily.Refinement.BaseChange
public import ReasLib.AlgebraicGeometry.Scheme.Cover.Standard.BaseChange
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Extension.Standard.Sheaf
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Fppf
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Ph.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Ph.Sheaf
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Presentation
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Sheaf
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Smooth.Affine
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Smooth.StandardAffine
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Smooth.Big
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Syntomic.Affine
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Syntomic.StandardAffine
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Syntomic.Big
public import ReasLib.AlgebraicGeometry.Scheme.ZariskiSite.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Zariski.Small
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Zariski.Big
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Zariski.SmallToBig

/-!
# Sites of schemes

This umbrella collects the reusable site constructions on schemes. The topology-independent
affine-slice and presentation owners are exported alongside the Zariski, etale, fppf, smooth,
syntomic, and proper-hypercovering specializations.

Downstream files should continue to import a focused leaf when they use only one topology or
one functoriality layer; this module is the discoverable broad entry point for scheme sites.
-/
