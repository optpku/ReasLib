/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.FiberwiseSerre

/-!
# Fiberwise weak Serre subcategories with bounded cohomology

The shared family owner supplies the fiberwise hypotheses and global membership predicate.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open RingedSite RingedSite.Localization

universe wι u v w

variable [UnivLE.{max u v, w}]

/- Fiberwise weak Serre families determine the subcategory of modules whose restriction
to every slice belongs to the corresponding fiber subcategory. -/

