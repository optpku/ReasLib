/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Cohomology.InverseSystem.Adic
import StacksCheckRecall

@[expose] public section

/- Lemma 20.36.2 uses the reusable principal-torsion presentation of a sequential inverse
system.  The cohomology theorem keeps the source indexing: projection to stage `c` has kernel
`(f)^c H^p`; the generic topology bridge records this explicitly as adic projection kernels. -/

#check @CategoryTheory.SequentialInverseSystem.PrincipalTorsion.Presentation
#check @CategoryTheory.SequentialInverseSystem.PrincipalTorsion.row
#check @CategoryTheory.SequentialInverseSystem.PrincipalTorsion.IsPresented

#check @CategoryTheory.SequentialInverseSystem.HasAdicKernels

/- The final topology comparison is reusable for any module-valued sequential inverse system
with the same one-based projection-kernel computation. -/

