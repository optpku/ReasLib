/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import ReasLib.AlgebraicGeometry.Scheme.Gluing.DoubleAlong.BinarySequence
import StacksCheckRecall

open AlgebraicGeometry PrimeSpectrum
open AlgebraicGeometry.BinarySequenceSpectrum
open AlgebraicGeometry.BinarySequenceSpectrum.DoubleAlong
open scoped AlgebraicGeometry PrimeSpectrum

/- Example 29.51.2 (1): the ring of binary sequences. -/
@[stacks 03HY] #check (CoordinateRing : Type)

/- Example 29.51.2 (2): the binary-sequence spectrum. -/
@[stacks 03HY] #check (spectrum : Scheme)

/- Example 29.51.2 (3): the coordinate projections. -/
@[stacks 03HY] #check (projection : ℕ → CoordinateRing →+* ZMod 2)

/- Example 29.51.2 (4): binary sequences are idempotent. -/
@[stacks 03HY] #check (BooleanRing.mul_self : ∀ a : CoordinateRing, a * a = a)

/- Example 29.51.2 (5): every prime ideal is maximal. -/

/- Example 29.51.2 (6): every residue field has cardinality two. -/

/- Example 29.51.2 (7): the spectrum is compact. -/
@[stacks 03HY] #check (inferInstance : CompactSpace spectrum)

/- Example 29.51.2 (8): the spectrum is totally disconnected. -/

/- Example 29.51.2 (9): the coordinate points. -/
@[stacks 03HY] #check (projectionPoint : ℕ → PrimeSpectrum CoordinateRing)

/- Example 29.51.2 (10): coordinate points are open. -/

/- Example 29.51.2 (11): there is a closed point which is not open. -/

/- Example 29.51.2 (12): every point is generic. -/

/- Example 29.51.2 (13): the punctured open is the complement of the point. -/

/- Example 29.51.2 (14): the doubled scheme. -/

/- Example 29.51.2 (15): the fold from the doubled scheme. -/

/- Example 29.51.2 (16): the doubled points. -/

/- Example 29.51.2 (17): the two doubled copies are distinct at a non-open point. -/

/- Example 29.51.2 (18): folding either copy returns the original point. -/

/- Example 29.51.2 (19): the fold is quasi-compact. -/

/- Example 29.51.2 (20): the fold is of finite type. -/

/- Example 29.51.2 (21): the fold has finite fibers. -/

/- Example 29.51.2 (22): the fold is not quasi-separated at a non-open point. -/

/- Example 29.51.2 (23): inverse images of neighborhoods of the point are nonaffine. -/

/- Example 29.51.2 (24): no affine fiber neighborhood has finite restriction. -/

/- Example 29.51.2 (25): no affine target neighborhood has finite restriction. -/

