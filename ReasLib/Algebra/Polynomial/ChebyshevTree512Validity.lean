/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Algebra.Polynomial.ChebyshevTree512
import ReasLib.Algebra.Polynomial.ChebyshevTree512Recurrence255To270
import ReasLib.Algebra.Polynomial.ChebyshevTree512Recurrence271To286
import ReasLib.Algebra.Polynomial.ChebyshevTree512Recurrence287To302
import ReasLib.Algebra.Polynomial.ChebyshevTree512Recurrence303To318
import ReasLib.Algebra.Polynomial.ChebyshevTree512Recurrence319To334
import ReasLib.Algebra.Polynomial.ChebyshevTree512Recurrence335To350
import ReasLib.Algebra.Polynomial.ChebyshevTree512Recurrence351To366
import ReasLib.Algebra.Polynomial.ChebyshevTree512Recurrence367To382
import ReasLib.Algebra.Polynomial.ChebyshevTree512Recurrence383To398
import ReasLib.Algebra.Polynomial.ChebyshevTree512Recurrence399To414
import ReasLib.Algebra.Polynomial.ChebyshevTree512Recurrence415To430
import ReasLib.Algebra.Polynomial.ChebyshevTree512Recurrence431To446
import ReasLib.Algebra.Polynomial.ChebyshevTree512Recurrence447To462
import ReasLib.Algebra.Polynomial.ChebyshevTree512Recurrence463To478
import ReasLib.Algebra.Polynomial.ChebyshevTree512Recurrence479To494
import ReasLib.Algebra.Polynomial.ChebyshevTree512Recurrence495To510

/-!
# Validity of the first-kind Chebyshev lookup through degree 512

`Polynomial.Chebyshev.tree512_cache_valid` uses the degree-256 cache for the
initial rows and combines the finite recurrence checks for starting degrees
255 through 510. Together these verify the seeds `[1]` and `[0, 1]` and the
coefficient form of `T_(n+2) = 2 * X * T_(n+1) - T_n` through degree 512.

`Polynomial.Chebyshev.tree512_eval` identifies real Horner evaluation of each
stored coefficient list cast to rationals with evaluation of the corresponding
first-kind Chebyshev polynomial.
-/

public section

namespace Polynomial.Chebyshev

open ADMM.UnitCircle.LowerCertificate (ChebyshevCacheValid chebyshevCache_sound)
open ADMM.UnitCircle.LowerCertificate.FirstKind512 (tree tree_get_initial)

set_option maxRecDepth 8192 in
set_option linter.style.longLine false in
/-- The stored first-kind Chebyshev coefficient lists start with `[1]` and `[0, 1]`
and satisfy the zero-padded coefficient recurrence through degree 512. -/
theorem tree512_cache_valid : ChebyshevCacheValid tree.get 512 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [tree_get_initial (by decide)]
    exact tree_cache_valid.1
  · rw [tree_get_initial (by decide)]
    exact tree_cache_valid.2.1
  · intro i
    by_cases hInitial : i.val < 255
    · rw [tree_get_initial (by omega), tree_get_initial (by omega),
        tree_get_initial (by omega)]
      exact tree_cache_valid.2.2 ⟨i.val, hInitial⟩
    · by_cases h0 : i.val < 271
      · have he :=
          _root_.Polynomial.Chebyshev.tree512_recurrence_255_to_270 ⟨i.val - 255, by omega⟩
        simpa only [Nat.sub_add_cancel (show 255 ≤ i.val by omega)] using he
      · by_cases h1 : i.val < 287
        · have he := _root_.Polynomial.Chebyshev.tree512_recurrence_271_to_286 ⟨i.val - 271, by omega⟩
          simpa only [Nat.sub_add_cancel (show 271 ≤ i.val by omega)] using he
        · by_cases h2 : i.val < 303
          · have he := _root_.Polynomial.Chebyshev.tree512_recurrence_287_to_302 ⟨i.val - 287, by omega⟩
            simpa only [Nat.sub_add_cancel (show 287 ≤ i.val by omega)] using he
          · by_cases h3 : i.val < 319
            · have he := _root_.Polynomial.Chebyshev.tree512_recurrence_303_to_318 ⟨i.val - 303, by omega⟩
              simpa only [Nat.sub_add_cancel (show 303 ≤ i.val by omega)] using he
            · by_cases h4 : i.val < 335
              · have he := _root_.Polynomial.Chebyshev.tree512_recurrence_319_to_334 ⟨i.val - 319, by omega⟩
                simpa only [Nat.sub_add_cancel (show 319 ≤ i.val by omega)] using he
              · by_cases h5 : i.val < 351
                · have he :=
                    _root_.Polynomial.Chebyshev.tree512_recurrence_335_to_350 ⟨i.val - 335, by omega⟩
                  simpa only [Nat.sub_add_cancel (show 335 ≤ i.val by omega)] using he
                · by_cases h6 : i.val < 367
                  · have he :=
                      _root_.Polynomial.Chebyshev.tree512_recurrence_351_to_366 ⟨i.val - 351, by omega⟩
                    simpa only [Nat.sub_add_cancel (show 351 ≤ i.val by omega)] using he
                  · by_cases h7 : i.val < 383
                    · have he :=
                        _root_.Polynomial.Chebyshev.tree512_recurrence_367_to_382 ⟨i.val - 367, by omega⟩
                      simpa only [Nat.sub_add_cancel (show 367 ≤ i.val by omega)] using he
                    · by_cases h8 : i.val < 399
                      · have he :=
                          _root_.Polynomial.Chebyshev.tree512_recurrence_383_to_398 ⟨i.val - 383, by omega⟩
                        simpa only [Nat.sub_add_cancel (show 383 ≤ i.val by omega)] using he
                      · by_cases h9 : i.val < 415
                        · have he :=
                            _root_.Polynomial.Chebyshev.tree512_recurrence_399_to_414 ⟨i.val - 399, by omega⟩
                          simpa only [Nat.sub_add_cancel (show 399 ≤ i.val by omega)] using he
                        · by_cases h10 : i.val < 431
                          · have he :=
                              _root_.Polynomial.Chebyshev.tree512_recurrence_415_to_430 ⟨i.val - 415, by omega⟩
                            simpa only [Nat.sub_add_cancel (show 415 ≤ i.val by omega)] using he
                          · by_cases h11 : i.val < 447
                            · have he :=
                                _root_.Polynomial.Chebyshev.tree512_recurrence_431_to_446 ⟨i.val - 431, by omega⟩
                              simpa only [Nat.sub_add_cancel (show 431 ≤ i.val by omega)] using he
                            · by_cases h12 : i.val < 463
                              · have he :=
                                  _root_.Polynomial.Chebyshev.tree512_recurrence_447_to_462 ⟨i.val - 447, by omega⟩
                                simpa only [Nat.sub_add_cancel (show 447 ≤ i.val by omega)] using he
                              · by_cases h13 : i.val < 479
                                · have he :=
                                    _root_.Polynomial.Chebyshev.tree512_recurrence_463_to_478
                                      ⟨i.val - 463, by omega⟩
                                  simpa only [Nat.sub_add_cancel (show 463 ≤ i.val by omega)] using he
                                · by_cases h14 : i.val < 495
                                  · have he :=
                                    _root_.Polynomial.Chebyshev.tree512_recurrence_479_to_494
                                      ⟨i.val - 479, by omega⟩
                                    simpa only [Nat.sub_add_cancel (show 479 ≤ i.val by omega)] using he
                                  · have he :=
                                      _root_.Polynomial.Chebyshev.tree512_recurrence_495_to_510
                                        ⟨i.val - 495, by omega⟩
                                    simpa only [Nat.sub_add_cancel (show 495 ≤ i.val by omega)] using he

/-- At each natural degree `m ≤ 512` and real input `x`, Horner evaluation of the
rational cast of the stored integer coefficients agrees with evaluation of the
first-kind Chebyshev polynomial. -/
theorem tree512_eval {m : ℕ} (hm : m ≤ 512) (x : ℝ) :
    Polynomial.Rat.evaluate (Polynomial.Int.toRational (tree.get m)) x =
      (Polynomial.Chebyshev.T ℝ (m : ℤ)).eval x :=
  chebyshevCache_sound tree512_cache_valid hm x

end Polynomial.Chebyshev
