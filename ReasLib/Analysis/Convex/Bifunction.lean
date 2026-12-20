/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Changyu Zou, Chenyi Li, Guangxuan Pan, Pengfei Hao, Qiming Dai, Shu Miao, Siyuan Shao, Suwu Wu, Wanli Ma, Weiran Shi, Xinyi Guo, Xuran Sun, Yifan Bai, Yijie Wang, Yunfei Zhang, Yunxi Duan, Yuhao Jiang, Zebo Liu, Zhiyan Wang, Zichen Wang, xdedlhqhw
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Data.EReal.Operations

/-!
# Inverse bifunction

For an extended-real-valued bifunction `F`, `bifunctionInverse F` reverses the
parameter and decision arguments and negates the value. Thus the inverse evaluated
at `x` and `u` is `-F u x`.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 36.
-/

@[expose] public section

/-- The inverse of an EReal-valued bifunction, formed by reversing its arguments and
negating its value pointwise. -/
noncomputable def bifunctionInverse
    {U X : Type*} (F : U → X → EReal) : X → U → EReal :=
  fun x u => -F u x

end
