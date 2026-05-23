import MIL.Common
import Mathlib.Data.Real.Basic

namespace C02S04

section
variable (a b c d : ℝ)

-- `min` 的基本性质：它小于等于左右两边。
#check (min_le_left a b : min a b ≤ a)
#check (min_le_right a b : min a b ≤ b)
-- 要证明某个数小于等于 `min a b`，需要分别证明它小于等于 `a` 和 `b`。
#check (le_min : c ≤ a → c ≤ b → c ≤ min a b)

example : min a b = min b a := by
  -- 用反对称性，把等式拆成两个不等式。
  apply le_antisymm
  · show min a b ≤ min b a
    apply le_min
    · apply min_le_right
    apply min_le_left
  · show min b a ≤ min a b
    apply le_min
    · apply min_le_right
    apply min_le_left

example : min a b = min b a := by
  -- 先证明一个可重复使用的单方向结论。
  have h : ∀ x y : ℝ, min x y ≤ min y x := by
    intro x y
    apply le_min
    apply min_le_right
    apply min_le_left
  apply le_antisymm
  apply h
  apply h

example : min a b = min b a := by
  apply le_antisymm
  -- 两个方向结构相同，可以用 `repeat` 缩短。
  repeat
    apply le_min
    apply min_le_right
    apply min_le_left

-- 练习：`max` 的交换律可仿照 `min`，但方向相反。
example : max a b = max b a := by
  sorry
-- 练习：证明 `min` 的结合律。
example : min (min a b) c = min a (min b c) := by
  sorry
-- 辅助结论：加同一个数后仍保持 `min` 的下界关系。
theorem aux : min a b + c ≤ min (a + c) (b + c) := by
  sorry
-- 练习：证明两个方向的不等式后用反对称性。
example : min a b + c = min (a + c) (b + c) := by
  sorry
-- 三角不等式。
#check (abs_add_le : ∀ a b : ℝ, |a + b| ≤ |a| + |b|)

-- 练习：绝对值不等式通常先改写，再使用三角不等式。
example : |a| - |b| ≤ |a - b| :=
  sorry
end

section
variable (w x y z : ℕ)

-- 整除关系具有传递性。
example (h₀ : x ∣ y) (h₁ : y ∣ z) : x ∣ z :=
  dvd_trans h₀ h₁

example : x ∣ y * x * z := by
  -- 目标中含有因子 `x`。
  apply dvd_mul_of_dvd_left
  apply dvd_mul_left

example : x ∣ x ^ 2 := by
  -- `x ^ 2` 本质上是 `x * x`。
  apply dvd_mul_left

-- 练习：把每一项都看成 `x` 的倍数。
example (h : x ∣ w) : x ∣ y * (x * z) + x ^ 2 + w ^ 2 := by
  sorry
end

section
variable (m n : ℕ)

-- `gcd` 和 `lcm` 与 `0` 的基本关系。
#check (Nat.gcd_zero_right n : Nat.gcd n 0 = n)
#check (Nat.gcd_zero_left n : Nat.gcd 0 n = n)
#check (Nat.lcm_zero_right n : Nat.lcm n 0 = 0)
#check (Nat.lcm_zero_left n : Nat.lcm 0 n = 0)

-- 练习：证明自然数最大公因数的交换律。
example : Nat.gcd m n = Nat.gcd n m := by
  sorry
end

