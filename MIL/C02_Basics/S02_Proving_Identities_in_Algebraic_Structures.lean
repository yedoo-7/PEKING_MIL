import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Real.Basic
import MIL.Common

section
-- 在任意环 `R` 中查看常用代数定理的类型。
variable (R : Type*) [Ring R]

#check (add_assoc : ∀ a b c : R, a + b + c = a + (b + c))
#check (add_comm : ∀ a b : R, a + b = b + a)
#check (zero_add : ∀ a : R, 0 + a = a)
#check (neg_add_cancel : ∀ a : R, -a + a = 0)
#check (mul_assoc : ∀ a b c : R, a * b * c = a * (b * c))
#check (mul_one : ∀ a : R, a * 1 = a)
#check (one_mul : ∀ a : R, 1 * a = a)
#check (mul_add : ∀ a b c : R, a * (b + c) = a * b + a * c)
#check (add_mul : ∀ a b c : R, (a + b) * c = a * c + b * c)

end

section
-- 交换环中可以用 `ring` 自动证明多项式恒等式。
variable (R : Type*) [CommRing R]
variable (a b c d : R)

example : c * b * a = b * (a * c) := by ring

example : (a + b) * (a + b) = a * a + 2 * (a * b) + b * b := by ring

example : (a + b) * (a - b) = a ^ 2 - b ^ 2 := by ring

example (hyp : c = d * a + b) (hyp' : b = a * d) : c = 2 * a * d := by
  -- 先用假设改写，再交给 `ring`。
  rw [hyp, hyp']
  ring

end

namespace MyRing
variable {R : Type*} [Ring R]

-- 在自己的命名空间中重证基础定理，避免和 Mathlib 名字冲突。
theorem add_zero (a : R) : a + 0 = a := by rw [add_comm, zero_add]

theorem add_neg_cancel (a : R) : a + -a = 0 := by rw [add_comm, neg_add_cancel]

#check MyRing.add_zero
#check add_zero

end MyRing

namespace MyRing
variable {R : Type*} [Ring R]

theorem neg_add_cancel_left (a b : R) : -a + (a + b) = b := by
  -- 先重排括号，再消去 `-a + a`。
  rw [← add_assoc, neg_add_cancel, zero_add]

-- Prove these:
-- 练习：证明右侧加上相反数会消去。
theorem add_neg_cancel_right (a b : R) : a + b + -b = a := by
  sorry

-- 练习：从两边有相同左加数的等式推出中间部分相等。
theorem add_left_cancel {a b c : R} (h : a + b = a + c) : b = c := by
  sorry

-- 练习：从两边有相同右加数的等式推出剩余部分相等。
theorem add_right_cancel {a b c : R} (h : a + b = c + b) : a = c := by
  sorry

theorem mul_zero (a : R) : a * 0 = 0 := by
  -- 先证明一个可以使用加法消去律的辅助等式。
  have h : a * 0 + a * 0 = a * 0 + 0 := by
    rw [← mul_add, add_zero, add_zero]
  rw [add_left_cancel h]

-- 练习：可参考 `mul_zero`，或利用左右对称的思路。
theorem zero_mul (a : R) : 0 * a = 0 := by
  sorry

-- 练习：由 `a + b = 0` 推出 `b` 是 `a` 的相反数。
theorem neg_eq_of_add_eq_zero {a b : R} (h : a + b = 0) : -a = b := by
  sorry

theorem eq_neg_of_add_eq_zero {a b : R} (h : a + b = 0) : a = -b := by
  sorry

theorem neg_zero : (-0 : R) = 0 := by
  -- 用刚证明的定理，把目标转化为一个加法等式。
  apply neg_eq_of_add_eq_zero
  rw [add_zero]

-- 练习：负负得正。
theorem neg_neg (a : R) : - -a = a := by
  sorry

end MyRing

-- Examples.
section
variable {R : Type*} [Ring R]

-- 在一般环中，减法等于加相反数是一个定理。
example (a b : R) : a - b = a + -b :=
  sub_eq_add_neg a b

end

-- 对实数，这个等式可以直接按定义化简。
example (a b : ℝ) : a - b = a + -b :=
  rfl

example (a b : ℝ) : a - b = a + -b := by
  rfl

namespace MyRing
variable {R : Type*} [Ring R]

-- 练习：`a - a` 先改写为 `a + -a`。
theorem self_sub (a : R) : a - a = 0 := by
  sorry

theorem one_add_one_eq_two : 1 + 1 = (2 : R) := by
  -- `norm_num` 处理数值常量。
  norm_num

-- 练习：把 `2` 展开成 `1 + 1` 后使用分配律。
theorem two_mul (a : R) : 2 * a = a + a := by
  sorry

end MyRing

section
-- 加法群中只有加法、零元和相反数结构。
variable (A : Type*) [AddGroup A]

#check (add_assoc : ∀ a b c : A, a + b + c = a + (b + c))
#check (zero_add : ∀ a : A, 0 + a = a)
#check (neg_add_cancel : ∀ a : A, -a + a = 0)

end

section
-- 群中使用乘法、单位元和逆元。
variable {G : Type*} [Group G]

#check (mul_assoc : ∀ a b c : G, a * b * c = a * (b * c))
#check (one_mul : ∀ a : G, 1 * a = a)
#check (inv_mul_cancel : ∀ a : G, a⁻¹ * a = 1)

namespace MyGroup

-- 练习：右逆元可由群公理中的左逆元推出。
theorem mul_inv_cancel (a : G) : a * a⁻¹ = 1 := by
  sorry

-- 练习：右单位元可由左单位元推出。
theorem mul_one (a : G) : a * 1 = a := by
  sorry

-- 练习：乘积的逆元顺序相反。
theorem mul_inv_rev (a b : G) : (a * b)⁻¹ = b⁻¹ * a⁻¹ := by
  sorry

end MyGroup

end
