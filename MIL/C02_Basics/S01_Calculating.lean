import MIL.Common
import Mathlib.Data.Real.Basic
-- An example.
-- 目标是把左边的乘法顺序和括号改成右边的形式。

variable (a b c : ℝ)
#check mul_comm a b
#check mul_assoc b a c
example : a * b * c = b * (a * c) := by
  -- tactic proof
  -- 交换 `a * b` 为 `b * a`。
  rw [mul_comm a b]
  -- 调整括号：`(b * a) * c = b * (a * c)`。
  -- #check mul_assoc b a c
  rw [mul_assoc b a c]

example : a * b * c = b * (a * c) :=
  -- term proof
    (mul_comm a b) ▸ (mul_assoc b a c) ▸ rfl

-- 这是上面 tactic 证明对应的 proof term，通常不需要手写。
example : (a b c : ℝ) → a * b * c = b * (a * c) :=
    fun a b c ↦ Eq.mpr (id (congrArg (fun _a ↦ _a * c = b * (a * c)) (mul_comm a b)))
    (Eq.mpr (id (congrArg (fun _a ↦ _a = b * (a * c)) (mul_assoc b a c))) (Eq.refl (b * (a * c))))

-- 等号命题 `1 = 1` 本质上是 `Eq 1 1`。
#check (1 = 1)

#check (Eq 1 1)

-- `rfl` 是等式反身性的证明。
#check (rfl : Eq 1 1)

-- 等式的递归/替换原则，是 `rw` 背后的核心。
#check Eq.rec
#check Nat.rec
#check Eq.subst
#check (Eq.refl 1 : Eq 1 1)
-- #check (⟨1⟩ : Eq 1 1)
-- Try these.
-- 练习：只用交换律和结合律调整乘法顺序。
example (a b c : ℝ) : c * b * a = b * (a * c) := by
  sorry

-- 练习：注意左边括号已经是 `a * (b * c)`。
example (a b c : ℝ) : a * (b * c) = b * (a * c) := by
  sorry

-- An example.
example (a b c : ℝ) : a * b * c = b * c * a := by
  -- 先把左边改成 `a * (b * c)`。
  rw [mul_assoc]
  -- 再交换最外层的两个因子。
  rw [mul_comm]

/- Try doing the first of these without providing any arguments at all,
   and the second with only one argument. -/
-- Lean 常常可以从目标中推断 `mul_assoc`、`mul_comm` 的参数。
example (a b c : ℝ) : a * (b * c) = b * (c * a) := by
  sorry

example (a b c : ℝ) : a * (b * c) = b * (a * c) := by
  sorry

-- Using facts from the local context.
-- 局部假设也可以作为 `rw` 的改写规则。
example (a b c d e f : ℝ) (h : a * b = c * d) (h' : e = f) : a * (b * e) = c * (d * f) := by
  -- 先把 `e` 改写成 `f`。
  rw [h']
  -- 反向使用结合律，制造出可用 `h` 改写的 `a * b`。
  -- a * b * f = a * (b * f)
  rw [← mul_assoc a b f]
  rw [h]
  rw [mul_assoc]

example (a b c d e f : ℝ) (h : b * c = e * f) : a * b * c * d = a * e * f * d := by
  sorry

-- 练习：先用假设改写，再用环计算整理。
example (a b c d : ℝ) (hyp : c = b * a - d) (hyp' : d = a * b) : c = 0 := by
  sorry

-- 多个 `rw` 可以写在一个列表里。
example (a b c d e f : ℝ) (h : a * b = c * d) (h' : e = f) : a * (b * e) = c * (d * f) := by
  rw [h', ← mul_assoc, h, mul_assoc]

section

-- `variable` 声明会在本 section 中自动加入变量。
variable (a b c d e f : ℝ)

example (h : a * b = c * d) (h' : e = f) : a * (b * e) = c * (d * f) := by
  rw [h', ← mul_assoc, h, mul_assoc]

end

section
variable (a b c : ℝ)

-- 用 `#check` 查看表达式和定理的类型。
#check a
#check a + b
#check (a : ℝ)
#check mul_comm a b
#check (mul_comm a b : a * b = b * a)
#check mul_assoc c a b
#check mul_comm a
#check mul_comm

end

section
variable (a b : ℝ)

-- 手动使用分配律、结合律、交换律证明平方展开。
example : (a + b) * (a + b) = a * a + 2 * (a * b) + b * b := by
  rw [mul_add, add_mul, add_mul]
  rw [← add_assoc, add_assoc (a * a)]
  rw [mul_comm b a, ← two_mul]

-- `calc` 把同一个证明写成等式链，更接近纸笔证明。
/-
LHS = ...
    = ..
    = ...
    = RHS
-/
example : (a + b) * (a + b) = a * a + 2 * (a * b) + b * b :=
  -- HMul.hMul (a + b) (a + b)
  calc
    _ = a * a + b * a + (a * b + b * b) := by
      rw [mul_add, add_mul, add_mul]
    _ = a * a + (b * a + a * b) + b * b := by
      rw [← add_assoc, add_assoc (a * a)]
    _ = a * a + 2 * (a * b) + b * b := by
      rw [mul_comm b a, ← two_mul]

example : (a + b) * (a + b) = a * a + 2 * (a * b) + b * b :=
  calc
    (a + b) * (a + b) = a * a + b * a + (a * b + b * b) := by
      sorry
    _ = a * a + (b * a + a * b) + b * b := by
      sorry
    _ = a * a + 2 * (a * b) + b * b := by
      sorry

end

-- Try these. For the second, use the theorems listed underneath.
section
variable (a b c d : ℝ)

-- 练习：展开两个二项式的乘积。
example : (a + b) * (c + d) = a * c + a * d + b * c + b * d := by
  sorry

-- 练习：可以使用下面列出的定理展开减法和平方。
example (a b : ℝ) : (a + b) * (a - b) = a ^ 2 - b ^ 2 := by
  sorry

#check pow_two a
#check mul_sub a b c
#check add_mul a b c
#check add_sub a b c
#check sub_sub a b c
#check add_zero a

end

-- Examples.

section
variable (a b c d : ℝ)

-- `rw ... at hyp` 表示在假设 `hyp` 中改写，而不是在目标中改写。
example (a b c d : ℝ)
  (hyp : c = d * a + b)
  (hyp' : b = a * d) : c = 2 * a * d := by
  rw [hyp'] at hyp
  rw [mul_comm d a] at hyp
  rw [← two_mul (a * d)] at hyp
  rw [← mul_assoc 2 a d] at hyp
  -- assumption
  -- 开启一个term proof
  exact hyp

-- 对交换环中的多项式恒等式，`ring` 通常可以直接完成。
example : c * b * a = b * (a * c) := by
  ring

example : (a + b) * (a + b) = a * a + 2 * (a * b) + b * b := by
  ring

example : (a + b) * (a - b) = a ^ 2 - b ^ 2 := by
  ring

example (hyp : c = d * a + b) (hyp' : b = a * d) : c = 2 * a * d := by
  rw [hyp, hyp']
  ring

end

example (a b c : ℕ) (h : a + b = c) : (a + b) * (a + b) = a * c + b * c := by
  -- 只改写第二个出现的 `a + b`。
  -- rw [h]
  nth_rw 2 [h]
  rw [add_mul]
  -- grind
