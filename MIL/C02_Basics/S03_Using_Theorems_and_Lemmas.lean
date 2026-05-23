import Mathlib.Analysis.SpecialFunctions.Log.Basic
import MIL.Common

variable (a b c d e : ℝ)
-- 打开 `Real` 命名空间后，可以直接写 `exp`、`log`。
open Real

-- 查看不等式基本定理的类型。
#check (le_refl : ∀ a : ℝ, a ≤ a)
#check (le_trans : a ≤ b → b ≤ c → a ≤ c)

section
variable (h : a ≤ b) (h' : b ≤ c)

-- 定理可以像函数一样逐步应用到参数和假设上。
#check (le_refl : ∀ a : Real, a ≤ a)
#check (le_refl a : a ≤ a)
#check (le_trans : a ≤ b → b ≤ c → a ≤ c)
#check (le_trans h : b ≤ c → a ≤ c)
#check (le_trans h h' : a ≤ c)

end

#check le_trans
lemma le_transppp {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) : a ≤ c := sorry

example (x y z : ℝ) (h₀ : x ≤ y) (h₁ : y ≤ z) : x ≤ z := by
  -- `apply le_trans` 把目标拆成两个不等式子目标。
  exact le_transppp (b := y) h₀ h₁
  -- apply le_trans
  -- · apply h₀
  -- · apply h₁

example (x y z : ℝ) (h₀ : x ≤ y) (h₁ : y ≤ z) : x ≤ z :=
  -- by是从term proof开启一个tactic proof环境
  -- exact 是从 tactic proof环境开启一个term proof
  -- refine 基本等于 exact，可以命名分支
  -- apply 基本等于 exact，会留“洞”
  -- by apply
    le_trans h₀ h₁

  -- refine le_trans (b := y) (by exact h₀) (by exact h₁)
  -- refine
  -- le_trans ( h₀) ( h₁)
  -- <;> assumption
  -- assumption
  -- exact h₀
  -- exact h₁



example (x y z : ℝ) (h₀ : x ≤ y) (h₁ : y ≤ z) : x ≤ z :=
  le_trans h₀ h₁

example (x y z : ℝ) (h₀ : x ≤ y) (h₁ : y ≤ z) : x ≤ z := by
  -- 先给出第一个前提后，只剩第二个前提要证明。
  apply le_trans h₀
  apply h₁

-- 同一个证明也可以直接写成 term。
example (x y z : ℝ) (h₀ : x ≤ y) (h₁ : y ≤ z) : x ≤ z :=
  le_trans h₀ h₁

example (x : ℝ) : x ≤ x := by
  apply le_refl

example (x : ℝ) : x ≤ x :=
  le_refl x

#check (le_refl : ∀ a, a ≤ a)
#check (le_trans : a ≤ b → b ≤ c → a ≤ c)
#check (lt_of_le_of_lt : a ≤ b → b < c → a < c)
#check (lt_of_lt_of_le : a < b → b ≤ c → a < c)
#check (lt_trans : a < b → b < c → a < c)

-- Try this.
-- 练习：把 `≤` 和 `<` 的传递性组合起来。
example (h₀ : a ≤ b) (h₁ : b < c) (h₂ : c ≤ d) (h₃ : d < e) : a < e := by
  sorry

-- 线性不等式也可以由 `linarith` 自动处理。
example (h₀ : a ≤ b) (h₁ : b < c)
  (h₂ : c ≤ d) (h₃ : d < e) :
  a < e := by
  linarith

section

-- `linarith` 可以同时使用假设中的等式和不等式。
example (h : 2 * a ≤ 3 * b) (h' : 1 ≤ a) (h'' : d = 2) : d + a ≤ 5 * b := by
  linarith

end

example (h : 1 ≤ a) (h' : b ≤ c) : 2 + a + exp b ≤ 3 * a + exp c := by
  -- 先把 `b ≤ c` 转成 `exp b ≤ exp c`，再交给 `linarith`。
  linarith [exp_le_exp.mpr h']

-- `.mp` 和 `.mpr` 分别使用 `↔` 的两个方向。
#check (exp_le_exp : exp a ≤ exp b ↔ a ≤ b)
#check (exp_lt_exp : exp a < exp b ↔ a < b)
#check (log_le_log : 0 < a → a ≤ b → log a ≤ log b)
#check (log_lt_log : 0 < a → a < b → log a < log b)
#check (add_le_add : a ≤ b → c ≤ d → a + c ≤ b + d)
#check (add_le_add_right : a ≤ b → ∀ c, c + a ≤ c + b)
#check (add_le_add_left : a ≤ b → ∀ c, a + c ≤ b + c)
#check (add_lt_add_of_le_of_lt : a ≤ b → c < d → a + c < b + d)
#check (add_lt_add_of_lt_of_le : a < b → c ≤ d → a + c < b + d)
#check (add_lt_add_right : a < b → ∀ c, c + a < c + b)
#check (add_lt_add_left : a < b → ∀ c, a + c < b + c)
#check (add_nonneg : 0 ≤ a → 0 ≤ b → 0 ≤ a + b)
#check (add_pos : 0 < a → 0 < b → 0 < a + b)
#check (add_pos_of_pos_of_nonneg : 0 < a → 0 ≤ b → 0 < a + b)
#check (exp_pos : ∀ a, 0 < exp a)
#check add_le_add_right

example (h : a ≤ b) : exp a ≤ exp b := by
  -- 用双向定理把目标改写成 `a ≤ b`。
  rw [exp_le_exp]
  exact h

example (h₀ : a ≤ b) (h₁ : c < d) : a + exp c + e < b + exp d + e := by
  -- 外层处理加同一个 `e`。
  apply add_lt_add_of_lt_of_le
  -- 内层处理 `a + exp c < b + exp d`。
  · apply add_lt_add_of_le_of_lt h₀
    apply exp_lt_exp.mpr h₁
  · apply le_refl

-- 练习：先证明 `a + d ≤ a + e`，再使用 `exp` 的单调性。
example (h₀ : d ≤ e) : c + exp (a + d) ≤ c + exp (a + e) := by sorry

example : (0 : ℝ) < 1 := by norm_num

example (h : a ≤ b) : log (1 + exp a) ≤ log (1 + exp b) := by
  -- `log_le_log` 需要左侧输入为正。
  have h₀ : 0 < 1 + exp a := by sorry
  apply log_le_log h₀
  -- 剩下要证明 `1 + exp a ≤ 1 + exp b`。
  sorry

example : 0 ≤ a ^ 2 := by
  -- apply?
  -- 平方非负是已有定理。
  exact sq_nonneg a

-- 练习：注意减去较大的数会得到较小的结果。
example (h : a ≤ b) : c - exp b ≤ c - exp a := by
  sorry

example : 2*a*b ≤ a^2 + b^2 := by
  -- 先证明平方非负给出的关键不等式。
  have h : 0 ≤ a^2 - 2*a*b + b^2
  calc
    a^2 - 2*a*b + b^2 = (a - b)^2 := by ring
    _ ≥ 0 := by apply pow_two_nonneg

  -- 再把关键不等式加到目标左边。
  calc
    2*a*b = 2*a*b + 0 := by ring
    _ ≤ 2*a*b + (a^2 - 2*a*b + b^2) := add_le_add (le_refl _) h
    _ = a^2 + b^2 := by ring

example : 2*a*b ≤ a^2 + b^2 := by
  -- 同样的关键不等式也可以交给 `linarith` 完成后续线性整理。
  have h : 0 ≤ a^2 - 2*a*b + b^2
  calc
    a^2 - 2*a*b + b^2 = (a - b)^2 := by ring
    _ ≥ 0 := by apply pow_two_nonneg
  linarith

-- 练习：绝对值不等式通常用 `abs_le` 类定理拆成两边。
example : |a*b| ≤ (a^2 + b^2)/2 := by
  sorry

#check abs_le'.mpr
