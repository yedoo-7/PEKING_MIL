import MIL.Common
import Mathlib.Data.Real.Basic

namespace C03S05

section

variable {x y : ℝ}

#check Or
-- 证明析取 `P ∨ Q`，如果能证明左边，用 `left`。
example (h : y > x ^ 2) : y > 0 ∨ y < -1 := by
  left
  linarith [pow_two_nonneg x]

example (h : y > x ^ 2) : y > 0 ∨ y < -1 :=
  Or.inl (by linarith [pow_two_nonneg x])

-- 如果能证明右边，用 `right`。
example (h : -y > x ^ 2 + 1) : y > 0 ∨ y < -1 := by
  right
  linarith [pow_two_nonneg x]

-- term 写法中，`Or.inl h` 构造左侧析取。
example (h : y > 0) : y > 0 ∨ y < -1 :=
  Or.inl h

-- `Or.inr h` 构造右侧析取。
example (h : y < -1) : y > 0 ∨ y < -1 :=
  Or.inr h
example : x < |y| → x < y ∨ x < -y := by
  have := le_or_gt 0 y
  match this with
  | Or.inl h =>
    rw [abs_of_nonneg h]
    intro h; left; exact h
  | Or.inr h =>
    rw [abs_of_neg h]
    intro h; right; exact h


example : x < |y| → x < y ∨ x < -y := by
  -- `le_or_gt 0 y` 给出 `0 ≤ y ∨ 0 > y`。
  match le_or_gt 0 y with
  | Or.inl h => ?_
  | Or.inr h => ?_
  · rw [abs_of_nonneg h]
    intro h; left; exact h
  · rw [abs_of_neg h]
    intro h; right; exact h

  -- rcases le_or_gt 0 y with h | h
-- 使用析取假设时，要对两种情况分别证明目标。
example : x < |y| → x < y ∨ x < -y := by
  -- `le_or_gt 0 y` 给出 `0 ≤ y ∨ 0 > y`。
  rcases le_or_gt 0 y with h | h
  · rw [abs_of_nonneg h]
    intro h; left; exact h
  · rw [abs_of_neg h]
    intro h; right; exact h

-- `cases` 也可以对析取做分类讨论，分支名是 `inl` 和 `inr`。
example : x < |y| → x < y ∨ x < -y := by
  cases le_or_gt 0 y
  case inl h =>
    rw [abs_of_nonneg h]
    intro h; left; exact h
  case inr h =>
    rw [abs_of_neg h]
    intro h; right; exact h

-- `next` 是匿名分支写法。
example : x < |y| → x < y ∨ x < -y := by
  cases le_or_gt 0 y
  next h =>
    rw [abs_of_nonneg h]
    intro h; left; exact h
  next h =>
    rw [abs_of_neg h]
    intro h; right; exact h

-- 析取也可以用 `match` 按构造子 `Or.inl` / `Or.inr` 匹配。
example : x < |y| → x < y ∨ x < -y := by
  match le_or_gt 0 y with
    | Or.inl h =>
      rw [abs_of_nonneg h]
      intro h; left; exact h
    | Or.inr h =>
      rw [abs_of_neg h]
      intro h; right; exact h

namespace MyAbs

-- 下面几个定理是绝对值基本性质，用于把绝对值不等式转成合取/析取。
theorem le_abs_self (x : ℝ) : x ≤ |x| := by
  sorry

theorem neg_le_abs_self (x : ℝ) : -x ≤ |x| := by
  sorry

theorem abs_add_le (x y : ℝ) : |x + y| ≤ |x| + |y| := by
  sorry

-- `x < |y|` 等价于 `x < y ∨ x < -y`，结论是析取。
theorem lt_abs : x < |y| ↔ x < y ∨ x < -y := by
  sorry

-- `|x| < y` 等价于双边不等式，结论是合取。
theorem abs_lt : |x| < y ↔ -y < x ∧ x < y := by
  sorry

end MyAbs

end

-- 实数三歧性：`x < 0`、`x = 0`、`x > 0` 三者之一成立；排除等号后剩下两边析取。
example {x : ℝ} (h : x ≠ 0) : x < 0 ∨ x > 0 := by
  rcases lt_trichotomy x 0 with xlt | xeq | xgt
  · left
    exact xlt
  · contradiction
  · right; exact xgt

-- 析取与存在混合：`m ∣ n ∨ m ∣ k` 拆开后分别处理。
example {m n k : ℕ} (h : m ∣ n ∨ m ∣ k) : m ∣ n * k := by
  rcases h with ⟨a, rfl⟩ | ⟨b, rfl⟩
  · rw [mul_assoc]
    apply dvd_mul_right
  · rw [mul_comm, mul_assoc]
    apply dvd_mul_right

-- 存在量词里带析取时，通常先拆存在，再按析取分支证明。
example {z : ℝ} (h : ∃ x y, z = x ^ 2 + y ^ 2 ∨ z = x ^ 2 + y ^ 2 + 1) : z ≥ 0 := by
  sorry

-- 实数中 `x^2 = 1` 推出 `x = 1 ∨ x = -1`。
example {x : ℝ} (h : x ^ 2 = 1) : x = 1 ∨ x = -1 := by
  sorry

-- 平方相等推出两个数相等或互为相反数。
example {x y : ℝ} (h : x ^ 2 = y ^ 2) : x = y ∨ x = -y := by
  sorry

section
variable {R : Type*} [CommRing R] [IsDomain R]
variable (x y : R)

-- 同样的平方等式结论可以推广到整环。
example (h : x ^ 2 = 1) : x = 1 ∨ x = -1 := by
  sorry

example (h : x ^ 2 = y ^ 2) : x = y ∨ x = -y := by
  sorry

end

-- 双重否定消去依赖经典排中律 `em P : P ∨ ¬P`。
example (P : Prop) : ¬¬P → P := by
  intro h
  cases em P
  · assumption
  · contradiction

-- `by_cases h' : P` 是对命题 `P` 做经典分类讨论。
example (P : Prop) : ¬¬P → P := by
  intro h
  by_cases h' : P
  · assumption
  contradiction

-- 在经典逻辑中，蕴含 `P → Q` 等价于 `¬P ∨ Q`。
example (P Q : Prop) : P → Q ↔ ¬P ∨ Q := by
  sorry
