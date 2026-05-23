import MIL.Common
import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.Prime.Basic

namespace C03S04
-- ⟨ha, hb⟩ : x ≤ y ∧ x ≠ y
example {x y : ℝ} (h₀ : x ≤ y) (h₁ : ¬y ≤ x) : x ≤ y ∧ x ≠ y :=
  ⟨h₀ ,by  intro h;apply h₁;rw [h]⟩
  -- · intro h
  --   apply h₁
  --   rw [h]
-- 证明合取 `P ∧ Q`，可以用 `constructor` 分成两个目标。
example {x y : ℝ} (h₀ : x ≤ y) (h₁ : ¬y ≤ x) : x ≤ y ∧ x ≠ y := by
  constructor
  · assumption
  -- 第二个目标是 `x ≠ y`，即 `x = y → False`。
  · intro h
    apply h₁
    rw [h]

-- term 写法：合取证明是 pair-like 的 `⟨左证明, 右证明⟩`。
example {x y : ℝ} (h₀ : x ≤ y) (h₁ : ¬y ≤ x) : x ≤ y ∧ x ≠ y :=
  ⟨h₀, fun h ↦ h₁ (by rw [h])⟩

-- 也可以先单独证明右半部分，再打包成合取。
example {x y : ℝ} (h₀ : x ≤ y) (h₁ : ¬y ≤ x) : x ≤ y ∧ x ≠ y :=
  have h : x ≠ y := by
    contrapose! h₁
    rw [h₁]
  ⟨h₀, h⟩

-- 使用合取假设时，常用 `rcases h with ⟨h₀, h₁⟩` 拆开。
example {x y : ℝ} (h : x ≤ y ∧ x ≠ y) : ¬y ≤ x := by
  rcases h with ⟨h₀, h₁⟩
  contrapose! h₁
  exact le_antisymm h₀ h₁

-- `rintro ⟨h₀, h₁⟩ h'` 可以在引入蕴含参数时直接拆合取。
example {x y : ℝ} : x ≤ y ∧ x ≠ y → ¬y ≤ x := by
  rintro ⟨h₀, h₁⟩ h'
  exact h₁ (le_antisymm h₀ h')

-- 同一个证明可以写成匿名函数。
example {x y : ℝ} : x ≤ y ∧ x ≠ y → ¬y ≤ x :=
  fun ⟨h₀, h₁⟩ h' ↦ h₁ (le_antisymm h₀ h')

-- `have ⟨h₀, h₁⟩ := h` 也可以拆开合取假设。
example {x y : ℝ} (h : x ≤ y ∧ x ≠ y) : ¬y ≤ x := by
  have ⟨h₀, h₁⟩ := h
  contrapose! h₁
  exact le_antisymm h₀ h₁

-- `cases h` 是合取的底层消去方式之一。
example {x y : ℝ} (h : x ≤ y ∧ x ≠ y) : ¬y ≤ x := by
  cases h
  case intro h₀ h₁ =>
    contrapose! h₁
    exact le_antisymm h₀ h₁

example {x y : ℝ} (h : x ≤ y ∧ x ≠ y) : ¬y ≤ x := by
  cases h
  next h₀ h₁ =>
    contrapose! h₁
    exact le_antisymm h₀ h₁

-- 合取证明也可以用 `match` 做模式匹配。
example {x y : ℝ} (h : x ≤ y ∧ x ≠ y) : ¬y ≤ x := by
  match h with
    | ⟨h₀, h₁⟩ =>
        contrapose! h₁
        exact le_antisymm h₀ h₁

-- 合取的两个投影是 `.left` 和 `.right`。
example {x y : ℝ} (h : x ≤ y ∧ x ≠ y) : ¬y ≤ x := by
  intro h'
  apply h.right
  exact le_antisymm h.left h'

example {x y : ℝ} (h : x ≤ y ∧ x ≠ y) : ¬y ≤ x :=
  fun h' ↦ h.right (le_antisymm h.left h')

-- 整除和不相等组合时，也常常需要把 `∧` 拆开处理。
example {m n : ℕ} (h : m ∣ n ∧ m ≠ n) : m ∣ n ∧ ¬n ∣ m :=
  sorry

-- 存在量词的见证后面可以跟多个合取证明。
example : ∃ x : ℝ, 2 < x ∧ x < 4 :=
  ⟨5 / 2, by norm_num, by norm_num⟩

example : ∃ x : ℝ, 2 < x ∧ x < 4 := by
  use 5 / 2, by norm_num, by norm_num



-- 存在和合取混合时，`rintro ⟨z, xltz, zlty⟩` 一次性拆出所有信息。
example (x y : ℝ) : (∃ z : ℝ, x < z ∧ z < y) → x < y := by
  rintro ⟨z, xltz, zlty⟩
  exact lt_trans xltz zlty

example (x y : ℝ) : (∃ z : ℝ, x < z ∧ z < y) → x < y :=
  fun ⟨_z, xltz, zlty⟩ ↦ lt_trans xltz zlty

-- `constructor <;> norm_num` 对两个合取分支都运行 `norm_num`。
example : ∃ x : ℝ, 2 < x ∧ x < 4 := by
  use 5 / 2
  refine ⟨?_,?_⟩ <;> norm_num

-- 多个存在量词和多个合取可以连续 `use`，最后由 `norm_num` 处理具体算术和素数判断。
example : ∃ m n : ℕ, 4 < m ∧ m < n ∧ n < 10 ∧ Nat.Prime m ∧ Nat.Prime n := by
  use 5
  use 7
  norm_num

-- 从 `x ≤ y ∧ x ≠ y` 可以推出等价形式 `x ≤ y ∧ ¬ y ≤ x`。
example {x y : ℝ} : x ≤ y ∧ x ≠ y → x ≤ y ∧ ¬y ≤ x := by
  rintro ⟨h₀, h₁⟩
  use h₀
  exact fun h' ↦ h₁ (le_antisymm h₀ h')

-- 证明 `P ↔ Q`，用 `constructor` 生成两个方向。
example {x y : ℝ} (h : x ≤ y) : ¬y ≤ x ↔ x ≠ y := by
  constructor
  · contrapose!
    rintro rfl
    rfl
  contrapose!
  exact le_antisymm h

-- `↔` 的 term 写法同样是 pair：左方向证明和右方向证明。
example {x y : ℝ} (h : x ≤ y) : ¬y ≤ x ↔ x ≠ y :=
  ⟨fun h₀ h₁ ↦ h₀ (by rw [h₁]), fun h₀ h₁ ↦ h₀ (le_antisymm h h₁)⟩

-- 两个带合取的命题之间的等价。
example {x y : ℝ} : x ≤ y ∧ ¬y ≤ x ↔ x ≤ y ∧ x ≠ y :=
  sorry

-- 一个辅助结论：若平方和为 0，则第一个平方也为 0。
theorem aux {x y : ℝ} (h : x ^ 2 + y ^ 2 = 0) : x = 0 :=
  have h' : x ^ 2 = 0 := by sorry
  eq_zero_of_pow_eq_zero h'

-- 平方和为 0 当且仅当两个数都为 0。
example (x y : ℝ) : x ^ 2 + y ^ 2 = 0 ↔ x = 0 ∧ y = 0 :=
  sorry

section

-- `abs_lt` 把绝对值不等式改写成双边不等式。
example (x : ℝ) : |x + 3| < 5 → -8 < x ∧ x < 2 := by
  rw [abs_lt]
  intro h
  constructor <;> linarith

-- `Nat.dvd_gcd_iff` 把整除 gcd 改写成同时整除两个数。
example : 3 ∣ Nat.gcd 6 15 := by
  rw [Nat.dvd_gcd_iff]
  constructor <;> norm_num

end

-- 展开 `Monotone` 并把否定推入，得到“存在反例”的等价形式。
theorem not_monotone_iff {f : ℝ → ℝ} : ¬Monotone f ↔ ∃ x y, x ≤ y ∧ f x > f y := by
  rw [Monotone]
  push_neg
  rfl

-- 递减函数不是单调递增。
example : ¬Monotone fun x : ℝ ↦ -x := by
  sorry

section
variable {α : Type*} [PartialOrder α]
variable (a b : α)

-- 在偏序中，严格小于等价于小于等于且不相等。
example : a < b ↔ a ≤ b ∧ a ≠ b := by
  rw [lt_iff_le_not_ge]
  sorry

end

section
variable {α : Type*} [Preorder α]
variable (a b c : α)

-- 没有元素严格小于自身。
example : ¬a < a := by
  rw [lt_iff_le_not_ge]
  sorry

-- 严格小于的传递性可以通过展开为 `≤` 和否定来证明。
example : a < b → b < c → a < c := by
  simp only [lt_iff_le_not_ge]
  sorry

end
