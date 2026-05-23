import MIL.Common
import Mathlib.Data.Real.Basic

namespace C03S03

section
variable (a b : ℝ)

-- `¬ P` 在 Lean 中就是 `P → False`；证明否定通常是引入反面假设并推出矛盾。
example (h : a < b) : ¬b < a := by
  intro h'
  have : a < a := lt_trans h h'
  apply lt_irrefl a this

-- 上界、下界和“存在上界/下界”的定义，后面用于练习否定量词。
def FnUb (f : ℝ → ℝ) (a : ℝ) : Prop :=
  ∀ x, f x ≤ a

def FnLb (f : ℝ → ℝ) (a : ℝ) : Prop :=
  ∀ x, a ≤ f x

def FnHasUb (f : ℝ → ℝ) :=
  ∃ a, FnUb f a

def FnHasLb (f : ℝ → ℝ) :=
  ∃ a, FnLb f a

variable (f : ℝ → ℝ)

-- 如果对任意 `a` 都能找到 `f x > a`，则不存在上界。
example (h : ∀ a, ∃ x, f x > a) : ¬FnHasUb f := by
  intro fnub
  -- 拆开“存在上界”：得到某个上界 `a` 及其上界性质。
  rcases fnub with ⟨a, fnuba⟩
  -- 用假设在这个 `a` 上找一个超过它的函数值。
  rcases h a with ⟨x, hx⟩
  have : f x ≤ a := fnuba x
  linarith

-- 下界版本完全类似。
example (h : ∀ a, ∃ x, f x < a) : ¬FnHasLb f :=
  sorry

-- 恒等函数没有上界。
example : ¬FnHasUb fun x ↦ x :=
  sorry

-- 这些定理是在不等式和否定之间转换的常用 API。
#check (not_le_of_gt : a > b → ¬a ≤ b)
#check (not_lt_of_ge : a ≥ b → ¬a < b)
#check (lt_of_not_ge : ¬a ≥ b → a < b)
#check (le_of_not_gt : ¬a > b → a ≤ b)

-- 若 `f` 单调且 `f a < f b`，则不能有 `b ≤ a`，从而 `a < b`。
example (h : Monotone f) (h' : f a < f b) : a < b := by
  sorry

-- 如果 `a ≤ b` 但 `f b < f a`，则 `f` 不可能单调。
example (h : a ≤ b) (h' : f b < f a) : ¬Monotone f := by
  sorry

-- 反例证明：不是所有单调函数都能从 `f a ≤ f b` 推出 `a ≤ b`。
example : ¬∀ {f : ℝ → ℝ}, Monotone f → ∀ {a b}, f a ≤ f b → a ≤ b := by
  intro h
  -- 常值函数是单调的，但不能反推出输入大小。
  let f := fun x : ℝ ↦ (0 : ℝ)
  have monof : Monotone f := by sorry
  have h' : f 1 ≤ f 0 := le_refl _
  sorry

-- 若 `x` 小于任意正数，则 `x ≤ 0`。
example (x : ℝ) (h : ∀ ε > 0, x < ε) : x ≤ 0 := by
  sorry

end

section
variable {α : Type*} (P : α → Prop) (Q : Prop)

-- `¬∃ x, P x` 等价于 `∀ x, ¬P x`：不存在见证，就是每个候选都不满足。
example (h : ¬∃ x, P x) : ∀ x, ¬P x := by
  sorry

example (h : ∀ x, ¬P x) : ¬∃ x, P x := by
  sorry

-- `¬∀ x, P x → ∃ x, ¬P x` 需要经典逻辑。
example (h : ¬∀ x, P x) : ∃ x, ¬P x := by
  sorry

-- 反向是构造性的：一个反例足以否定全称命题。
example (h : ∃ x, ¬P x) : ¬∀ x, P x := by
  sorry

-- 手写反证法版本：若没有反例，则每个 `x` 都满足 `P x`，矛盾。
example (h : ¬∀ x, P x) : ∃ x, ¬P x := by
  by_contra h'
  apply h
  intro x
  show P x
  by_contra h''
  exact h' ⟨x, h''⟩

-- 双重否定消去 `¬¬Q → Q` 也是经典逻辑原则。
example (h : ¬¬Q) : Q := by
  sorry

-- `Q → ¬¬Q` 是构造性的。
example (h : Q) : ¬¬Q := by
  sorry

end

section
variable (f : ℝ → ℝ)

-- “没有上界”等价于“任意 `a` 都能超过它”。
example (h : ¬FnHasUb f) : ∀ a, ∃ x, f x > a := by
  sorry

-- `push_neg` 会把否定向内推过量词和不等式。
example (h : ¬∀ a, ∃ x, f x > a) : FnHasUb f := by
  push_neg at h
  exact h

example (h : ¬FnHasUb f) : ∀ a, ∃ x, f x > a := by
  dsimp only [FnHasUb, FnUb] at h
  push Not at h
  exact h


-- 先展开 `FnHasUb`、`FnUb`，再用 `push_neg` 得到更可读的目标。
example (h : ¬FnHasUb f) : ∀ a, ∃ x, f x > a := by
  dsimp only [FnHasUb, FnUb] at h
  push_neg at h
  exact h

-- 不是单调，等价于存在 `x ≤ y` 但 `f y < f x` 的反例。
example (h : ¬Monotone f) : ∃ x y, x ≤ y ∧ f y < f x := by
  sorry

-- `contrapose!` 做逆否命题，并自动把否定推入。
example (h : ¬FnHasUb f) : ∀ a, ∃ x, f x > a := by
  contrapose! h
  exact h

-- 用逆否命题证明极限型命题：若 `x > 0`，取 `ε = x/2` 得到矛盾。
example (x : ℝ) (h : ∀ ε > 0, x ≤ ε) : x ≤ 0 := by
  contrapose! h
  use x / 2
  constructor <;> linarith

end

section
variable (a : ℕ)

-- 从矛盾可以推出任意命题；`exfalso` 把目标改成 `False`。
example (h : 0 < 0) : a > 37 := by
  exfalso
  apply lt_irrefl 0 h

-- `absurd h nh` 从 `h : P` 和 `nh : ¬P` 推出任意目标。
example (h : 0 < 0) : a > 37 :=
  absurd h (lt_irrefl 0)

-- `contradiction` 会在上下文中寻找直接矛盾。
example (h : 0 < 0) : a > 37 := by
  have h' : ¬0 < 0 := lt_irrefl 0
  contradiction

end
