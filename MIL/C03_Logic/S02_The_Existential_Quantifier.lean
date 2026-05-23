import MIL.Common
import Mathlib.Data.Real.Basic

-- 允许 Lean 把未显式声明但出现在声明中的变量自动当作隐式参数。
set_option autoImplicit true

namespace C03S02

-- `∃ x : ℝ, P x` 是命题层的存在量词；证明它要给出一个见证和该见证满足性质的证明。

#check ∃ x : ℝ, x = x
#check Exists (fun x : ℝ ↦ x = x : ℝ → Prop)
#check Exists.intro
#check Exists.elim

-- 对比：`Sigma` 是数据层的依赖对类型，`Exists` 是 `Prop` 层的存在命题。
#check Sigma
#check (Σ n : ℕ, Fin n)
#check (∃ n : ℕ, Nonempty (Fin n))
#check ∃ x : ℝ, x = x

#check ((by use 1) : ∃ x : ℝ, x = x)

inductive color where
 | red (n : ℕ) : color
--  | blue : color

#check (⟨1⟩ : color)

#check (⟨1, rfl⟩ : ∃ x : ℝ, x = x)
#check Exists.intro 1 rfl

example : ∃ x : ℝ,  2 < x ∧ x < 3 := ⟨5/2 , by norm_num⟩

example : ∃ x : ℝ,  2 < x ∧ x < 3 := by
  use 5 / 2
  norm_num


-- `use 5 / 2` 给出存在量词的见证，剩下目标是证明 `2 < 5/2 ∧ 5/2 < 3`。
example : ∃ x : ℝ, 2 < x ∧ x < 3 := by
  use 5 / 2
  norm_num

-- `use 5 / 2, h1, h2` 会同时提供见证和合取证明的两个分量。
example : ∃ x : ℝ, 2 < x ∧ x < 3 := by
  have h1 : 2 < (5 : ℝ) / 2 := by norm_num
  have h2 : (5 : ℝ) / 2 < 3 := by norm_num
  use 5 / 2, h1, h2

-- 也可以先把见证满足的性质打包成一个合取证明。
example : ∃ x : ℝ, 2 < x ∧ x < 3 := by
  have h : 2 < (5 : ℝ) / 2 ∧ (5 : ℝ) / 2 < 3 := by norm_num
  use 5 / 2

-- term 写法：`⟨见证, 性质证明⟩` 构造存在证明。
example : ∃ x : ℝ, 2 < x ∧ x < 3 :=
  have h : 2 < (5 : ℝ) / 2 ∧ (5 : ℝ) / 2 < 3 := by norm_num
  ⟨5 / 2, h⟩

example : ∃ x : ℝ, 2 < x ∧ x < 3 :=
  ⟨5 / 2, by norm_num⟩

-- 函数上界和下界仍然是全称命题。
def FnUb (f : ℝ → ℝ) (a : ℝ) : Prop :=
  ∀ x, f x ≤ a

def FnLb (f : ℝ → ℝ) (a : ℝ) : Prop :=
  ∀ x, a ≤ f x

-- “有上界”是存在某个上界。
def FnHasUb (f : ℝ → ℝ) :=
  ∃ a, FnUb f a

-- “有下界”是存在某个下界。
def FnHasLb (f : ℝ → ℝ) :=
  ∃ a, FnLb f a

-- 两个函数分别有上界 `a` 和 `b`，则它们的和有上界 `a+b`。
theorem fnUb_add {f g : ℝ → ℝ} {a b : ℝ} (hfa : FnUb f a) (hgb : FnUb g b) :
    FnUb (fun x ↦ f x + g x) (a + b) :=
  fun x ↦ add_le_add (hfa x) (hgb x)

section

variable {f g : ℝ → ℝ}

example (ubf : FnHasUb f) (ubg : FnHasUb g) :
    FnHasUb fun x ↦ f x + g x :=
  ⟨ubf.choose + ubg.choose , fnUb_add ubf.choose_spec ubg.choose_spec⟩
    -- by
  -- `rcases` 消去存在量词：从 `∃ a, FnUb f a` 中取出 `a` 和证明 `ubfa`。
  -- dsimp [FnHasUb] at *
  -- let a :=  ubf.choose
  -- have ha := Classical.choose_spec ubf

  -- rcases ubf with ⟨a, ha⟩
  -- rcases ubg with ⟨b ,hb⟩
  -- have ⟨a, ha⟩ := ubf
  -- have ⟨b, hb⟩ := ubg
  -- dsimp [FnUb] at *
  -- exact
  -- ⟨ubf.choose + ubg.choose , fnUb_add ubf.choose_spec ubg.choose_spec⟩

  -- exact a + b
  -- exact fnUb_add ha hb
  -- use a + b
  -- apply fnUb_add
  -- exact ha
  -- exact hb



  -- rcases ubf with ⟨a, ubfa⟩
  -- rcases ubg with ⟨b, ubgb⟩
  -- -- 构造新的存在见证 `a + b`。
  -- use a + b
  -- apply fnUb_add ubfa ubgb

-- 下界版本同理。
example (lbf : FnHasLb f) (lbg : FnHasLb g) : FnHasLb fun x ↦ f x + g x := by
  sorry

-- 非负常数倍保持有上界。
example {c : ℝ} (ubf : FnHasUb f) (h : c ≥ 0) : FnHasUb fun x ↦ c * f x := by
  sorry
-- FnHasUb f → FnHasUb g → FnHasUb fun x ↦ f x + g x
-- ⟨_, _⟩ → ⟨_,_ ⟩ → ⟨_,_⟩
-- `rintro ⟨a, ubfa⟩` 可以在引入参数时直接拆开存在证明。
example : FnHasUb f → FnHasUb g → FnHasUb fun x ↦ f x + g x := by
  rintro ⟨a, ubfa⟩ ⟨b, ubgb⟩
  exact ⟨a + b, fnUb_add ubfa ubgb⟩

example : FnHasUb f → FnHasUb g → FnHasUb fun x ↦ f x + g x :=
  fun ⟨a, ubfa⟩ ⟨b, ubgb⟩ => ⟨a + b, fnUb_add ubfa ubgb⟩

-- 同一个证明可以写成纯 term：存在证明就是 pair-like 的数据。
example : FnHasUb f → FnHasUb g → FnHasUb fun x ↦ f x + g x :=
  fun ⟨a, ubfa⟩ ⟨b, ubgb⟩ ↦ ⟨a + b, fnUb_add ubfa ubgb⟩

end

-- `obtain` 和 `rcases` 类似，也常用于拆存在量词。
example (ubf : FnHasUb f) (ubg : FnHasUb g) : FnHasUb fun x ↦ f x + g x := by
  obtain ⟨a, ubfa⟩ := ubf
  obtain ⟨b, ubgb⟩ := ubg
  exact ⟨a + b, fnUb_add ubfa ubgb⟩

-- `cases` 是更底层的消去方式：存在量词的构造子叫 `intro`。
example (ubf : FnHasUb f) (ubg : FnHasUb g) : FnHasUb fun x ↦ f x + g x := by
  cases ubf
  case intro a ubfa =>
    cases ubg
    case intro b ubgb =>
      exact ⟨a + b, fnUb_add ubfa ubgb⟩

-- `next` 是匿名分支写法。
example (ubf : FnHasUb f) (ubg : FnHasUb g) : FnHasUb fun x ↦ f x + g x := by
  cases ubf
  next a ubfa =>
    cases ubg
    next b ubgb =>
      exact ⟨a + b, fnUb_add ubfa ubgb⟩


example  : (ubf : FnHasUb f) → (ubg : FnHasUb g)→  FnHasUb fun x ↦ f x + g x
  := sorry
example (ubf : FnHasUb f) (ubg : FnHasUb g) :
    FnHasUb fun x ↦ f x + g x :=
  match ubf, ubg with
  | ⟨a ,ha⟩, ⟨b,hb⟩ => ⟨a + b, fnUb_add ha hb⟩

-- 存在证明也可以用 `match` 做模式匹配。
example (ubf : FnHasUb f) (ubg : FnHasUb g) :
    FnHasUb fun x ↦ f x + g x := by

  match ubf, ubg with
    | ⟨a, ubfa⟩, ⟨b, ubgb⟩ =>
      exact ⟨a + b, fnUb_add ubfa ubgb⟩

example (ubf : FnHasUb f) (ubg : FnHasUb g) : FnHasUb fun x ↦ f x + g x :=
  match ubf, ubg with
    | ⟨a, ubfa⟩, ⟨b, ubgb⟩ =>
      ⟨a + b, fnUb_add ubfa ubgb⟩

section

variable {α : Type*} [CommRing α]

-- `SumOfSquares x` 表示 `x` 可以写成两个平方和。
def SumOfSquares (x : α) :=
  ∃ a b, x = a ^ 2 + b ^ 2

-- 两个平方和的乘积仍是平方和，这是 Brahmagupta-Fibonacci 恒等式。
theorem sumOfSquares_mul {x y : α} (sosx : SumOfSquares x) (sosy : SumOfSquares y) :
    SumOfSquares (x * y) := by
  -- 拆开两个存在证明，得到具体表示。
  rcases sosx with ⟨a, b, xeq⟩
  rcases sosy with ⟨c, d, yeq⟩
  rw [xeq, yeq]
  -- 给出新的两个平方项的见证。
  use a * c - b * d, a * d + b * c
  ring

-- 若存在证明里的等式是 `x = ...`，可以用 `rfl` 模式直接改写掉 `x` 和 `y`。
theorem sumOfSquares_mul' {x y : α} (sosx : SumOfSquares x) (sosy : SumOfSquares y) :
    SumOfSquares (x * y) := by
  rcases sosx with ⟨a, b, rfl⟩
  rcases sosy with ⟨c, d, rfl⟩
  use a * c - b * d, a * d + b * c
  ring

end

section
variable {a b c : ℕ}

-- 整除 `a ∣ b` 本质上也是存在量词：存在 `d` 使得 `b = a * d`。
example (divab : a ∣ b) (divbc : b ∣ c) : a ∣ c := by
  rcases divab with ⟨d, beq⟩
  rcases divbc with ⟨e, ceq⟩
  rw [ceq, beq]
  use d * e; ring

-- 整除对加法封闭。
example (divab : a ∣ b) (divac : a ∣ c) : a ∣ b + c := by
  sorry

end

section

open Function

-- 证明满射就是：给任意目标 `x`，构造一个原像。
example {c : ℝ} : Surjective fun x ↦ x + c := by
  intro x
  use x - c
  dsimp; ring

-- 非零倍乘函数也是满射。
example {c : ℝ} (h : c ≠ 0) : Surjective fun x ↦ c * x := by
  sorry

-- `field_simp` 可以在分母非零条件下清分母。
example (x y : ℝ) (h : x - y ≠ 0) : (x ^ 2 - y ^ 2) / (x - y) = x + y := by
  field_simp [h]
  ring

-- 从满射性中取出 `2` 的一个原像。
example {f : ℝ → ℝ} (h : Surjective f) : ∃ x, f x ^ 2 = 4 := by
  rcases h 2 with ⟨x, hx⟩
  use x
  rw [hx]
  norm_num

end

section
open Function
variable {α : Type*} {β : Type*} {γ : Type*}
variable {g : β → γ} {f : α → β}

-- 满射复合仍满射：先为目标找 `g` 的原像，再为该原像找 `f` 的原像。
example (surjg : Surjective g) (surjf : Surjective f) : Surjective fun x ↦ g (f x) := by
  sorry

end
