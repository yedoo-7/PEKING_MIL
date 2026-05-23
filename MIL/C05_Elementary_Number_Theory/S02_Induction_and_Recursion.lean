import Mathlib.Data.Nat.GCD.Basic
import MIL.Common

-- `Nat` 的两个基本构造子是 `zero` 和 `succ`；`succ n` 不可能等于 `zero`。
example (n : Nat) : n.succ ≠ Nat.zero :=
  Nat.succ_ne_zero n

-- `succ` 构造子是单射：如果 `m.succ = n.succ`，则 `m = n`。
example (m n : Nat) (h : m.succ = n.succ) : m = n :=
  Nat.succ.inj h

-- 阶乘是一个按自然数结构递归的函数。
def fac : ℕ → ℕ
  | 0 => 1
  | n + 1 => (n + 1) * fac n

-- 对递归定义的构造子分支，`rfl` 可以直接证明对应计算规则。
example : fac 0 = 1 :=
  rfl

-- 也可以显式用 `rw [fac]` 展开定义。
example : fac 0 = 1 := by
  rw [fac]

-- `simp [fac]` 通常会自动完成这种定义展开和化简。
example : fac 0 = 1 := by
  simp [fac]

-- 递归步的计算规则同样是定义等式。
example (n : ℕ) : fac (n + 1) = (n + 1) * fac n :=
  rfl

example (n : ℕ) : fac (n + 1) = (n + 1) * fac n := by
  rw [fac]

example (n : ℕ) : fac (n + 1) = (n + 1) * fac n := by
  simp [fac]

-- 用自然数归纳证明阶乘总为正。
theorem fac_pos (n : ℕ) : 0 < fac n := by
  induction' n with n ih
  -- 基础步：`fac 0 = 1`。
  · rw [fac]
    exact zero_lt_one
  -- 归纳步：`fac (n+1)` 是两个正数的乘积。
  rw [fac]
  exact mul_pos n.succ_pos ih

-- 证明 `1 ≤ i ≤ n` 时，`i` 整除 `n!`。
theorem dvd_fac {i n : ℕ} (ipos : 0 < i) (ile : i ≤ n) : i ∣ fac n := by
  induction' n with n ih
  -- `n = 0` 时，`0 < i ≤ 0` 矛盾。
  · exact absurd ipos (not_lt_of_ge ile)
  rw [fac]
  -- `i ≤ n+1` 分成 `i ≤ n` 或 `i = n+1` 两种情况。
  rcases Nat.of_le_succ ile with h | h
  · apply dvd_mul_of_dvd_right (ih h)
  rw [h]
  apply dvd_mul_right

-- 这是一个待补证明：阶乘增长至少像 `2^(n-1)`。
theorem pow_two_le_fac (n : ℕ) : 2 ^ (n - 1) ≤ fac n := by
  rcases n with _ | n
  · simp [fac]
  sorry

section

variable {α : Type*} (s : Finset ℕ) (f : ℕ → ℕ) (n : ℕ)

-- `Finset.sum` 和 `Finset.prod` 是有限集合上的求和与求积。
#check Finset.sum s f
#check Finset.prod s f

open BigOperators
open Finset

-- 大求和、大乘积记号只是 `Finset.sum` 和 `Finset.prod` 的 notation。
example : s.sum f = ∑ x ∈ s, f x :=
  rfl

example : s.prod f = ∏ x ∈ s, f x :=
  rfl

example : (range n).sum f = ∑ x ∈ range n, f x :=
  rfl

example : (range n).prod f = ∏ x ∈ range n, f x :=
  rfl

-- 空区间上的求和是 0。
example (f : ℕ → ℕ) : ∑ x ∈ range 0, f x = 0 :=
  Finset.sum_range_zero f

-- `range n.succ` 的求和可以拆成 `range n` 的求和加上最后一项 `f n`。
example (f : ℕ → ℕ) (n : ℕ) : ∑ x ∈ range n.succ, f x = ∑ x ∈ range n, f x + f n :=
  Finset.sum_range_succ f n

-- 空区间上的求积是 1。
example (f : ℕ → ℕ) : ∏ x ∈ range 0, f x = 1 :=
  Finset.prod_range_zero f

-- `range n.succ` 上的求积也可以拆出最后一项。
example (f : ℕ → ℕ) (n : ℕ) : ∏ x ∈ range n.succ, f x = (∏ x ∈ range n, f x) * f n :=
  Finset.prod_range_succ f n

-- 阶乘可以写成有限乘积 `1 * 2 * ... * n`。
example (n : ℕ) : fac n = ∏ i ∈ range n, (i + 1) := by
  induction' n with n ih
  · simp [fac]
  -- 归纳步用 `prod_range_succ` 拆出最后一项。
  simp [fac, ih, prod_range_succ, mul_comm]

-- `simp [mul_comm, mul_left_comm]` 可以处理交换半群里的重排。
example (a b c d e f : ℕ) : a * (b * c * f * (d * e)) = d * (a * f * e) * (c * b) := by
  simp [mul_comm, mul_left_comm]

-- 求和公式也可以用自然数归纳证明。
theorem sum_id (n : ℕ) : ∑ i ∈ range (n + 1), i = n * (n + 1) / 2 := by
  -- 先把除法目标转成乘以 2 的等式，避免直接处理自然数除法。
  symm; apply Nat.div_eq_of_eq_mul_right (by norm_num : 0 < 2)
  induction' n with n ih
  · simp
  -- 拆出最后一项，再用归纳假设。
  rw [Finset.sum_range_succ, mul_add 2, ← ih]
  ring

-- 平方和公式，证明思路类似：归纳 + 拆最后一项 + 代数整理。
theorem sum_sqr (n : ℕ) : ∑ i ∈ range (n + 1), i ^ 2 = n * (n + 1) * (2 * n + 1) / 6 := by
  sorry
end

-- 自定义一个自然数类型：`zero` 和 `succ` 正好对应 Peano 自然数。
inductive MyNat where
  | zero : MyNat
  | succ : MyNat → MyNat

-- 每个 `inductive` 都会生成构造子、递归原则、分类讨论原则和无混淆原则等 API。
#check MyNat
#check MyNat.zero
#check MyNat.succ
#check MyNat.rec
#check MyNat.recOn
#check MyNat.casesOn
#check MyNat.noConfusion
#check MyNat.noConfusionType
#check MyNat.brecOn
#check MyNat.below

section MyNatGeneratedAPI

-- `noConfusion` 说明不同构造子不可能相等。
example (n : MyNat) : MyNat.zero ≠ MyNat.succ n := by
  intro h
  exact MyNat.noConfusion h
variable (P : Prop)

#print MyNat.noConfusion
-- 对相同构造子 `succ`，生成的 `.inj` 定理可以推出参数相等。
example (m n : MyNat) (h : MyNat.succ m = MyNat.succ n) : m = n := by
  exact MyNat.succ.inj h

-- `noConfusionType` 是 `noConfusion` 内部使用的目标类型。
-- 下面这些 `rfl` 例子展示它在不同构造子组合下会规约成什么。
example (P : Prop) :
    MyNat.noConfusionType P MyNat.zero MyNat.zero = (P → P) :=
  rfl

variable (P : Prop)
#print MyNat.noConfusionType
-- 四种构造子组合对应四种目标形状：
/-
  zero, zero       => P → P
  zero, succ n     => P
  succ m, zero     => P
  succ m, succ n   => (m = n → P) → P
-/
example (P : Prop) (n : MyNat) :
    MyNat.noConfusionType P MyNat.zero (MyNat.succ n) = P :=
  rfl

example (P : Prop) (m : MyNat) :
    MyNat.noConfusionType P (MyNat.succ m) MyNat.zero = P :=
  rfl

example (P : Prop) (m n : MyNat) :
    MyNat.noConfusionType P (MyNat.succ m) (MyNat.succ n) =
      ((m = n → P) → P) :=
  rfl

-- These examples construct values of `noConfusionType`; the target first reduces by `rfl`.
example (n : MyNat) :
    MyNat.noConfusionType (MyNat.zero = MyNat.zero) MyNat.zero (MyNat.succ n) :=
  rfl

example (m : MyNat) :
    MyNat.noConfusionType (MyNat.zero = MyNat.zero) (MyNat.succ m) MyNat.zero :=
  rfl

-- In the `succ`/`succ` case, a value can use the equality of constructor arguments.
example :
    MyNat.noConfusionType
      (MyNat.zero = MyNat.zero)
      (MyNat.succ MyNat.zero)
      (MyNat.succ MyNat.zero) := by
  intro h
  exact h rfl

#print MyNat.below
-- `below` 打包“所有更小递归位置”的数据，是 course-of-values recursion 的内部结构。
example : MyNat.below (motive := fun _ => Nat) MyNat.zero := by
  exact PUnit.unit

example : MyNat.below (motive := fun _ => Nat) (MyNat.succ MyNat.zero) := by
  exact ⟨0, PUnit.unit⟩

example :
    MyNat.below (motive := fun _ => Nat)
      (MyNat.succ (MyNat.succ MyNat.zero)) := by
  exact ⟨1, ⟨0, PUnit.unit⟩⟩

#print MyNat.brecOn
-- `brecOn` 是基于 `below` 的 course-of-values recursion 原理。
example :
    MyNat.brecOn
      (motive := fun _ => Nat)
      MyNat.zero
      (fun _ _ => 7) = 7 := by
  rfl

example :
    MyNat.brecOn
      (motive := fun _ => Nat)
      (MyNat.succ MyNat.zero)
      (fun t prev =>
        match t with
        | MyNat.zero => 0
        | MyNat.succ _ => prev.1 + 1) = 1 := by
  rfl

end MyNatGeneratedAPI

namespace MyNat

-- 在自定义自然数上定义加法：对第二个参数递归。
def add : MyNat → MyNat → MyNat
  | x, zero => x
  | x, succ y => succ (add x y)

-- 乘法也对第二个参数递归：`x * succ y = x * y + x`。
def mul : MyNat → MyNat → MyNat
  | _, zero => zero
  | x, succ y => add (mul x y) x

#check MyNat.rec
-- `zero + n = n`，因为 `add` 对第二个参数递归，所以需要对 `n` 归纳。
theorem zero_add (n : MyNat) : add zero n = n := by
  induction' n with n ih
  · rfl
  rw [add, ih]

-- `succ m + n = succ (m + n)` 同样对 `n` 归纳。
theorem succ_add (m n : MyNat) : add (succ m) n = succ (add m n) := by
  induction' n with n ih
  · rfl
  rw [add, ih]
  rfl

-- 加法交换律：对第二个变量归纳，递归步需要前面的 `zero_add` 和 `succ_add`。
theorem add_comm (m n : MyNat) : add m n = add n m := by
  induction' n with n ih
  · rw [zero_add]
    rfl
  rw [add, succ_add, ih]

-- 后续定理是自定义自然数加法和乘法的基础代数性质。
theorem add_assoc (m n k : MyNat) : add (add m n) k = add m (add n k) := by
  sorry
theorem mul_add (m n k : MyNat) : mul m (add n k) = add (mul m n) (mul m k) := by
  sorry
theorem zero_mul (n : MyNat) : mul zero n = zero := by
  sorry
theorem succ_mul (m n : MyNat) : mul (succ m) n = add (mul m n) n := by
  sorry
theorem mul_comm (m n : MyNat) : mul m n = mul n m := by
  sorry
end MyNat
