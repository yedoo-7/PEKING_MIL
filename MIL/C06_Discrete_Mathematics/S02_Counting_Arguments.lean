import Mathlib.Data.Fintype.BigOperators
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Tactic

open Finset


-- 这里先固定两个有限集合和一个函数，回顾最常用的 `Finset.card` 公式。
variable {α β : Type*} [DecidableEq α] [DecidableEq β] (s t : Finset α) (f : α → β)

-- 有限集合的笛卡尔积基数等于基数相乘。
example : #(s ×ˢ t) = #s * #t := by rw [card_product]
example : #(s ×ˢ t) = #s * #t := by simp

-- 并集基数公式：`|s ∪ t| = |s| + |t| - |s ∩ t|`。
example : #(s ∪ t) = #s + #t - #(s ∩ t) := by rw [card_union]

-- 如果两个有限集合不交，交集项消失。
example (h : Disjoint s t) : #(s ∪ t) = #s + #t := by rw [card_union_of_disjoint h]
example (h : Disjoint s t) : #(s ∪ t) = #s + #t := by simp [h]

-- 单射保持有限集合的基数；`image` 可能去重，所以需要单射条件。
example (h : Function.Injective f) : #(s.image f) = #s := by rw [card_image_of_injective _ h]

-- 有时只需要在 `s` 上单射，而不是在整个定义域上单射。
example (h : Set.InjOn f s) : #(s.image f) = #s := by rw [card_image_of_injOn h]

section
open Fintype

-- 接下来是整个类型有限时的计数公式，即 `[Fintype α]` 层面的公式。
variable {α β : Type*} [Fintype α] [Fintype β]

-- 类型乘积的基数相乘。
example : card (α × β) = card α * card β := by simp

-- disjoint sum 的基数相加。
example : card (α ⊕ β) = card α + card β := by simp

-- 从 `Fin n` 到 `α` 的函数有 `|α|^n` 个。
example (n : ℕ) : card (Fin n → α) = (card α)^n := by simp

variable {n : ℕ} {γ : Fin n → Type*} [∀ i, Fintype (γ i)]

-- 依赖函数类型 `Π i, γ i` 的基数是各纤维基数的乘积。
example : card ((i : Fin n) → γ i) = ∏ i, card (γ i) := by simp

-- 依赖和类型 `Σ i, γ i` 的基数是各纤维基数的和。
example : card (Σ i, γ i) = ∑ i, card (γ i) := by simp

end

#check Disjoint

-- 这个例子把两个长度为 `n` 的区间并起来；`h : m ≥ n` 保证它们不交。
example (m n : ℕ) (h : m ≥ n) :
    card (range n ∪ (range n).image (fun i ↦ m + i)) = 2 * n := by
  rw [card_union_of_disjoint, card_range, card_image_of_injective, card_range]; omega
  -- `i ↦ m + i` 是单射。
  . apply add_right_injective
  -- 两部分不交由自然数不等式推出。
  . simp [disjoint_iff_ne]; omega

-- `triangle n` 是所有 `(i, j)`，其中 `0 ≤ i, j ≤ n` 且 `i < j`。
-- 记号 `{p ∈ S | P p}` 在 `Finset` 上展开为 `S.filter (fun p => P p)`。
-- 这里的 `S` 是有限笛卡尔积 `range (n + 1) ×ˢ range (n + 1)`。
def triangle (n : ℕ) : Finset (ℕ × ℕ) := {p ∈ range (n+1) ×ˢ range (n+1) | p.1 < p.2}

-- 这个 `rfl` 展示：上面的集合构造在定义上就是一次 `filter`。
example (n : ℕ) :
    triangle n =
      (range (n + 1) ×ˢ range (n + 1)).filter (fun p : ℕ × ℕ => p.1 < p.2) :=
  rfl

-- 对 `Finset`，`×ˢ` 由 `Finset.product` 实现。
example (n : ℕ) :
    triangle n =
      Finset.filter
        (fun p : ℕ × ℕ => p.1 < p.2)
        (Finset.product (range (n + 1)) (range (n + 1))) :=
  rfl

-- 关闭 notation 打印后，可以观察 set-builder 记号背后的核心表达式。
set_option pp.notation false in
#check {x : Nat| x > 1}


-- `Set` 的 `{x | P x}` 背后是 `setOf`；`Finset` 的 `{x ∈ s | P x}` 背后是 `filter`。
#check setOf
#check filter

#print triangle

-- 第一种证明：把三角区域按第二坐标 `j` 分层。
example (n : ℕ) : #(triangle n) = (n + 1) * n / 2 := by
  -- 第 `j` 层是 `{(i, j) | i < j}`，它同构于 `range j`。
  have : triangle n = (range (n+1)).biUnion (fun j ↦ (range j).image (., j)) := by
    ext p
    -- 展开 `triangle`、过滤、笛卡尔积、区间、有限并和像的成员关系。
    simp only [triangle, mem_filter, mem_product, mem_range, mem_biUnion, mem_image]
    constructor
    . rintro ⟨⟨hp1, hp2⟩, hp3⟩
      -- 从一个点 `(i, j)` 构造它所在的第 `j` 层。
      use p.2, hp2, p.1, hp3
    . rintro ⟨p1, hp1, p2, hp2, rfl⟩
      -- 反向只剩下自然数不等式。
      omega
  rw [this, card_biUnion]; swap
  · -- 不同的第二坐标给出不交的层。
    intro x _ y _ xney
    simp [disjoint_iff_ne, xney]
  -- 分层之后，基数变成 `0 + 1 + ... + n`。
  transitivity (∑ i ∈ range (n + 1), i)
  · congr; ext i
    -- 第 `i` 层通过 `j ↦ (j, i)` 与 `range i` 等势。
    rw [card_image_of_injective, card_range]
    intros i1 i2; simp
  -- 最后使用等差数列求和公式。
  rw [sum_range_id]; rfl

-- 第二种证明：直接构造 `triangle n` 与依赖和 `Σ i : Fin (n + 1), Fin i.val` 的双射。
example (n : ℕ) : #(triangle n) = (n + 1) * n / 2 := by
  have : triangle n ≃ Σ i : Fin (n + 1), Fin i.val :=
    { toFun := by
        rintro ⟨⟨i, j⟩, hp⟩
        -- `hp` 展开后给出 `i ≤ n`、`j ≤ n` 和 `i < j`。
        have : (i ≤ n ∧ j ≤ n) ∧ i < j := by simpa [triangle] using hp
        -- 把 `(i, j)` 送到外层指标 `j`，内层元素 `i : Fin j`。
        exact ⟨⟨j, by linarith⟩, ⟨i, by linarith⟩⟩
      invFun := by
        rintro ⟨i, j⟩
        -- 反向把 `j : Fin i.val` 和 `i : Fin (n+1)` 还原为点 `(j, i)`。
        use ⟨j, i⟩
        suffices j ≤ n ∧ i ≤ n by simpa [triangle]
        constructor <;> linarith [i.2, j.2]
      -- 两个方向都只是在 pair/subtype 结构之间重新包装。
      left_inv := by intro i; rfl
      right_inv := by intro i; rfl }
  -- 有双射后，用 `Fintype.card_congr` 把问题转成依赖和的基数。
  rw [←Fintype.card_coe]
  trans; apply (Fintype.card_congr this)
  -- 依赖和的基数是各纤维基数求和。
  rw [Fintype.card_sigma, sum_fin_eq_sum_range]
  convert Finset.sum_range_id (n + 1)
  simp_all

-- 第三种证明思路：用一个旋转/翻转映射把两个三角区域拼成一个矩形。
example (n : ℕ) : #(triangle n) = (n + 1) * n / 2 := by
  apply Nat.eq_div_of_mul_eq_right (by norm_num)
  -- `turn` 用来把一个三角区域映到互补三角区域。
  let turn (p : ℕ × ℕ) : ℕ × ℕ := (n - 1 - p.1, n - p.2)
  calc 2 * #(triangle n)
      = #(triangle n) + #(triangle n) := by
          sorry
    _ = #(triangle n) + #(triangle n |>.image turn) := by
          sorry
    _ = #(range n ×ˢ range (n + 1)) := by
          sorry
    _ = (n + 1) * n := by
          sorry

-- 另一个三角区域版本：使用 `range n ×ˢ range n` 和 `≤`。
def triangle' (n : ℕ) : Finset (ℕ × ℕ) := {p ∈ range n ×ˢ range n | p.1 ≤ p.2}

-- 这两个三角区域只是边界选取不同，基数相同。
example (n : ℕ) : #(triangle' n) = #(triangle n) := by sorry

section
open Classical
variable (s t : Finset ℕ) (a b : ℕ)

-- 一个抽象的 double counting 模板。
-- 若每个左侧元素至少关联 3 个右侧元素，而每个右侧元素最多被 1 个左侧元素关联，
-- 那么右侧集合的大小至少是左侧集合大小的 3 倍。
theorem doubleCounting {α β : Type*} (s : Finset α) (t : Finset β)
    (r : α → β → Prop)
    (h_left : ∀ a ∈ s, 3 ≤ #{b ∈ t | r a b})
    (h_right : ∀ b ∈ t, #{a ∈ s | r a b} ≤ 1) :
    3 * #(s) ≤ #(t) := by
  calc 3 * #(s)
      -- 左边写成对每个 `a ∈ s` 都贡献 3。
      = ∑ a ∈ s, 3                               := by simp [mul_comm]
    -- 用左侧假设：每个 `a` 至少关联 3 个 `b`。
    _ ≤ ∑ a ∈ s, #({b ∈ t | r a b})              := sum_le_sum h_left
    -- 关联数写成指示函数求和。
    _ = ∑ a ∈ s, ∑ b ∈ t, if r a b then 1 else 0 := by simp
    -- 交换求和顺序，这是 double counting 的核心。
    _ = ∑ b ∈ t, ∑ a ∈ s, if r a b then 1 else 0 := sum_comm
    -- 再把内层求和重新识别成右侧纤维的基数。
    _ = ∑ b ∈ t, #({a ∈ s | r a b})              := by simp
    -- 用右侧假设：每个 `b` 最多被一个 `a` 关联。
    _ ≤ ∑ b ∈ t, 1                               := sum_le_sum h_right
    -- 对 `t` 中每个元素求和 1，就是 `#t`。
    _ ≤ #(t)                                     := by simp

-- 一个纯自然数算术引理：如果两个不同数除以 2 相同，则它们相差 1。
example (m k : ℕ) (h : m ≠ k) (h' : m / 2 = k / 2) : m = k + 1 ∨ k = m + 1 := by omega

-- 鸽巢原理应用：从 `2n` 个自然数位置中取 `n+1` 个，存在两个互质数。
example {n : ℕ} (A : Finset ℕ)
    (hA : #(A) = n + 1)
    (hA' : A ⊆ range (2 * n)) :
    ∃ m ∈ A, ∃ k ∈ A, Nat.Coprime m k := by
  -- 先按 `u / 2` 把 `A` 分到 `n` 个盒子里；元素数是 `n+1`，所以某个盒子至少有两个元素。
  have : ∃ t ∈ range n, 1 < #({u ∈ A | u / 2 = t}) := by
    apply exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    · sorry
    · sorry
  rcases this with ⟨t, ht, ht'⟩
  -- 展开“某个 fiber 至少有两个元素”的信息。
  simp only [one_lt_card, mem_filter] at ht'
  sorry
