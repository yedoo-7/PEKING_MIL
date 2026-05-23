import Mathlib.Data.Set.Lattice
import Mathlib.Data.Nat.Prime.Basic
import MIL.Common

section
variable {α : Type*}
variable (s t u : Set α)
open Set

-- `Set α` 本质上是谓词 `α → Prop`；`s ⊆ t` 就是 `∀ x, x ∈ s → x ∈ t`。
example (h : s ⊆ t) : s ∩ u ⊆ t ∩ u := by
  -- 展开集合包含和交集的定义后，目标变成普通命题逻辑。
  rw [subset_def, inter_def, inter_def]
  rw [subset_def] at h
  simp only [mem_setOf]
  rintro x ⟨xs, xu⟩
  exact ⟨h _ xs, xu⟩

-- 常用做法：只展开成员关系，而不是展开到最底层的 `setOf`。
example (h : s ⊆ t) : s ∩ u ⊆ t ∩ u := by
  simp only [subset_def, mem_inter_iff] at *
  rintro x ⟨xs, xu⟩
  exact ⟨h _ xs, xu⟩

-- 更自然的写法：直接把包含关系看成函数，输入 `x ∈ s ∩ u`。
example (h : s ⊆ t) : s ∩ u ⊆ t ∩ u := by
  intro x xsu
  exact ⟨h xsu.1, xsu.2⟩

-- 同一个证明也可以直接写成 lambda term。
example (h : s ⊆ t) : s ∩ u ⊆ t ∩ u :=
  fun _x ⟨xs, xu⟩ ↦ ⟨h xs, xu⟩

-- 分配律的一边：成员关系展开后是 `xs ∧ (xt ∨ xu) → ...`。
example : s ∩ (t ∪ u) ⊆ s ∩ t ∪ s ∩ u := by
  intro x hx
  have xs : x ∈ s := hx.1
  have xtu : x ∈ t ∪ u := hx.2
  rcases xtu with xt | xu
  · left
    show x ∈ s ∩ t
    exact ⟨xs, xt⟩
  · right
    show x ∈ s ∩ u
    exact ⟨xs, xu⟩

-- `rintro x ⟨xs, xt | xu⟩` 同时引入变量、拆交集、拆并集。
example : s ∩ (t ∪ u) ⊆ s ∩ t ∪ s ∩ u := by
  rintro x ⟨xs, xt | xu⟩
  · left; exact ⟨xs, xt⟩
  · right; exact ⟨xs, xu⟩

-- 反向包含关系留作练习。
example : s ∩ t ∪ s ∩ u ⊆ s ∩ (t ∪ u) := by
  sorry

-- 差集 `s \ t` 的成员关系是 `x ∈ s ∧ x ∉ t`。
example : (s \ t) \ u ⊆ s \ (t ∪ u) := by
  intro x xstu
  have xs : x ∈ s := xstu.1.1
  have xnt : x ∉ t := xstu.1.2
  have xnu : x ∉ u := xstu.2
  constructor
  · exact xs
  intro xtu
  -- x ∈ t ∨ x ∈ u
  rcases xtu with xt | xu
  · show False; exact xnt xt
  · show False; exact xnu xu

-- 更短的证明：一次性拆开所有逻辑结构。
example : (s \ t) \ u ⊆ s \ (t ∪ u) := by
  rintro x ⟨⟨xs, xnt⟩, xnu⟩
  use xs
  rintro (xt | xu) <;> contradiction

-- 差集恒等式的另一个方向。
example : s \ (t ∪ u) ⊆ (s \ t) \ u := by
  sorry

-- 证明集合相等的标准方法是 `ext x`：转成任意元素的成员关系等价。
example : s ∩ t = t ∩ s := by
  ext x
  simp only [mem_inter_iff]
  constructor
  · rintro ⟨xs, xt⟩; exact ⟨xt, xs⟩
  · rintro ⟨xt, xs⟩; exact ⟨xs, xt⟩

example : s ∩ t = t ∩ s :=
  Set.ext fun _x ↦ ⟨fun ⟨xs, xt⟩ ↦ ⟨xt, xs⟩, fun ⟨xt, xs⟩ ↦ ⟨xs, xt⟩⟩

-- `simp [and_comm]` 可以直接处理交集交换律对应的逻辑命题。
example : s ∩ t = t ∩ s := by ext x; simp [and_comm]

-- 也可以用双向包含 `Subset.antisymm` 证明集合相等。
example : s ∩ t = t ∩ s := by
  apply Subset.antisymm
  · rintro x ⟨xs, xt⟩; exact ⟨xt, xs⟩
  · rintro x ⟨xt, xs⟩; exact ⟨xs, xt⟩

example : s ∩ t = t ∩ s :=
    Subset.antisymm sorry sorry

-- 吸收律：`s ∩ (s ∪ t) = s`。
example : s ∩ (s ∪ t) = s := by
  sorry

-- 另一个吸收律：`s ∪ (s ∩ t) = s`。
example : s ∪ s ∩ t = s := by
  sorry

-- 加回被删去的部分后，得到 `s ∪ t`。
example : s \ t ∪ t = s ∪ t := by
  sorry

-- 对称差的集合表达式。
example : s \ t ∪ t \ s = (s ∪ t) \ (s ∩ t) := by
  sorry

-- 集合可以用 set-builder notation 定义。
def evens : Set ℕ :=
  { n | Even n }

def odds : Set ℕ :=
  { n | ¬Even n }

-- 偶数和非偶数的并集是全集；这里需要经典排中律。
example : evens ∪ odds = univ := by
  rw [evens, odds]
  ext n
  simp [-Nat.not_even_iff_odd]
  apply Classical.em

-- 空集没有元素。
example (x : ℕ) (h : x ∈ (∅ : Set ℕ)) : False :=
  h

-- 全集包含所有元素。
example (x : ℕ) : x ∈ (univ : Set ℕ) :=
  trivial

-- 大于 2 的素数都是奇数。
example : { n | Nat.Prime n } ∩ { n | n > 2 } ⊆ { n | ¬Even n } := by
  sorry

-- `Prime` 和 `Nat.Prime` 是相关但不同命名空间下的素数谓词。
#print Prime

#print Nat.Prime

-- Mathlib 中有定理连接这两个版本。
example (n : ℕ) : Prime n ↔ Nat.Prime n :=
  Nat.prime_iff.symm

example (n : ℕ) (h : Prime n) : Nat.Prime n := by
  rw [Nat.prime_iff]
  exact h

example (n : ℕ) (h : Prime n) : Nat.Prime n := by
  rwa [Nat.prime_iff]

end

section

variable (s t : Set ℕ)

-- 对集合中所有元素的命题，可以把多个性质合并成一个合取性质。
example (h₀ : ∀ x ∈ s, ¬Even x) (h₁ : ∀ x ∈ s, Prime x) : ∀ x ∈ s, ¬Even x ∧ Prime x := by
  intro x xs
  constructor
  · apply h₀ x xs
  apply h₁ x xs

-- 从存在一个满足更强性质的元素，可以推出存在一个满足较弱性质的元素。
example (h : ∃ x ∈ s, ¬Even x ∧ Prime x) : ∃ x ∈ s, Prime x := by
  rcases h with ⟨x, xs, _, prime_x⟩
  use x, xs

section
variable (ssubt : s ⊆ t)

-- 若 `s ⊆ t`，则 `t` 上的全称性质可以限制到 `s`。
example (h₀ : ∀ x ∈ t, ¬Even x) (h₁ : ∀ x ∈ t, Prime x) : ∀ x ∈ s, ¬Even x ∧ Prime x := by
  sorry

-- 若在 `s` 中存在元素，且 `s ⊆ t`，则同一个元素也在 `t` 中。
example (h : ∃ x ∈ s, ¬Even x ∧ Prime x) : ∃ x ∈ t, Prime x := by
  sorry

end

end

section
variable {α I : Type*}
variable (A B : I → Set α)
variable (s : Set α)

open Set

-- `⋃ i, A i` 是 indexed union；成员关系是存在某个指标 `i`。
example : (s ∩ ⋃ i, A i) = ⋃ i, A i ∩ s := by
  ext x
  simp only [mem_inter_iff, mem_iUnion]
  constructor
  · rintro ⟨xs, ⟨i, xAi⟩⟩
    exact ⟨i, xAi, xs⟩
  rintro ⟨i, xAi, xs⟩
  exact ⟨xs, ⟨i, xAi⟩⟩

-- `⋂ i, A i` 是 indexed intersection；成员关系是对所有指标 `i` 都成立。
example : (⋂ i, A i ∩ B i) = (⋂ i, A i) ∩ ⋂ i, B i := by
  ext x
  simp only [mem_inter_iff, mem_iInter]
  constructor
  · intro h
    constructor
    · intro i
      exact (h i).1
    intro i
    exact (h i).2
  rintro ⟨h1, h2⟩ i
  constructor
  · exact h1 i
  exact h2 i


-- 并集和任意交之间的分配律方向。
example : (s ∪ ⋂ i, A i) = ⋂ i, A i ∪ s := by
  sorry

-- 素数集合。
def primes : Set ℕ :=
  { x | Nat.Prime x }

-- 双重 indexed union：`⋃ p ∈ primes, ...` 的成员关系是存在 `p ∈ primes`。
example : (⋃ p ∈ primes, { x | p ^ 2 ∣ x }) = { x | ∃ p ∈ primes, p ^ 2 ∣ x } :=by
  ext
  rw [mem_iUnion₂]
  simp

-- 这里 `simp` 已经知道如何展开 indexed union 的成员关系。
example : (⋃ p ∈ primes, { x | p ^ 2 ∣ x }) = { x | ∃ p ∈ primes, p ^ 2 ∣ x } := by
  ext
  simp

-- 如果一个数不被任何素数整除，则它只能是 1。
example : (⋂ p ∈ primes, { x | ¬p ∣ x }) ⊆ { x | x = 1 } := by
  intro x
  -- `contrapose!` 把目标转成：若 `x ≠ 1`，则存在素数整除 `x`。
  contrapose!
  simp
  apply Nat.exists_prime_and_dvd

-- 每个自然数都不超过某个素数。
example : (⋃ p ∈ primes, { x | x ≤ p }) = univ := by
  sorry

end

section

open Set

variable {α : Type*} (s : Set (Set α))

-- `⋃₀ s` 是集合族 `s : Set (Set α)` 的并，也叫 sUnion。
example : ⋃₀ s = ⋃ t ∈ s, t := by
  ext x
  rw [mem_iUnion₂]
  simp

-- `⋂₀ s` 是集合族的交，也叫 sInter。
example : ⋂₀ s = ⋂ t ∈ s, t := by
  ext x
  rw [mem_iInter₂]
  rfl

end
