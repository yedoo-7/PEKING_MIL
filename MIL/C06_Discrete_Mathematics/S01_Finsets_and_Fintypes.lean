import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Fintype.BigOperators

/-!
本节主要区分两类“有限性”：
`Finset α` 是 `α` 中某一个有限子集；`Fintype α` 是说整个类型 `α` 是有限的。
-/

section
-- `Finset` 的很多操作需要 `[DecidableEq α]`，因为内部要判断两个元素是否相等来去重。
variable {α : Type*} [DecidableEq α] (a : α) (s t : Finset α)

-- 成员关系仍然是一个命题；交集仍然是一个有限集合。
#check a ∈ s
#check s ∩ t

end

open Finset

-- 下面先在自然数的有限集合中熟悉基本运算。
variable (a b c : Finset ℕ)
variable (n : ℕ)

-- `Finset` 支持类似 `Set` 的交、并、差和空集记号。
#check a ∩ b
#check a ∪ b
#check a \ b
#check (∅ : Finset ℕ)

-- 证明 `Finset` 相等的常用方法：`ext x`，把集合相等化为逐点成员关系等价。
example : a ∩ (b ∪ c) = (a ∩ b) ∪ (a ∩ c) := by
  ext x; simp only [mem_inter, mem_union]; tauto

-- 如果库中已有对应定理，直接 `rw` 通常更短。
example : a ∩ (b ∪ c) = (a ∩ b) ∪ (a ∩ c) := by rw [inter_union_distrib_left]

-- 集合字面量 `{0, 2, 5}` 本身是通用 notation；类型标注决定这里解释为 `Finset Nat`。
#check ({0, 2, 5} : Finset Nat)

-- 这些 `#check` 展示 `{...}`、`∅`、`insert` 和成员关系背后的主要 API。
#check Finset.empty
#check Finset.empty_val
#check Finset.singleton_val
#check Finset.insert_def
#check Finset.insert_val
#check Finset.mem_singleton
#check Finset.mem_insert

-- 语法展开层面，`{0, 2, 5}` 就是从右向左用 `singleton` 和 `insert` 构造。
example : ({0, 2, 5} : Finset Nat) = insert 0 (insert 2 ({5} : Finset Nat)) :=
    rfl

-- `Finset` 的底层设计：一个无重复的 `Multiset`。
structure Finset' (α : Type*) where
  /-- The underlying multiset -/
  val : Multiset α
  /-- `val` contains no duplicates -/
  nodup : Multiset.Nodup val

-- 自己定义的 `Finset'` 没有注册对应 notation/typeclass，所以集合字面量不会自动工作。
-- #check ({0, 2, 5} : Finset' Nat)

def example1 : Finset ℕ := {0, 1, 2}

-- `Finset` 忘记顺序。
example : ({0, 1, 2} : Finset ℕ) = {1, 2, 0} := by decide

-- `Finset` 也会自动去重。
example : ({0, 1, 2} : Finset ℕ) = {0, 1, 1, 2} := by decide

-- 两元素集合的交换有专门引理。
example : ({0, 1} : Finset ℕ) = {1, 0} := by rw [Finset.pair_comm]

-- 插入重复元素不改变有限集合。
example (x : Nat) : ({x, x} : Finset ℕ) = {x} := by simp

-- `ext i` 后，目标变成关于 `i` 是否属于两边的命题逻辑。
example (x y z : Nat) : ({x, y, z, y, z, x} : Finset ℕ) = {x, y, z} := by
  ext i; simp [or_comm, or_left_comm]

-- `simp` 展开成员关系后，剩下的部分可由命题逻辑完成。
example (x y z : Nat) : ({x, y, z, y, z, x} : Finset ℕ) = {x, y, z} := by
  ext i; simp; tauto

-- 插入一个新元素再删除它，回到原集合。
example (s : Finset ℕ) (a : ℕ) (h : a ∉ s) : (insert a s |>.erase a) = s :=
  Finset.erase_insert h

-- 删除一个已有元素再插入它，也回到原集合。
example (s : Finset ℕ) (a : ℕ) (h : a ∈ s) : insert a (s.erase a) = s :=
  Finset.insert_erase h

-- 关闭 pretty-printer 的 notation 后，可以看到字面量背后的 `insert`/`singleton`。
set_option pp.notation false in
#check ({0, 1, 2} : Finset ℕ)

-- `{m ∈ s | P m}` 是有限集合上的过滤，定义上就是 `s.filter P`。
example : {m ∈ range n | Even m} = (range n).filter Even := rfl
example : {m ∈ range n | Even m ∧ m ≠ 3} = (range n).filter (fun m ↦ Even m ∧ m ≠ 3) := rfl

-- 对具体有限集合，`decide` 可以直接计算验证等式。
example : {m ∈ range 10 | Even m} = {0, 2, 4, 6, 8} := by decide

-- `image` 对每个元素取像，然后仍然得到一个去重后的 `Finset`。
#check (range 5).image (fun x ↦ x * 2)

example : (range 5).image (fun x ↦ x * 2) = {x ∈ range 10 | Even x} := by decide

section
variable (s t : Finset Nat)
-- `×ˢ` 是有限集合的笛卡尔积，不是类型乘积 `×`。
#check s ×ˢ t
-- `powerset` 的元素本身也是 `Finset`，表示所有子集组成的有限集合。
#check s.powerset

end

namespace finsets_and_fintypes
-- `fold` 是有限集合上的折叠；因为 `Finset` 无顺序，所以操作需要交换和结合。
#check Finset.fold
-- `Fintype α` 是“整个类型 `α` 有限”的 typeclass。
#check Fintype

def f (n : ℕ) : Int := (↑n)^2

-- 这里先把每个 `n` 映射到 `f n`，再用加法折叠。
#check (range 5).fold (fun x y : Int ↦ x + y) 0 f
#eval (range 5).fold (fun x y : Int ↦ x + y) 0 f

-- 大求和、大乘积是 `Finset` 上折叠的常用记号。
#check ∑ i ∈ range 5, i^2
#check ∏ i ∈ range 5, i + 1

#print Finset.sum

variable (g : Nat → Finset Int)

-- `biUnion` 是有限并：对有限多个输入分别取集合，再合并。
#check (range 5).biUnion g

end finsets_and_fintypes

-- `Finset.induction` 是有限集合的归纳原理：空集，和插入一个新元素。
#check Finset.induction

-- 对有限集合做归纳时，插入分支会带有 `a ∉ s`，保证不会重复。
example {α : Type*} [DecidableEq α] (f : α → ℕ)  (s : Finset α) (h : ∀ x ∈ s, f x ≠ 0) :
    ∏ x ∈ s, f x ≠ 0 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s anins ih =>
    rw [prod_insert anins]
    apply mul_ne_zero
    · apply h; apply mem_insert_self
    apply ih
    intros x xs
    exact h x (mem_insert_of_mem xs)

-- 从非空有限集合中选一个元素使用经典选择，所以是 `noncomputable`。
noncomputable example (s : Finset ℕ) (h : s.Nonempty) : ℕ := Classical.choose h

-- `choose_spec` 说明选出的元素确实属于这个非空有限集合。
example (s : Finset ℕ) (h : s.Nonempty) : Classical.choose h ∈ s := Classical.choose_spec h

-- `toList` 给一个列表表示；由于 `Finset` 本身无顺序，这个选择也是非计算性的。
noncomputable example (s : Finset ℕ) : List ℕ := s.toList

-- 转成列表不改变成员关系。
example (s : Finset ℕ) (a : ℕ) : a ∈ s.toList ↔ a ∈ s := mem_toList

-- `min`/`max` 允许空集，结果在 `WithTop`/`WithBot` 中；带撇号版本要求非空。
#check Finset.min
#check Finset.min'
#check Finset.max
#check Finset.max'
#check Finset.inf
#check Finset.inf'
#check Finset.sup
#check Finset.sup'

-- `Finset.Nonempty s` 本质是 `∃ x, x ∈ s`。
example : Finset.Nonempty {2, 6, 7} := ⟨6, by trivial⟩
example : Finset.min' {2, 6, 7} ⟨6, by trivial⟩ = 2 := by trivial

-- `card` 是有限集合的元素个数。
#check Finset.card

#eval (range 5).card

-- `#s` 是 `s.card` 的 notation。
example (s : Finset ℕ) : s.card = #s := by rfl

-- 基数也可以写成对每个元素求和 `1`。
example (s : Finset ℕ) : s.card = ∑ _i ∈ s, 1 := by rw [card_eq_sum_ones]

example (s : Finset ℕ) : s.card = ∑ _i ∈ s, 1 := by simp

section
-- 有 `[Fintype α]` 时，Lean 知道整个类型 `α` 可以枚举。
variable {α : Type*} [Fintype α]

-- `Finset.univ` 是由 `α` 的所有元素组成的有限集合。
example : ∀ x : α, x ∈ Finset.univ := by
  intro x; exact mem_univ x

-- 类型的基数就是全集这个 `Finset` 的基数。
example : Fintype.card α = (Finset.univ : Finset α).card := rfl
end

-- `Fin n` 是标准的 `n` 元类型。
example : Fintype.card (Fin 5) = 5 := by simp
-- 有限类型的乘积仍是有限类型，基数相乘。
example : Fintype.card ((Fin 5) × (Fin 3)) = 15 := by simp

section
variable (s : Finset ℕ)

-- 一个 `Finset` 可以看成 subtype：所有满足 `x ∈ s` 的元素。
example : (↑s : Type) = {x : ℕ // x ∈ s} := rfl
-- 这个 subtype 的元素个数等于原有限集合的基数。
example : Fintype.card ↑s = s.card := by simp

#check Finite
end
