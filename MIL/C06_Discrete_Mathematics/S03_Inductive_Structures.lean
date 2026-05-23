import Mathlib.Tactic

namespace MyListSpace

-- 一个最小版本的列表类型：空列表，或在一个列表前加一个元素。
inductive List (α : Type*) where
  | nil  : List α
  | cons : α → List α → List α

end MyListSpace

namespace MyListSpace2

-- `append` 对第一个列表做递归：空列表时返回第二个列表，`cons` 时递归拼接尾部。
def append {α : Type*} : List α → List α → List α
  | [],      bs => bs
  | a :: as, bs => a :: (append as bs)

-- `map` 对列表结构递归，把函数逐项作用到每个元素。
def map {α β : Type*} (f : α → β) : List α → List β
  | []      => []
  | a :: as => f a :: map f as

-- `#eval` 用具体列表检查递归定义的计算行为。
#eval append [1, 2, 3] [4, 5, 6]
#eval map (fun n => n^2) [1, 2, 3, 4, 5]

-- 这些定理都是定义等式，`rfl` 能证明它们，因为递归定义会按构造子规约。
theorem nil_append {α : Type*} (as : List α) : append [] as = as := rfl

theorem cons_append {α : Type*} (a : α) (as : List α) (bs : List α) :
    append (a :: as) bs = a :: (append as bs) := rfl

theorem map_nil {α β : Type*} (f : α → β) : map f [] = [] := rfl

theorem map_cons {α β : Type*} (f : α → β) (a : α) (as : List α) :
    map f (a :: as) = f a :: map f as := rfl

end MyListSpace2

namespace MyListSpace3

-- 这一段使用 Lean/Mathlib 已有的 `List`，而不是前面自定义的 `MyListSpace.List`。
variable {α β γ : Type*}
variable (as bs cs : List α)
variable (a b c : α)

open List

-- 方程式风格证明：对列表的两个构造子分别证明。
theorem append_nil : ∀ as : List α, as ++ [] = as
  | [] => rfl
  | a :: as => by rw [cons_append, append_nil as]

-- 递归调用 `map_map f g as` 在证明中就是尾部列表的归纳假设。
theorem map_map (f : α → β) (g : β → γ) :
    ∀ as : List α, map g (map f as) = map (g ∘ f) as
  | [] => rfl
  | a :: as => by rw [map_cons, map_cons, map_cons, map_map f g as]; rfl

-- `induction'` tactic 显式产生空列表分支和 `cons` 分支。
theorem append_nil' : as ++ [] = as := by
  induction' as with a as ih
  . rfl
  -- `ih : as ++ [] = as` 是尾部列表的归纳假设。
  . rw [cons_append, ih]

theorem map_map' (f : α → β) (g : β → γ) (as : List α) :
    map g (map f as) = map (g ∘ f) as := by
  induction' as with a as ih
  . rfl
  -- `simp [map, ih]` 展开 `map` 的递归定义，并使用归纳假设。
  . simp [map, ih]

-- 后面的 `reverse` 相关结果留作递归定义和归纳证明练习。
def reverse : List α → List α := sorry

def reverse' : List α → List α
  | [] => []
  | a :: as  => (reverse' as) ++ [a]

theorem reverse_append (as bs : List α) : reverse (as ++ bs) = reverse bs ++ reverse as := by
  sorry

theorem reverse_reverse (as : List α) : reverse (reverse as) = as := by sorry

end MyListSpace3

-- 二叉树也是典型的 inductive 结构：空树，或由左右子树组成的节点。
inductive BinTree where
  | empty : BinTree
  | node  : BinTree → BinTree → BinTree

namespace BinTree

-- `size` 计算节点数。
def size : BinTree → ℕ
  | empty    => 0
  | node l r => size l + size r + 1

-- `depth` 计算树高。
def depth : BinTree → ℕ
  | empty    => 0
  | node l r => max (depth l) (depth r) + 1

-- 一个深度为 `d` 的二叉树最多有 `2^d - 1` 个节点。
theorem size_le : ∀ t : BinTree, size t ≤ 2^depth t - 1
  | empty    => Nat.zero_le _
  | node l r => by
    simp only [depth, size]
    calc l.size + r.size + 1
      -- 对左右子树分别使用归纳假设。
      ≤ (2^l.depth - 1) + (2^r.depth - 1) + 1 := by
          gcongr <;> apply size_le
    -- 左右子树的深度都不超过二者的最大值。
    _ ≤ (2 ^ max l.depth r.depth - 1) + (2 ^ max l.depth r.depth - 1) + 1 := by
          gcongr <;> simp
    -- 剩下的是自然数算术。
    _ ≤ 2 ^ (max l.depth r.depth + 1) - 1 := by
          have : 0 < 2 ^ max l.depth r.depth := by simp
          omega

-- 树高不超过节点数，也是结构归纳证明。
theorem depth_le_size : ∀ t : BinTree, depth t ≤ size t := by sorry

-- `flip` 应当交换每个节点的左右子树。
def flip : BinTree → BinTree := sorry

def flip' : BinTree → BinTree
  | empty => empty
  | node l r => node (flip' r) (flip' l)

-- 具体例子用来说明 `flip` 的期望计算结果。
example: flip  (node (node empty (node empty empty)) (node empty empty)) =
    node (node empty empty) (node (node empty empty) empty) := sorry

-- 翻转不改变节点数。
theorem size_flip : ∀ t, size (flip t) = size t := by sorry
end BinTree

-- `PropForm` 是命题公式的语法树：变量、假命题、合取、析取、蕴含。
inductive PropForm : Type where
  | var (n : ℕ)           : PropForm
  | fls                   : PropForm
  | conj (A B : PropForm) : PropForm
  | disj (A B : PropForm) : PropForm
  | impl (A B : PropForm) : PropForm
namespace PropForm

-- `eval A v` 在赋值 `v : ℕ → Bool` 下计算公式 `A` 的布尔值。
def eval : PropForm → (ℕ → Bool) → Bool
  | var n,    v => v n
  | fls,      _ => false
  | conj A B, v => A.eval v && B.eval v
  | disj A B, v => A.eval v || B.eval v
  | impl A B, v => ! A.eval v || B.eval v

-- `vars A` 收集公式 `A` 中出现的变量。
def vars : PropForm → Finset ℕ
  | var n    => {n}
  | fls      => ∅
  | conj A B => A.vars ∪ B.vars
  | disj A B => A.vars ∪ B.vars
  | impl A B => A.vars ∪ B.vars

-- 如果两个赋值在 `A.vars` 上相同，那么它们对 `A` 的求值相同。
theorem eval_eq_eval : ∀ (A : PropForm) (v1 v2 : ℕ → Bool),
    (∀ n ∈ A.vars, v1 n = v2 n) → A.eval v1 = A.eval v2
  | var n, v1, v2, h    => by simp_all [vars, eval]
  | fls, v1, v2, h      => by simp_all [eval]
  | conj A B, v1, v2, h => by
      -- 合取情况分别对左右子公式使用归纳假设。
      simp_all [vars, eval, eval_eq_eval A v1 v2, eval_eq_eval B v1 v2]
  | disj A B, v1, v2, h => by
      simp_all [vars, eval, eval_eq_eval A v1 v2, eval_eq_eval B v1 v2]
  | impl A B, v1, v2, h => by
      simp_all [vars, eval, eval_eq_eval A v1 v2, eval_eq_eval B v1 v2]

-- 同一个结论也可以用 `cases A` 让 tactic 产生所有构造子分支。
theorem eval_eq_eval' (A : PropForm) (v1 v2 : ℕ → Bool) (h : ∀ n ∈ A.vars, v1 n = v2 n) :
    A.eval v1 = A.eval v2 := by
  cases A <;> simp_all [eval, vars, fun A => eval_eq_eval' A v1 v2]

-- `subst A n C` 表示把公式 `A` 中变量 `n` 的出现替换成公式 `C`。
def subst : PropForm → ℕ → PropForm → PropForm
  | var n,    m, C => if n = m then C else var n
  | fls,      _, _ => fls
  | conj A B, m, C => conj (A.subst m C) (B.subst m C)
  | disj A B, m, C => disj (A.subst m C) (B.subst m C)
  | impl A B, m, C => impl (A.subst m C) (B.subst m C)

-- 如果变量 `n` 不出现在 `A` 中，那么替换 `n` 不会改变公式。
theorem subst_eq_of_not_mem_vars :
    ∀ (A : PropForm) (n : ℕ) (C : PropForm), n ∉ A.vars → A.subst n C = A := sorry

-- 替换公式再求值，等价于先修改赋值再对原公式求值。
theorem subst_eval_eq : ∀ (A : PropForm) (n : ℕ) (C : PropForm) (v : ℕ → Bool),
  (A.subst n C).eval v = A.eval (fun m => if m = n then C.eval v else v m) := sorry

end PropForm
