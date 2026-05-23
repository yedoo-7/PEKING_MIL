import MIL.Common
import Mathlib.Topology.MetricSpace.Basic

section
-- `α` 是一个带偏序结构的类型。
variable {α : Type*} [PartialOrder α]
variable (x y z : α)

-- 查看偏序中的基本关系和定理。
#check x ≤ y
#check (le_refl x : x ≤ x)
#check (le_trans : x ≤ y → y ≤ z → x ≤ z)
#check (le_antisymm : x ≤ y → y ≤ x → x = y)


-- 严格小于也有对应的基本定理。
#check x < y
#check (lt_irrefl x : ¬ (x < x))
#check (lt_trans : x < y → y < z → x < z)
#check (lt_of_le_of_lt : x ≤ y → y < z → x < z)
#check (lt_of_lt_of_le : x < y → y ≤ z → x < z)

-- 在偏序中，严格小于等价于小于等于且不相等。
example : x < y ↔ x ≤ y ∧ x ≠ y :=
  lt_iff_le_and_ne

end

section
-- `Lattice` 提供 meet `⊓` 和 join `⊔`。
variable {α : Type*} [Lattice α]
variable (x y z : α)

-- `⊓` 可以理解为两个元素的最大下界。
#check x ⊓ y
recall inf_le_left
#check (inf_le_left : x ⊓ y ≤ x)
#check (inf_le_right : x ⊓ y ≤ y)
#check (le_inf : z ≤ x → z ≤ y → z ≤ x ⊓ y)
-- `⊔` 可以理解为两个元素的最小上界。
#check x ⊔ y
#check (le_sup_left : x ≤ x ⊔ y)
#check (le_sup_right : y ≤ x ⊔ y)
#check (sup_le : x ≤ z → y ≤ z → x ⊔ y ≤ z)

-- 练习：证明 meet 的交换律，通常用 `le_antisymm`。
example : x ⊓ y = y ⊓ x := by
  sorry

-- 练习：证明 meet 的结合律。
example : x ⊓ y ⊓ z = x ⊓ (y ⊓ z) := by
  sorry

-- 练习：证明 join 的交换律。
example : x ⊔ y = y ⊔ x := by
  sorry

-- 练习：证明 join 的结合律。
example : x ⊔ y ⊔ z = x ⊔ (y ⊔ z) := by
  sorry

-- 吸收律：meet 一个包含自己的 join，结果还是自己。
theorem absorb1 : x ⊓ (x ⊔ y) = x := by
  sorry

-- 另一条吸收律。
theorem absorb2 : x ⊔ x ⊓ y = x := by
  sorry

end

section
-- 分配格中可以使用 meet 和 join 的分配律。
variable {α : Type*} [DistribLattice α]
variable (x y z : α)

#check (inf_sup_left x y z : x ⊓ (y ⊔ z) = x ⊓ y ⊔ x ⊓ z)
#check (inf_sup_right x y z : (x ⊔ y) ⊓ z = x ⊓ z ⊔ y ⊓ z)
#check (sup_inf_left x y z : x ⊔ y ⊓ z = (x ⊔ y) ⊓ (x ⊔ z))
#check (sup_inf_right x y z : x ⊓ y ⊔ z = (x ⊔ z) ⊓ (y ⊔ z))
end

section
variable {α : Type*} [Lattice α]
variable (a b c : α)

-- 练习：把假设中的抽象恒等式应用到合适的参数上。
example (h : ∀ x y z : α, x ⊓ (y ⊔ z) = x ⊓ y ⊔ x ⊓ z) : a ⊔ b ⊓ c = (a ⊔ b) ⊓ (a ⊔ c) := by
  sorry

-- 练习：注意目标与假设中变量的位置。
example (h : ∀ x y z : α, x ⊔ y ⊓ z = (x ⊔ y) ⊓ (x ⊔ z)) : a ⊓ (b ⊔ c) = a ⊓ b ⊔ a ⊓ c := by
  sorry

end

section
-- 这里 `R` 同时有环结构、偏序结构，并且乘法与序相容。
variable {R : Type*} [Ring R] [PartialOrder R] [IsStrictOrderedRing R]
variable (a b c : R)

-- 有序环中的基本不等式定理。
#check (add_le_add_right : a ≤ b → ∀ c, c + a ≤ c + b)
#check (mul_pos : 0 < a → 0 < b → 0 < a * b)

#check (mul_nonneg : 0 ≤ a → 0 ≤ b → 0 ≤ a * b)

-- 练习：把 `a ≤ b` 转化成 `0 ≤ b - a`。
example (h : a ≤ b) : 0 ≤ b - a := by
  sorry

-- 练习：上一个命题的反方向。
example (h: 0 ≤ b - a) : a ≤ b := by
  sorry

-- 练习：非负数乘法保持不等式。
example (h : a ≤ b) (h' : 0 ≤ c) : a * c ≤ b * c := by
  sorry

end

section
-- `X` 是一个度量空间。
variable {X : Type*} [MetricSpace X]
variable (x y z : X)

-- 距离函数的基本性质。
#check (dist_self x : dist x x = 0)
#check (dist_comm x y : dist x y = dist y x)
#check (dist_triangle x y z : dist x z ≤ dist x y + dist y z)

-- 练习：距离非负是度量空间的基本性质之一。
example (x y : X) : 0 ≤ dist x y := by
  sorry

end
