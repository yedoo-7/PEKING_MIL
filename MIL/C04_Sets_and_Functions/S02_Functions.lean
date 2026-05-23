import MIL.Common
import Mathlib.Data.Set.Lattice
import Mathlib.Data.Set.Function
import Mathlib.Analysis.SpecialFunctions.Log.Basic

section

variable {α β : Type*}
variable (f : α → β)
variable (s t : Set α)
variable (u v : Set β)

open Function
open Set

-- 原像 `f ⁻¹' u` 的成员关系是 `f x ∈ u`，所以原像保持交集是定义等式。
example : f ⁻¹' (u ∩ v) = f ⁻¹' u ∩ f ⁻¹' v := by
  ext
  rfl

-- 像 `f '' s` 的成员关系是“存在原像点”：`∃ x ∈ s, f x = y`。
example : f '' (s ∪ t) = f '' s ∪ f '' t := by
  ext y; constructor
  · rintro ⟨x, xs | xt, rfl⟩
    · left
      use x, xs
    right
    use x, xt
  rintro (⟨x, xs, rfl⟩ | ⟨x, xt, rfl⟩)
  · use x, Or.inl xs
  use x, Or.inr xt

-- 每个 `x ∈ s` 都给出 `f x ∈ f '' s`，所以 `s` 包含在像的原像中。
example : s ⊆ f ⁻¹' (f '' s) := by
  intro x xs
  show f x ∈ f '' s
  use x, xs

-- 像和原像之间的基本 Galois connection：`f '' s ⊆ v` 等价于 `s ⊆ f ⁻¹' v`。
example : f '' s ⊆ v ↔ s ⊆ f ⁻¹' v := by
  sorry

-- 如果 `f` 单射，那么 `f x ∈ f '' s` 可以推出原来的 `x ∈ s`。
example (h : Injective f) : f ⁻¹' (f '' s) ⊆ s := by
  sorry

-- 从 `f '' (f ⁻¹' u)` 出来的点一定在 `u` 中。
example : f '' (f ⁻¹' u) ⊆ u := by
  sorry

-- 如果 `f` 满射，那么每个 `u` 中的点都有原像，因此反向包含也成立。
example (h : Surjective f) : u ⊆ f '' (f ⁻¹' u) := by
  sorry

-- 像保持包含关系。
example (h : s ⊆ t) : f '' s ⊆ f '' t := by
  sorry

-- 原像也保持包含关系。
example (h : u ⊆ v) : f ⁻¹' u ⊆ f ⁻¹' v := by
  sorry

-- 原像保持并集，和保持交集一样是逐点逻辑。
example : f ⁻¹' (u ∪ v) = f ⁻¹' u ∪ f ⁻¹' v := by
  sorry

-- 像一般只把交集送进交集；反向需要单射。
example : f '' (s ∩ t) ⊆ f '' s ∩ f '' t := by
  sorry

-- 单射保证同一个像点的两个原像相等，因此能得到反向包含。
example (h : Injective f) : f '' s ∩ f '' t ⊆ f '' (s ∩ t) := by
  sorry

-- 这个包含方向一般对任意函数成立；处理差集时要追踪“不在”的信息。
example : f '' s \ f '' t ⊆ f '' (s \ t) := by
  sorry

-- 原像和差集相容：成员关系展开后是同一个命题结构。
example : f ⁻¹' u \ f ⁻¹' v ⊆ f ⁻¹' (u \ v) := by
  sorry

-- 像与目标集合相交，可以拉回到定义域中与原像相交。
example : f '' s ∩ v = f '' (s ∩ f ⁻¹' v) := by
  sorry

-- 下面几个例子继续练习像、原像、交并之间的包含关系。
example : f '' (s ∩ f ⁻¹' u) ⊆ f '' s ∩ u := by
  sorry

example : s ∩ f ⁻¹' u ⊆ f ⁻¹' (f '' s ∩ u) := by
  sorry

example : s ∪ f ⁻¹' u ⊆ f ⁻¹' (f '' s ∪ u) := by
  sorry

variable {I : Type*} (A : I → Set α) (B : I → Set β)

-- 像保持任意并：元素属于左边等价于来自某个 `A i`。
example : (f '' ⋃ i, A i) = ⋃ i, f '' A i := by
  sorry

-- 像对任意交一般只有一个包含方向。
example : (f '' ⋂ i, A i) ⊆ ⋂ i, f '' A i := by
  sorry

-- 若 `f` 单射，并且交族非空地由指定 `i` 锚定，才可把交中的像点拉回同一个原像。
example (i : I) (injf : Injective f) : (⋂ i, f '' A i) ⊆ f '' ⋂ i, A i := by
  sorry

-- 原像保持任意并。
example : (f ⁻¹' ⋃ i, B i) = ⋃ i, f ⁻¹' B i := by
  sorry

-- 原像保持任意交。
example : (f ⁻¹' ⋂ i, B i) = ⋂ i, f ⁻¹' B i := by
  sorry

-- `InjOn f s` 是 `f` 在集合 `s` 上单射的谓词。
example : InjOn f s ↔ ∀ x₁ ∈ s, ∀ x₂ ∈ s, f x₁ = f x₂ → x₁ = x₂ :=
  Iff.refl _

end

section

open Set Real

-- `log` 在正实数上单射；证明用 `exp_log` 把 `x` 和 `y` 写成 `exp (log x)`。
example : InjOn log { x | x > 0 } := by
  intro x xpos y ypos e
  calc
    x = exp (log x) := by rw [exp_log xpos]
    _ = exp (log y) := by rw [e]
    _ = y := by rw [exp_log ypos]


-- `exp` 的值域正好是正实数集合。
example : range exp = { y | y > 0 } := by
  ext y; constructor
  · rintro ⟨x, rfl⟩
    apply exp_pos
  intro ypos
  use log y
  rw [exp_log ypos]

-- 后面几个例子是平方根和平方函数在非负实数上的像与单射性。
example : InjOn sqrt { x | x ≥ 0 } := by
  sorry

example : InjOn (fun x ↦ x ^ 2) { x : ℝ | x ≥ 0 } := by
  sorry

example : sqrt '' { x | x ≥ 0 } = { y | y ≥ 0 } := by
  sorry

example : (range fun x ↦ x ^ 2) = { y : ℝ | y ≥ 0 } := by
  sorry

end

section
variable {α β : Type*} [Inhabited α]

-- `[Inhabited α]` 提供一个默认元素，类型为 `α`。
#check (default : α)

variable (P : α → Prop) (h : ∃ x, P x)

-- `Classical.choose h` 从存在性命题中选出一个见证。
#check Classical.choose h

-- `Classical.choose_spec h` 证明选出的见证满足性质。
example : P (Classical.choose h) :=
  Classical.choose_spec h

noncomputable section

open Classical
-- 打开 `Classical` 后，任意命题都有可判定实例；这让下面的 `if h : ∃ x, ...` 可用。
#check Classical.propDecidable

-- 给任意函数构造一个“伪逆”：如果 `y` 有原像就选一个，否则返回默认值。
def inverse (f : α → β) : β → α := fun y : β ↦
  if h : ∃ x, f x = y then Classical.choose h else default

-- 如果 `y` 确实在 `f` 的值域中，那么 `inverse f y` 的像就是 `y`。
theorem inverse_spec {f : α → β} (y : β) (h : ∃ x, f x = y) : f (inverse f y) = y := by
  rw [inverse, dif_pos h]
  exact Classical.choose_spec h

variable (f : α → β)

open Function

-- 单射等价于这个伪逆是左逆。
example : Injective f ↔ LeftInverse (inverse f) f :=
  sorry

-- 满射等价于这个伪逆是右逆。
example : Surjective f ↔ RightInverse (inverse f) f :=
  sorry

end

section
variable {α : Type*}
open Function

-- Cantor 定理：不存在从 `α` 到 `Set α` 的满射。
theorem Cantor : ∀ f : α → Set α, ¬Surjective f := by
  intro f surjf
  -- 构造对角集合：`i ∈ S` 当且仅当 `i ∉ f i`。
  let S := { i | i ∉ f i }
  -- 若 `f` 满射，则存在 `j` 使得 `f j = S`。
  rcases surjf S with ⟨j, h⟩
  -- 对角论证：假设 `j ∈ f j`，由 `f j = S` 推出 `j ∉ f j`。
  have h₁ : j ∉ f j := by
    intro h'
    have : j ∉ f j := by rwa [h] at h'
    contradiction
  -- 由 `j ∉ f j` 得到 `j ∈ S`。
  have h₂ : j ∈ S
  sorry
  -- 再由 `f j = S` 反推出矛盾。
  have h₃ : j ∉ S
  sorry
  contradiction

-- COMMENTS: TODO: improve this
end
