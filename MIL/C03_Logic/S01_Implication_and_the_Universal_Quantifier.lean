import MIL.Common
import Mathlib.Data.Real.Basic

namespace C03S01

-- + : Nat × Nat → Nat
--     (a, b)   ↦ a + b

--  curry 化
-- + : Nat → (Nat → Nat)

-- h : (x : ℝ) → (0 ≤ x → |x| = x)
-- h : ∀ x : ℝ, 0 ≤ x → |x| = x

-- `∀ x : ℝ, 0 ≤ x → |x| = x` 是一个命题，也是一串依赖函数类型。
-- 读法：给定 `x : ℝ`，再给定 `0 ≤ x` 的证明，返回 `|x| = x` 的证明。
#check ∀ x : ℝ, ∀ (_ : 0 ≤ x) , |x| = x
#check ∀ x : ℝ, 0 ≤ x → |x| = x
#check Π x : ℝ, 0 ≤ x → |x| = x


variable (z : ℝ)

#check |z| = z
#check Π _ : 0 ≤ z, |z| = z
#check Π _ : 0 ≤ z, Type
#check (fun x => x + 1 : Nat → Nat)
#check Type → Type
#check Prop → Prop
#check 0 ≤ z → |z| = z
#check ∀ _ : 0 ≤ z, |z| = z

-- 整个全称命题本身的类型是 `Prop`。
#check ((∀ x : ℝ, 0 ≤ x → |x| = x) : Prop)

-- `|x| = x : Prop` 只是给结论做类型标注，说明它是一个命题。
#check ∀ x : ℝ, 0 ≤ x → (|x| = x : Prop)

-- `(h : 0 ≤ x) → ...` 是带名字的 binder；`h` 是一个证明变量。
#check ∀ x : ℝ, (h : 0 ≤ x) → (|x| = x : Prop)

-- 注意：`(_ : |x| = x)` 若出现在结果位置，会被理解为要填一个证明 term，而不是 binder。
-- #check ∀ x : ℝ, (h : 0 ≤ x) → (_ : |x| = x)

#check ∀ x : ℝ, (h : 0 ≤ x) → (|x| = x)
#check ∀ x : ℝ, (h : (0 ≤ x : Prop)) → (|x| = x : Prop)
#check ∀ x : ℝ, Type
#check fun x : ℝ => (1 : Real)
-- `Π` 是 dependent function type；`∀` 在 Lean 中本质上就是 `Π` 的命题版本。
#check Π x : ℝ, 0 ≤ x → |x| = x
#check ((Π x : ℝ, 0 ≤ x → |x| = x) : Prop)

-- 对比：`Sigma` 是 dependent pair type，属于数据层；`Exists` 是命题层的存在量词。
#check Sigma
#check PSigma
#check Exists
#check (Σ n : ℕ, Fin n)
#check (∃ n : ℕ, n = n)

-- #check (α : Type*) → (x : α) →  (0 ≤ x : Prop) → (|x| = x : Prop)

example : ∀ x : ℝ, (_ : 0 ≤ x) → (|x| = x : Prop) := by
  -- 消除左箭头
  intro x hx
  exact abs_of_nonneg hx

#check (fun _a _b => 1 : Nat → Nat → Nat)

-- (x : ℝ) → (_ : 0 ≤ x) → (|x| = x : Prop)
example : ∀ x : ℝ, (_ : 0 ≤ x) → (|x| = x : Prop) :=
  -- 消除左箭头
  fun x =>
    -- (_ : 0 ≤ x) → (|x| = x : Prop)
    fun hx => abs_of_nonneg hx
    -- |x| = x

example : ∀ x : ℝ, (_ : 0 ≤ x) → (|x| = x : Prop) :=
  fun _ hx => abs_of_nonneg hx

-- 证明全称命题/蕴含命题，就是连续 `intro` 参数并构造结论。
example : ∀ x : ℝ, (_ : 0 ≤ x) → (|x| = x : Prop) := by
  intro x h
  exact abs_of_nonneg h

-- 这个例子里的 `(h : Prop := 0 ≤ x)` 是默认参数写法，不是“`0 ≤ x` 的证明”。
-- 它把 `h` 当作一个命题变量，默认值是命题 `0 ≤ x`。
example : ∀ x : ℝ, (h : Prop := 0 ≤ x) → (|x| = x : Prop) := by
  intro x h
  sorry
-- #check (((x : ℝ) → (0 ≤ x : Prop) → (|x| = x : Prop)) : ( ℝ → Prop → Prop))

-- #check (((x : ℝ) → (0 ≤ 1 : Prop) → (1 = 1 : Prop)) : ( ℝ → Prop → Prop))

#check (fun x (_ : Prop) => (|x| = x : Prop) :  ℝ → Prop → Prop)

-- 非依赖函数类型的例子：给一个 `Nat`，返回一个 `Nat`。
#check Π (_ : Nat), Nat

-- 多个全称变量和多个蕴含会被 curry 成一长串函数参数。
#check ∀ x y ε : ℝ, 0 < ε → ε ≤ 1 → |x| < ε → |y| < ε → |x * y| < ε

#check ∀ x y ε : ℝ, 0 < ε → ε ≤ 1 →
  |x| < ε → |y| < ε → |x * y| < ε

#check (x y ε : ℝ) →  0 < ε → ε ≤ 1 →
  |x| < ε → |y| < ε → |x * y| < ε

theorem my_lemmano (x y ε : ℝ) (h0 : 0 < ε) (h1 : ε ≤ 1)
  (h2 : |x| < ε) (h3 : |y| < ε) : |x * y| < ε :=
  sorry
#check my_lemmano
theorem my_lemma : ∀ x y ε : ℝ, 0 < ε → ε ≤ 1 → |x| < ε → |y| < ε → |x * y| < ε := by
  intro x y ε h0 h1 h2 h3
  sorry
#check my_lemma
section
variable (a b δ : ℝ)
variable (h₀ : 0 < δ) (h₁ : δ ≤ 1)
variable (ha : |a| < δ) (hb : |b| < δ)

-- 应用一个全称定理，就是像函数一样逐个传参数。
#check my_lemma a b δ
#check my_lemma a b δ h₀ h₁
#check my_lemma a b δ h₀ h₁ ha hb

end

-- 花括号 `{x y ε : ℝ}` 表示隐式参数；Lean 会从后面的证明参数中推断它们。
theorem my_lemma2 : ∀ {x y ε : ℝ}, 0 < ε → ε ≤ 1 → |x| < ε → |y| < ε → |x * y| < ε :=
  sorry

section
variable (a b δ : ℝ)
variable (h₀ : 0 < δ) (h₁ : δ ≤ 1)
variable (ha : |a| < δ) (hb : |b| < δ)

-- 由于 `x y ε` 是隐式参数，这里只需要给四个证明参数。
#check my_lemma2 h₀ h₁ ha hb

end

-- `intro x y ε epos ...` 同时引入隐式参数和显式证明参数。
theorem my_lemma3 :
    ∀ {x y ε : ℝ}, 0 < ε → ε ≤ 1 → |x| < ε → |y| < ε → |x * y| < ε := by
  intro x y ε epos ele1 xlt ylt
  sorry

-- `calc` 适合写链式等式/不等式证明。
theorem my_lemma4 :
    ∀ {x y ε : ℝ}, 0 < ε → ε ≤ 1 → |x| < ε → |y| < ε → |x * y| < ε := by
  intro x y ε epos ele1 xlt ylt
  calc
    |x * y| = |x| * |y| := sorry
    _ ≤ |x| * ε := sorry
    _ < 1 * ε := sorry
    _ = ε := sorry

-- 函数上界：`a` 是函数 `f` 的上界，意思是每个 `x` 都有 `f x ≤ a`。
def FnUb (f : ℝ → ℝ) (a : ℝ) : Prop :=
  ∀ x, f x ≤ a

#print FnUb

-- def FnUb' (f : ℝ → ℝ) (a : ℝ) : Prop :=
--   (x : ℝ) → f x ≤ a
-- #print FnUb'
-- 函数下界：`a` 是函数 `f` 的下界，意思是每个 `x` 都有 `a ≤ f x`。
def FnLb (f : ℝ → ℝ) (a : ℝ) : Prop :=
  ∀ x, a ≤ f x

section
variable (f g : ℝ → ℝ) (a b : ℝ)
#check add_le_add


example (hfa : FnUb f a) (hgb : FnUb g b) :
    FnUb (fun x ↦ f x + g x) (a + b) :=
  fun _ ↦ add_le_add (hfa _) (hgb _)
  -- fun _ => add_le_add (hfa _) (hgb _)

example (hfa : FnUb f a) (hgb : FnUb g b) :
    FnUb (fun x ↦ f x + g x) (a + b) := by
  -- dsimp [FnUb] at *
  intro x
  -- name : type := value/proof
  -- hfa :
  -- (x : ℝ) → f x ≤ a
  -- have h1 : _ := hfa x
  -- have h2 : _ := hgb x
  exact add_le_add (hfa x) (hgb x)

example (hfa : FnUb f a) (hgb : FnUb g b) :
    FnUb (fun x ↦ f x + g x) (a + b) := by
  dsimp [FnUb] at *
  intro x
  -- name : type := value/proof
  -- hfa :
  -- (x : ℝ) → f x ≤ a
  -- have h1 : _ := hfa x
  -- have h2 : _ := hgb x
  apply add_le_add (hfa x) (hgb x)
    -- assumption





  -- sorry
-- 证明一个上界命题，就是任取 `x`，证明对应点上的不等式。
example (hfa : FnUb f a) (hgb : FnUb g b) :
    FnUb (fun x ↦ f x + g x) (a + b) := by
  intro x
  dsimp
  apply add_le_add
  apply hfa
  apply hgb

-- 下界版本同理。
example (hfa : FnLb f a) (hgb : FnLb g b) : FnLb (fun x ↦ f x + g x) (a + b) :=
  sorry

-- 非负函数的乘积仍非负。
example (nnf : FnLb f 0) (nng : FnLb g 0) : FnLb (fun x ↦ f x * g x) 0 :=
  sorry

example (hfa : FnUb f a) (hgb : FnUb g b) (nng : FnLb g 0) (nna : 0 ≤ a) :
    FnUb (fun x ↦ f x * g x) (a * b) :=
  sorry

end

section
variable {α : Type*} {R : Type*} [AddCommMonoid R] [PartialOrder R] [IsOrderedCancelAddMonoid R]

-- `add_le_add` 是加法保持不等式的通用定理。
#check add_le_add

-- 把上界定义推广到任意定义域和有序加法结构。
def FnUb' (f : α → R) (a : R) : Prop :=
  ∀ x, f x ≤ a

-- 这里直接把证明写成 lambda term：输入 `x`，输出不等式证明。
theorem fnUb_add {f g : α → R} {a b : R} (hfa : FnUb' f a) (hgb : FnUb' g b) :
    FnUb' (fun x ↦ f x + g x) (a + b) := fun x ↦ add_le_add (hfa x) (hgb x)

end

-- `Monotone f` 本质是 `∀ {a b}, a ≤ b → f a ≤ f b`。
example (f : ℝ → ℝ) (h : Monotone f) : ∀ {a b}, a ≤ b → f a ≤ f b :=
  @h

section
variable (f g : ℝ → ℝ)

-- 两个单调函数的和仍单调。
example (mf : Monotone f) (mg : Monotone g) : Monotone fun x ↦ f x + g x := by
  intro a b aleb
  apply add_le_add
  apply mf aleb
  apply mg aleb

example (mf : Monotone f) (mg : Monotone g) : Monotone fun x ↦ f x + g x :=
  fun _a _b aleb ↦ add_le_add (mf aleb) (mg aleb)

-- 非负常数乘以单调函数仍单调。
example {c : ℝ} (mf : Monotone f) (nnc : 0 ≤ c) : Monotone fun x ↦ c * f x :=
  sorry

-- 单调函数复合仍单调。
example (mf : Monotone f) (mg : Monotone g) : Monotone fun x ↦ f (g x) :=
  sorry

-- 偶函数：`f x = f (-x)`。
def FnEven (f : ℝ → ℝ) : Prop :=
  ∀ x, f x = f (-x)

-- 奇函数：`f x = - f (-x)`。
def FnOdd (f : ℝ → ℝ) : Prop :=
  ∀ x, f x = -f (-x)

-- 两个偶函数的和仍是偶函数。
example (ef : FnEven f) (eg : FnEven g) : FnEven fun x ↦ f x + g x := by
  intro x
  calc
    (fun x ↦ f x + g x) x = f x + g x := rfl
    _ = f (-x) + g (-x) := by rw [ef, eg]


-- 两个奇函数的乘积是偶函数。
example (of : FnOdd f) (og : FnOdd g) : FnEven fun x ↦ f x * g x := by
  sorry

-- 偶函数乘奇函数是奇函数。
example (ef : FnEven f) (og : FnOdd g) : FnOdd fun x ↦ f x * g x := by
  sorry

-- 偶函数复合奇函数仍是偶函数。
example (ef : FnEven f) (og : FnOdd g) : FnEven fun x ↦ f (g x) := by
  sorry

end

section

variable {α : Type*} (r s t : Set α)
-- α → Prop
-- {x : α | x 满足 Prop}
example : (Set α) = (α → Prop) := rfl

#check Set α

#check HasSubset.Subset

example : (HasSubset.Subset s s) = (s ⊆ s) := rfl

#check HasSubset.Subset s s
#print HasSubset.Subset
example : HasSubset.Subset s s := by sorry
-- 集合包含 `s ⊆ s` 对应命题中的恒等函数。
example : s ⊆ s := by
  -- α → α → Prop


  intro x xs
  exact xs

theorem Subset.refl : s ⊆ s := fun _x xs ↦ xs

-- 包含关系的传递性对应函数复合：`r → s` 和 `s → t` 合成得到 `r → t`。
theorem Subset.trans : r ⊆ s → s ⊆ t → r ⊆ t := by
  sorry

end

section
variable {α : Type*} [PartialOrder α]
variable (s : Set α) (a b : α)

-- 集合上界：`a` 大于等于 `s` 中每个元素。
def SetUb (s : Set α) (a : α) :=
  ∀ x, x ∈ s → x ≤ a

-- 如果 `a` 是上界且 `a ≤ b`，那么 `b` 也是上界。
example (h : SetUb s a) (h' : a ≤ b) : SetUb s b :=
  sorry

end

section

open Function

-- 平移函数 `x ↦ x + c` 是单射。
example (c : ℝ) : Injective fun x ↦ x + c := by
  intro x₁ x₂ h'
  exact (add_left_inj c).mp h'

-- 非零倍乘函数是单射。
example {c : ℝ} (h : c ≠ 0) : Injective fun x ↦ c * x := by
  sorry

variable {α : Type*} {β : Type*} {γ : Type*}
variable {g : β → γ} {f : α → β}

-- 单射复合仍单射。
example (injg : Injective g) (injf : Injective f) : Injective fun x ↦ g (f x) := by
  sorry

end
