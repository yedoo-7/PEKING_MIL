import Mathlib.Data.Set.Lattice
import Mathlib.Data.Set.Function
import MIL.Common

open Set
open Function

-- 证明中要用经典选择构造 `invFun`，所以整个 section 是 `noncomputable`。
noncomputable section
open Classical
variable {α β : Type*} [Nonempty β]

section
variable (f : α → β) (g : β → α)

-- Schroeder-Bernstein 构造中的分层集合。
-- 第 0 层是 `α` 中不在 `g` 的值域里的点。
-- 下一层反复取 `g '' (f '' 上一层)`。
def sbAux : ℕ → Set α
  | 0 => univ \ g '' univ
  | n + 1 => g '' (f '' sbAux n)

-- `sbSet` 是所有这些层的并集，也就是最终要走 `f` 分支的点集。
def sbSet :=
  ⋃ n, sbAux f g n

-- 构造目标函数：在 `sbSet` 上用 `f`，在补集上用 `g` 的一个逆像选择。
def sbFun (x : α) : β :=
  if x ∈ sbSet f g then f x else invFun g x

-- 如果 `x` 不在 `sbSet` 中，那么它不在第 0 层，故它属于 `g` 的值域。
-- 因此 `invFun g x` 真的是 `x` 的一个原像。
theorem sb_right_inv {x : α} (hx : x ∉ sbSet f g) : g (invFun g x) = x := by
  have : x ∈ g '' univ := by
    -- 反证：若 `x` 不在 `g` 的值域，则 `x` 属于第 0 层，从而属于 `sbSet`。
    contrapose! hx
    rw [sbSet, mem_iUnion]
    use 0
    rw [sbAux, mem_diff]
    sorry
  have : ∃ y, g y = x := by
    sorry
  sorry

-- 若 `f` 单射，则构造出的 `sbFun` 是单射。
theorem sb_injective (hf : Injective f) : Injective (sbFun f g) := by
  -- 给核心集合和目标函数起局部名字，减少表达式复杂度。
  set A := sbSet f g with A_def
  set h := sbFun f g with h_def
  intro x₁ x₂ (hxeq : h x₁ = h x₂)
  show x₁ = x₂
  -- 展开 `sbFun` 后，等式会根据 `x ∈ A` 分成两个 `if` 分支。
  simp only [h_def, sbFun, ← A_def] at hxeq
  by_cases xA : x₁ ∈ A ∨ x₂ ∈ A
  -- 情况一：至少一个点在 `A` 中。
  · wlog x₁A : x₁ ∈ A generalizing x₁ x₂ hxeq xA
    -- `wlog` 利用对称性，把“至少一个在 A 中”化成“第一个在 A 中”。
    · symm
      apply this hxeq.symm xA.symm (xA.resolve_left x₁A)
    have x₂A : x₂ ∈ A := by
      apply _root_.not_imp_self.mp
      intro (x₂nA : x₂ ∉ A)
      -- 若 `x₁ ∈ A` 但 `x₂ ∉ A`，则等式变成 `f x₁ = invFun g x₂`。
      rw [if_pos x₁A, if_neg x₂nA] at hxeq
      rw [A_def, sbSet, mem_iUnion] at x₁A
      have x₂eq : x₂ = g (f x₁) := by
        sorry
      rcases x₁A with ⟨n, hn⟩
      -- 由 `x₁` 在第 `n` 层，推出 `x₂ = g (f x₁)` 在第 `n+1` 层，矛盾。
      rw [A_def, sbSet, mem_iUnion]
      use n + 1
      simp [sbAux]
      exact ⟨x₁, hn, x₂eq.symm⟩
    -- 两个点都在 `A` 时，`sbFun` 两边都是 `f`，用 `f` 的单射性。
    sorry
  -- 情况二：两个点都不在 `A` 中，此时两边都走 `invFun g` 分支。
  push_neg at xA
  sorry

-- 若 `g` 单射，则构造出的 `sbFun` 是满射。
theorem sb_surjective (hg : Injective g) : Surjective (sbFun f g) := by
  set A := sbSet f g with A_def
  set h := sbFun f g with h_def
  intro y
  -- 对目标点 `y : β`，看 `g y : α` 是否在 `A` 中。
  by_cases gyA : g y ∈ A
  -- 若 `g y ∈ A`，它不能在第 0 层，只能来自前一层的 `g (f x)`。
  · rw [A_def, sbSet, mem_iUnion] at gyA
    rcases gyA with ⟨n, hn⟩
    rcases n with _ | n
    · simp [sbAux] at hn
    simp [sbAux] at hn
    rcases hn with ⟨x, xmem, hx⟩
    -- 取这个前一层的 `x` 作为原像。
    use x
    have : x ∈ A := by
      rw [A_def, sbSet, mem_iUnion]
      exact ⟨n, xmem⟩
    rw [h_def, sbFun, if_pos this]
    -- 从 `g (f x) = g y`，用 `g` 的单射性得到 `f x = y`。
    apply hg hx

  -- 若 `g y ∉ A`，则直接取 `g y` 作为 `α` 中的原像，函数走 `invFun` 分支。
  sorry

end

-- Schroeder-Bernstein 定理：若 `α` 可单射到 `β`，且 `β` 可单射到 `α`，则二者之间有双射。
theorem schroeder_bernstein {f : α → β} {g : β → α} (hf : Injective f) (hg : Injective g) :
    ∃ h : α → β, Bijective h :=
  ⟨sbFun f g, sb_injective f g hf, sb_surjective f g hg⟩

-- 辅助 API：`invFun` 是由经典选择构造的“某个原像”函数。
section
variable (g : β → α) (x : α)

-- `invFun g : α → β` 试图给每个 `x : α` 选择一个 `g` 的原像。
#check (invFun g : α → β)
-- 如果 `g` 单射，则 `invFun g` 是 `g` 的左逆。
#check (leftInverse_invFun : Injective g → LeftInverse (invFun g) g)
#check (leftInverse_invFun : Injective g → ∀ y, invFun g (g y) = y)
-- 如果已知 `x` 在 `g` 的值域中，则 `g (invFun g x) = x`。
#check (invFun_eq : (∃ y, g y = x) → g (invFun g x) = x)

end
