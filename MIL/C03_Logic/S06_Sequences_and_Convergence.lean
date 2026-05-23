import MIL.Common
import Mathlib.Data.Real.Basic

namespace C03S06

-- 数列 `s` 收敛到 `a` 的 ε-N 定义。
-- Lean 读法：对任意 `ε > 0`，存在 `N`，使得所有 `n ≥ N` 都满足距离小于 `ε`。
def ConvergesTo (s : ℕ → ℝ) (a : ℝ) :=
  ∀ ε > 0, ∃ N, ∀ n ≥ N, |s n - a| < ε

-- 函数相等用 `ext` 转为逐点相等，再用 `ring` 做代数化简。
example : (fun x y : ℝ ↦ (x + y) ^ 2) = fun x y : ℝ ↦ x ^ 2 + 2 * x * y + y ^ 2 := by
  ext
  ring

-- `congr` 把绝对值外层相等化成内部相等。
example (a b : ℝ) : |a| = |a - b + b| := by
  congr
  ring

-- `convert` 用一个相近的定理完成目标，再处理类型/表达式差异。
example {a : ℝ} (h : 1 < a) : a < a * a := by
  convert (mul_lt_mul_iff_left₀ _).2 h
  · rw [one_mul]
  exact lt_trans zero_lt_one h

-- 常数数列收敛到该常数。任意取 `N = 0` 即可。
theorem convergesTo_const (a : ℝ) : ConvergesTo (fun _x : ℕ ↦ a) a := by
  intro ε εpos
  use 0
  intro n nge
  -- 距离恒为 0，所以小于任意正 `ε`。
  rw [sub_self, abs_zero]
  apply εpos

-- 收敛数列的和仍收敛，epsilon 分成两半。
theorem convergesTo_add {s t : ℕ → ℝ} {a b : ℝ}
      (cs : ConvergesTo s a) (ct : ConvergesTo t b) :
    ConvergesTo (fun n ↦ s n + t n) (a + b) := by
  intro ε εpos
  dsimp -- this line is not needed but cleans up the goal a bit.
  -- 选择 `ε/2` 给两个收敛假设分别使用。
  have ε2pos : 0 < ε / 2 := by linarith
  rcases cs (ε / 2) ε2pos with ⟨Ns, hs⟩
  rcases ct (ε / 2) ε2pos with ⟨Nt, ht⟩
  -- 取两个阈值的最大值，保证两个估计同时成立。
  use max Ns Nt
  sorry

-- 常数倍保持收敛。
theorem convergesTo_mul_const {s : ℕ → ℝ} {a : ℝ} (c : ℝ) (cs : ConvergesTo s a) :
    ConvergesTo (fun n ↦ c * s n) (c * a) := by
  -- 先单独处理 `c = 0`，此时是常数 0 数列。
  by_cases h : c = 0
  · convert convergesTo_const 0
    · rw [h]
      ring
    rw [h]
    ring
  -- 若 `c ≠ 0`，则 `|c| > 0`，epsilon 通常取 `ε / |c|`。
  have acpos : 0 < |c| := abs_pos.mpr h
  sorry

-- 收敛数列最终有界。这是乘法极限证明中的关键辅助结论。
theorem exists_abs_le_of_convergesTo {s : ℕ → ℝ} {a : ℝ} (cs : ConvergesTo s a) :
    ∃ N b, ∀ n, N ≤ n → |s n| < b := by
  -- 用收敛定义中的 `ε = 1`。
  rcases cs 1 zero_lt_one with ⟨N, h⟩
  -- 最终界可以取 `|a| + 1`。
  use N, |a| + 1
  sorry

-- 辅助定理：若 `s → a` 且 `t → 0`，则 `s*t → 0`。
theorem aux {s t : ℕ → ℝ} {a : ℝ} (cs : ConvergesTo s a) (ct : ConvergesTo t 0) :
    ConvergesTo (fun n ↦ s n * t n) 0 := by
  intro ε εpos
  dsimp
  -- 先用 `s` 收敛推出 `s` 最终有界。
  rcases exists_abs_le_of_convergesTo cs with ⟨N₀, B, h₀⟩
  have Bpos : 0 < B := lt_of_le_of_lt (abs_nonneg _) (h₀ N₀ (le_refl _))
  -- 对 `t → 0` 使用 epsilon `ε / B`。
  have pos₀ : ε / B > 0 := div_pos εpos Bpos
  rcases ct _ pos₀ with ⟨N₁, h₁⟩
  sorry

-- 两个收敛数列的乘积收敛到乘积极限。
theorem convergesTo_mul {s t : ℕ → ℝ} {a b : ℝ}
      (cs : ConvergesTo s a) (ct : ConvergesTo t b) :
    ConvergesTo (fun n ↦ s n * t n) (a * b) := by
  -- 把 `t n` 写成 `(t n - b) + b`，其中 `t n - b → 0`。
  have h₁ : ConvergesTo (fun n ↦ s n * (t n + -b)) 0 := by
    apply aux cs
    convert convergesTo_add ct (convergesTo_const (-b))
    ring
  -- 再把乘积拆成 `s n * (t n - b) + b * s n`。
  have := convergesTo_add h₁ (convergesTo_mul_const b cs)
  convert convergesTo_add h₁ (convergesTo_mul_const b cs) using 1
  · ext; ring
  ring

-- 极限唯一性：若同一数列同时收敛到 `a` 和 `b`，则 `a = b`。
theorem convergesTo_unique {s : ℕ → ℝ} {a b : ℝ}
      (sa : ConvergesTo s a) (sb : ConvergesTo s b) :
    a = b := by
  by_contra abne
  -- 如果 `a ≠ b`，则两者距离正。
  have : |a - b| > 0 := by sorry
  -- 取 `ε = |a-b|/2`，让数列同时靠近 `a` 和 `b`。
  let ε := |a - b| / 2
  have εpos : ε > 0 := by
    change |a - b| / 2 > 0
    linarith
  rcases sa ε εpos with ⟨Na, hNa⟩
  rcases sb ε εpos with ⟨Nb, hNb⟩
  -- 取共同足够大的指标。
  let N := max Na Nb
  have absa : |s N - a| < ε := by sorry
  have absb : |s N - b| < ε := by sorry
  -- 用三角不等式推出 `|a-b| < |a-b|`，矛盾。
  have : |a - b| < |a - b| := by sorry
  exact lt_irrefl _ this

section
variable {α : Type*} [LinearOrder α]

-- 同一个收敛定义可以推广到任意带线性序的指标类型。
def ConvergesTo' (s : α → ℝ) (a : ℝ) :=
  ∀ ε > 0, ∃ N, ∀ n ≥ N, |s n - a| < ε

end
