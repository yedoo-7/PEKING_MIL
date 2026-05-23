import MIL.Common
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Data.Nat.GCD.Basic

namespace more_induction

inductive MyNat where
  | zero : MyNat
  | succ (n : MyNat) : MyNat

#eval MyNat.zero
#eval MyNat.succ <| MyNat.succ <| MyNat.succ <| MyNat.zero
def addone : MyNat → MyNat := fun n =>
  match n with
  | MyNat.zero => MyNat.succ <| MyNat.zero
  | MyNat.succ n => MyNat.succ <| (MyNat.succ n)

lemma aa : MyNat.succ = addone := by
  ext n
  simpa [addone] using
    match n with
    | MyNat.zero => rfl
    | MyNat.succ _ => rfl

def addone' : MyNat → MyNat
  -- := fun n => match n with
  | MyNat.zero => MyNat.succ <| MyNat.zero
  | MyNat.succ n => MyNat.succ <| (MyNat.succ n)

-- 先用阶乘复习自然数递归定义。
def fac : ℕ → ℕ
  | 0 => 1
  | n + 1 => (n + 1) * fac n

-- `induction'` 的 Lean 3 风格写法：基础步和递归步。
theorem fac_pos (n : ℕ) : 0 < fac n := by
  induction' n with n ih
  · rw [fac]
    exact zero_lt_one
  rw [fac]
  exact mul_pos n.succ_pos ih

-- Lean 4 核心 `induction` 可以使用 `case` 分支。
example (n : ℕ) : 0 < fac n := by
  induction n
  case zero =>
    rw [fac]
    exact zero_lt_one
  case succ n ih =>
    rw [fac]
    exact mul_pos n.succ_pos ih

-- 也可以用结构化分支语法 `with | zero => ... | succ ... => ...`。
example (n : ℕ) : 0 < fac n := by
  induction n with
  | zero =>
    rw [fac]
    exact zero_lt_one
  | succ n ih =>
    rw [fac]
    exact mul_pos n.succ_pos ih

-- 方程式风格证明：直接按自然数构造子写证明项。
theorem fac_pos' : ∀ n, 0 < fac n
  | 0 => by
    rw [fac]
    exact zero_lt_one
  | n + 1 => by
    rw [fac]
    exact mul_pos n.succ_pos (fac_pos' n)

-- Fibonacci 数列的递归定义需要看前两项，所以第三个分支是 `n + 2`。
@[simp] def fib : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 => fib n + fib (n + 1)

-- `n + 2` 分支是定义等式，因此 `rfl` 可证明。
theorem fib_add_two (n : ℕ) : fib (n + 2) = fib n + fib (n + 1) := rfl

example (n : ℕ) : fib (n + 2) = fib n + fib (n + 1) := by rw [fib]

noncomputable section

-- 闭式公式中使用实数平方根，因此进入 `noncomputable` 区域。
def phi  : ℝ := (1 + √5) / 2
def phi' : ℝ := (1 - √5) / 2

-- Binet 公式。证明按 `0`、`1`、`n+2` 三种递归分支进行。
theorem fib_eq : ∀ n, fib n = (phi^n - phi'^n) / √5
  | 0   => by simp
  | 1   => by unfold fib; grind [phi, phi']
  -- 递归步用前两项的归纳假设，剩下的代数交给 `grind`。
  | n+2 => by unfold fib; simp; grind [fib_eq n, fib_eq (n+1), phi, phi']

end

-- 相邻 Fibonacci 数互素。
theorem fib_coprime_fib_succ (n : ℕ) : Nat.Coprime (fib n) (fib (n + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    -- 用 `gcd(a+b, b) = gcd(a, b)` 形式的引理化简。
    simp only [fib, Nat.coprime_add_self_right]
    exact ih.symm

-- 用计算检查前几项。
#eval fib 6
#eval List.range 20 |>.map fib

-- 尾递归版本：`aux n x y` 用两个累积参数保存当前相邻两项。
def fib' (n : Nat) : Nat := aux n 0 1
  where aux
    | 0,   x, _ => x
    | n+1, x, y => aux n y (x + y)

-- `where aux` 会生成辅助定义 `fib'.aux`。
#check fib'.aux

-- 关键不变量：从 `(fib m, fib (m+1))` 出发迭代 `n` 步，得到 `fib (n+m)`。
theorem fib'.aux_eq (m n : ℕ) : fib'.aux n (fib m) (fib (m + 1)) = fib (n + m) := by
  -- `generalizing m` 让归纳假设对任意 `m` 都成立，而不只固定当前 `m`。
  induction n generalizing m with
  | zero => simp [fib'.aux]
  | succ n ih => rw [fib'.aux, ←fib_add_two, ih, add_assoc, add_comm 1]

-- 同一个证明的 `induction'` 写法；注意这个环境中的语法顺序。
theorem fib'.aux_eq' (m n : ℕ) : fib'.aux n (fib m) (fib (m + 1)) = fib (n + m) := by
  induction' n with n ih generalizing m
  · simp [fib'.aux]
  · rw [fib'.aux, ←fib_add_two, ih, add_assoc, add_comm 1]

-- 证明尾递归版本和原定义的函数相等。
theorem fib'_eq_fib : fib' = fib := by
  -- 函数相等转为逐点相等。
  ext n
  -- `erw` 允许在定义展开和规约后做更强的改写。
  erw [fib', fib'.aux_eq 0 n]; rfl


-- 普通 `rw` 在这里可能不如 `erw` 强，因为左边需要经过定义规约后才匹配。
-- theorem fib'_eq_fib'' : fib' = fib := by
--   ext n
--   rw [fib', fib'.aux_eq 0 n]; rfl

-- 尾递归版本适合大输入计算。
#eval fib' 10000

-- Fibonacci 加法公式；证明对 `n` 归纳，但要泛化 `m`。
theorem fib_add (m n : ℕ) : fib (m + n + 1) = fib m * fib n + fib (m + 1) * fib (n + 1) := by
  induction n generalizing m with
  | zero => simp
  | succ n ih =>
    -- 递归步需要把归纳假设应用到 `m + 1`。
    specialize ih (m + 1)
    rw [add_assoc m 1 n, add_comm 1 n] at ih
    simp only [fib_add_two, ih]
    ring

-- 同一个公式的方程式风格证明。
theorem fib_add' : ∀ m n, fib (m + n + 1) = fib m * fib n + fib (m + 1) * fib (n + 1)
  | _, 0     => by simp
  | m, n + 1 => by
    have := fib_add' (m + 1) n
    rw [add_assoc m 1 n, add_comm 1 n] at this
    simp only [fib_add_two, this]
    ring

-- 一个 Fibonacci 恒等式，可由前面的加法公式推出。
example (n : ℕ): (fib n) ^ 2 + (fib (n + 1)) ^ 2 = fib (2 * n + 1) := by
  sorry

-- 非素数的标准刻画：`n ≥ 2` 时，非素数等价于存在非平凡真因子。
#check (@Nat.not_prime_iff_exists_dvd_lt :
  ∀ {n : ℕ}, 2 ≤ n → (¬Nat.Prime n ↔ ∃ m, m ∣ n ∧ 2 ≤ m ∧ m < n))

-- 每个不等于 1 的自然数都有素因子。这里用方程式风格和递归调用。
theorem ne_one_iff_exists_prime_dvd : ∀ {n}, n ≠ 1 ↔ ∃ p : ℕ, p.Prime ∧ p ∣ n
  -- `0` 的情况：任何数都整除 0，所以取素数 2。
  | 0 => by simpa using Exists.intro 2 Nat.prime_two
  -- `1` 没有素因子。
  | 1 => by simp [Nat.not_prime_one]
  | n + 2 => by
    have hn : n + 2 ≠ 1 := by omega
    simp only [Ne, not_false_iff, true_iff, hn]
    by_cases h : Nat.Prime (n + 2)
    -- 如果 `n+2` 本身是素数，直接取它。
    · use n + 2, h
    · have : 2 ≤ n + 2 := by omega
      -- 否则找一个非平凡真因子 `m`。
      rw [Nat.not_prime_iff_exists_dvd_lt this] at h
      rcases h with ⟨m, mdvdn, mge2, -⟩
      have : m ≠ 1 := by omega
      -- 对更小的 `m` 递归地找素因子。
      rw [ne_one_iff_exists_prime_dvd] at this
      rcases this with ⟨p, primep, pdvdm⟩
      use p, primep
      exact pdvdm.trans mdvdn

-- 若自然数乘积等于 1，则两个因子都大于 0。
theorem zero_lt_of_mul_eq_one (m n : ℕ) : n * m = 1 → 0 < n ∧ 0 < m := by
  -- 小规模分类讨论即可。
  cases n <;> cases m <;> simp

-- 同一结论的 `rcases` 写法。
example (m n : ℕ) : n*m = 1 → 0 < n ∧ 0 < m := by
  rcases m with (_ | m); simp
  rcases n with (_ | n) <;> simp
