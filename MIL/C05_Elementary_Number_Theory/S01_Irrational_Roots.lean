import MIL.Common
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Basic


-- `Nat.Coprime m n` 的定义就是 `m.gcd n = 1`。
#print Nat.Coprime

example (m n : Nat) (h : m.Coprime n) : m.gcd n = 1 :=
  h

-- 因为 `Nat.Coprime` 是一个可展开定义，所以也可以先 `rw` 展开它。
example (m n : Nat) (h : m.Coprime n) : m.gcd n = 1 := by
  rw [Nat.Coprime] at h
  exact h

-- `norm_num` 能直接证明具体自然数的互素性和 gcd 计算。
example : Nat.Coprime 12 7 := by norm_num

example : Nat.gcd 12 8 = 4 := by norm_num

-- `Nat.prime_def_lt` 是素数的一个刻画：大于等于 2，且没有非平凡因子。
#check Nat.prime_def_lt

example (p : ℕ) (prime_p : Nat.Prime p) : 2 ≤ p ∧ ∀ m : ℕ, m < p → m ∣ p → m = 1 := by
  rwa [Nat.prime_def_lt] at prime_p

-- 素数的因子只能是 1 或它本身。
#check Nat.Prime.eq_one_or_self_of_dvd

example (p : ℕ) (prime_p : Nat.Prime p) : ∀ m : ℕ, m ∣ p → m = 1 ∨ m = p :=
  prime_p.eq_one_or_self_of_dvd

-- 具体素数也可以由 `norm_num` 自动证明。
example : Nat.Prime 17 := by norm_num

-- 常用的小素数定理。
example : Nat.Prime 2 :=
  Nat.prime_two

example : Nat.Prime 3 :=
  Nat.prime_three

-- 欧几里得引理：素数整除乘积，则整除其中一个因子。
#check Nat.Prime.dvd_mul
#check Nat.Prime.dvd_mul Nat.prime_two
#check Nat.prime_two.dvd_mul

-- 如果 `2 ∣ m^2`，那么 `2 ∣ m`。这是证明 `√2` 无理的关键一步。
theorem even_of_even_sqr {m : ℕ} (h : 2 ∣ m ^ 2) : 2 ∣ m := by
  -- 把平方改写成乘积，再用素数整除乘积。
  rw [pow_two, Nat.prime_two.dvd_mul] at h
  cases h <;> assumption

-- Mathlib 也有更一般的版本：素数整除幂，则整除底数。
example {m : ℕ} (h : 2 ∣ m ^ 2) : 2 ∣ m :=
  Nat.Prime.dvd_of_dvd_pow Nat.prime_two h

-- 非零因子可以在自然数乘法等式中消去。
example (a b c : Nat) (h : a * b = a * c) (h' : a ≠ 0) : b = c :=
  -- apply? suggests the following:
  (mul_right_inj' h').mp h

-- 互素的 `m n` 不可能满足 `m^2 = 2 n^2`，这是 `√2` 无理性的核心代数形式。
example {m n : ℕ} (coprime_mn : m.Coprime n) : m ^ 2 ≠ 2 * n ^ 2 := by
  intro sqr_eq
  -- 从等式可推出 `2 ∣ m^2`，于是 `2 ∣ m`。
  have : 2 ∣ m := by
    sorry
  -- 把 `2 ∣ m` 写成 `m = 2 * k`。
  obtain ⟨k, meq⟩ := dvd_iff_exists_eq_mul_left.mp this
  -- 代回原等式，整理出两边都有一个因子 `2`。
  have : 2 * (2 * k ^ 2) = 2 * n ^ 2 := by
    rw [← sqr_eq, meq]
    ring
  -- 消去左侧公共因子 `2`。
  have : 2 * k ^ 2 = n ^ 2 :=
    sorry
  -- 同理推出 `2 ∣ n`。
  have : 2 ∣ n := by
    sorry
  -- 如果 `2` 同时整除 `m` 和 `n`，则 `2` 整除它们的 gcd。
  have : 2 ∣ m.gcd n := by
    sorry
  -- 但互素说明 gcd 是 1，于是得到 `2 ∣ 1` 的矛盾。
  have : 2 ∣ 1 := by
    sorry
  norm_num at this

-- 更一般的形式：若 `p` 是素数，则 `m^2 = p n^2` 也不可能与互素性共存。
example {m n p : ℕ} (coprime_mn : m.Coprime n) (prime_p : p.Prime) : m ^ 2 ≠ p * n ^ 2 := by
  sorry

-- 以下 API 与自然数的素因子列表和唯一分解有关。
#check Nat.primeFactorsList
#check Nat.prime_of_mem_primeFactorsList
#check Nat.prod_primeFactorsList
#check Nat.primeFactorsList_unique

-- `factorization n p` 表示素数 `p` 在 `n` 的素因子分解中的指数。
theorem factorization_mul' {m n : ℕ} (mnez : m ≠ 0) (nnez : n ≠ 0) (p : ℕ) :
    (m * n).factorization p = m.factorization p + n.factorization p := by
  rw [Nat.factorization_mul mnez nnez]
  rfl

-- 幂的分解指数会乘以幂次。
theorem factorization_pow' (n k p : ℕ) :
    (n ^ k).factorization p = k * n.factorization p := by
  rw [Nat.factorization_pow]
  rfl

-- 若 `p` 是素数，则 `p` 在自身分解中的指数是 1。
theorem Nat.Prime.factorization' {p : ℕ} (prime_p : p.Prime) :
    p.factorization p = 1 := by
  rw [prime_p.factorization]
  simp

-- 另一种证明思路：比较等式两边在素数 `p` 上的分解指数的奇偶性。
example {m n p : ℕ} (nnz : n ≠ 0) (prime_p : p.Prime) : m ^ 2 ≠ p * n ^ 2 := by
  intro sqr_eq
  -- `n ≠ 0` 保证 `n^2 ≠ 0`，以便使用乘法分解指数公式。
  have nsqr_nez : n ^ 2 ≠ 0 := by simpa
  -- 左边 `m^2` 的 `p`-指数是偶数。
  have eq1 : Nat.factorization (m ^ 2) p = 2 * m.factorization p := by
    sorry
  -- 右边 `p * n^2` 的 `p`-指数是偶数加 1。
  have eq2 : (p * n ^ 2).factorization p = 2 * n.factorization p + 1 := by
    sorry
  -- 若两边相等，则这些指数相等；取模 2 得到矛盾。
  have : 2 * m.factorization p % 2 = (2 * n.factorization p + 1) % 2 := by
    rw [← eq1, sqr_eq, eq2]
  rw [add_comm, Nat.add_mul_mod_self_left, Nat.mul_mod_right] at this
  norm_num at this

-- 更一般地，如果 `m^k = r * n^k` 且 `n ≠ 0`，则 `r` 的每个素因子指数都被 `k` 整除。
example {m n k r : ℕ} (nnz : n ≠ 0) (pow_eq : m ^ k = r * n ^ k) {p : ℕ} :
    k ∣ r.factorization p := by
  -- 先排除 `r = 0` 的退化情况。
  rcases r with _ | r
  · simp
  -- `n^k` 非零。
  have npow_nz : n ^ k ≠ 0 := fun npowz ↦ nnz (eq_zero_of_pow_eq_zero npowz)
  -- 对等式左边取 `p`-分解指数。
  have eq1 : (m ^ k).factorization p = k * m.factorization p := by
    sorry
  -- 对等式右边取 `p`-分解指数。
  have eq2 : ((r + 1) * n ^ k).factorization p =
      k * n.factorization p + (r + 1).factorization p := by
    sorry
  -- 移项后，`r` 的指数是两个 `k` 的倍数之差。
  have : r.succ.factorization p = k * m.factorization p - k * n.factorization p := by
    rw [← eq1, pow_eq, eq2, add_comm, Nat.add_sub_cancel]
  rw [this]
  sorry

-- `multiplicity` 是另一套描述“某个因子出现多少次”的 API。
#check multiplicity
