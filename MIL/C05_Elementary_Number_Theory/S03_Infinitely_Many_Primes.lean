import Mathlib.Data.Nat.Prime.Basic
import MIL.Common

open BigOperators

namespace C05S03

-- 一个小工具：自然数如果既不是 0 也不是 1，那么至少是 2。
theorem two_le {m : ℕ} (h0 : m ≠ 0) (h1 : m ≠ 1) : 2 ≤ m := by
  -- `cases m` 先区分 `0` 和 `succ m`。
  cases m;
  --  contradiction
  case zero => sorry
  case succ m =>
    -- 再对前驱 `m` 分类，排除原数为 1 的情况。
    cases m; contradiction
    repeat apply Nat.succ_le_succ
    apply zero_le

-- 同一个结论的另一种 `cases` 写法。
theorem two_le' {m : ℕ} (h0 : m ≠ 0) (h1 : m ≠ 1) : 2 ≤ m := by
  cases m
  · contradiction
  · case succ m =>
      sorry


-- 也可以用自然数归纳来做分类讨论，不过这里 `cases` 更直接。
theorem two_le'' {m : ℕ} (h0 : m ≠ 0) (h1 : m ≠ 1) : 2 ≤ m := by
  induction m
  · sorry
  · sorry

-- `induction h : m with ...` 会保留一个等式 `h`，记录原来的 `m` 等于当前构造子。
theorem two_le''' {m : ℕ} (h0 : m ≠ 0) (h1 : m ≠ 1) : 2 ≤ m := by
  induction h : m with
  | zero => sorry
  | succ n hm => sorry

theorem two_lep {m : ℕ} (h0 : m ≠ 0) (h1 : m ≠ 1) : 2 ≤ m := by
  sorry

-- `Nat.casesOn` 是自然数的分类讨论原则，`cases` tactic 底层会用到这类原则。
#check Nat.casesOn
theorem two_lep' {m : ℕ} (h0 : m ≠ 0) (h1 : m ≠ 1) : 2 ≤ m := by
  -- `match h : m with` 在每个分支中保留等式 `h`。
  match h : m with
  | Nat.zero => contradiction
  | Nat.succ n => sorry


-- 用反证法：若不是 `2 ≤ m`，则 `m < 2`，只剩 `0` 和 `1` 两种情况。
example {m : ℕ} (h0 : m ≠ 0) (h1 : m ≠ 1) : 2 ≤ m := by
  by_contra h
  push Not at h
  interval_cases m <;> contradiction

-- 同样的想法也可以完全交给 `decide` 做有限枚举。
example {m : ℕ} (h0 : m ≠ 0) (h1 : m ≠ 1) : 2 ≤ m := by
  by_contra h
  push_neg at h
  revert h0 h1
  revert h m
  decide

-- 任意 `n ≥ 2` 都有一个素因子。
theorem exists_prime_factor {n : Nat} (h : 2 ≤ n) : ∃ p : Nat, p.Prime ∧ p ∣ n := by
  -- 如果 `n` 本身是素数，直接取 `p = n`。
  by_cases np : n.Prime
  · use n, np
  -- 否则对 `n` 做强归纳，递归地寻找一个更小因子的素因子。
  induction' n using Nat.strong_induction_on with n ih

  -- 展开“不是素数”：存在非平凡因子 `m`。
  rw [Nat.prime_def_lt] at np
  push_neg at np
  rcases np h with ⟨m, mltn, mdvdn, mne1⟩
  -- 这个因子不能为 0，否则 `0 ∣ n` 会强迫 `n = 0`。
  have : m ≠ 0 := by
    intro mz
    rw [mz, zero_dvd_iff] at mdvdn
    linarith
  -- 因子既不是 0 也不是 1，所以至少为 2。
  have mgt2 : 2 ≤ m := two_le this mne1
  by_cases mp : m.Prime
  -- 若 `m` 是素数，就找到了素因子。
  · use m, mp
  -- 若 `m` 不是素数，用强归纳假设在 `m` 中找素因子，再传递整除到 `n`。
  · rcases ih m mltn mgt2 mp with ⟨p, pp, pdvd⟩
    use p, pp
    apply pdvd.trans mdvdn

-- 欧几里得证明：对任意 `n`，构造大于 `n` 的素数。
theorem primes_infinite : ∀ n, ∃ p > n, Nat.Prime p := by
  intro n
  -- `n! + 1 ≥ 2`，所以它有素因子。
  have : 2 ≤ Nat.factorial n + 1 := by
    sorry
  rcases exists_prime_factor this with ⟨p, pp, pdvd⟩
  refine ⟨p, ?_, pp⟩
  show p > n
  -- 若 `p ≤ n`，则 `p ∣ n!`。
  by_contra ple
  push_neg at ple
  have : p ∣ Nat.factorial n := by
    sorry
  -- 于是 `p` 同时整除 `n! + 1` 和 `n!`，从而整除 1，矛盾。
  have : p ∣ 1 := by
    sorry
  show False
  sorry

open Finset

section
variable {α : Type*} [DecidableEq α] (r s t : Finset α)

-- 用成员关系证明有限集合的分配律包含关系。
example : r ∩ (s ∪ t) ⊆ r ∩ s ∪ r ∩ t := by
  rw [subset_iff]
  intro x
  rw [mem_inter, mem_union, mem_union, mem_inter, mem_inter]
  tauto

-- `simp [subset_iff]` 可以自动展开很多 `Finset` 成员关系。
example : r ∩ (s ∪ t) ⊆ r ∩ s ∪ r ∩ t := by
  simp [subset_iff]
  intro x
  tauto

-- 反向包含关系。
example : r ∩ s ∪ r ∩ t ⊆ r ∩ (s ∪ t) := by
  simp [subset_iff]
  intro x
  tauto

-- 两个方向合起来，可以用 `ext x` 证明集合相等。
example : r ∩ s ∪ r ∩ t = r ∩ (s ∪ t) := by
  ext x
  simp
  tauto

end

section
variable {α : Type*} [DecidableEq α] (r s t : Finset α)

-- 更多有限集合恒等式，适合练习 `ext`、`simp` 和命题逻辑。
example : (r ∪ s) ∩ (r ∪ t) = r ∪ s ∩ t := by
  sorry
example : (r \ s) \ t = r \ (s ∪ t) := by
  sorry

end

-- 有限乘积中任意一个成员都整除整个乘积。
example (s : Finset ℕ) (n : ℕ) (h : n ∈ s) : n ∣ ∏ i ∈ s, i :=
  Finset.dvd_prod_of_mem _ h

-- 若两个自然数都是素数，且 `p ∣ q`，则 `p = q`。
theorem _root_.Nat.Prime.eq_of_dvd_of_prime {p q : ℕ}
      (prime_p : Nat.Prime p) (prime_q : Nat.Prime q) (h : p ∣ q) :
    p = q := by
  sorry

-- 如果 `s` 中每个元素都是素数，且素数 `p` 整除 `s` 中所有数的乘积，那么 `p ∈ s`。
theorem mem_of_dvd_prod_primes {s : Finset ℕ} {p : ℕ} (prime_p : p.Prime) :
    (∀ n ∈ s, Nat.Prime n) → (p ∣ ∏ n ∈ s, n) → p ∈ s := by
  intro h₀ h₁
  -- 对有限集合 `s` 做归纳：空集和插入一个新素数。
  induction' s using Finset.induction_on with a s ans ih
  · simp at h₁
    linarith [prime_p.two_le]
  -- 插入分支中，乘积变成 `a * ∏ s`，用素数整除乘积。
  simp [Finset.prod_insert ans, prime_p.dvd_mul] at h₀ h₁
  rw [mem_insert]
  sorry

-- `filter Nat.Prime` 筛出有限集合中的素数。
example (s : Finset ℕ) (x : ℕ) : x ∈ s.filter Nat.Prime ↔ x ∈ s ∧ x.Prime :=
  mem_filter

-- 另一种无限素数表述：任意有限集合外都有一个素数。
theorem primes_infinite' : ∀ s : Finset Nat, ∃ p, Nat.Prime p ∧ p ∉ s := by
  intro s
  -- 反设所有素数都在 `s` 中。
  by_contra h
  push_neg at h
  -- 只保留 `s` 中的素数，得到一个“所有素数的有限集合”。
  set s' := s.filter Nat.Prime with s'_def
  have mem_s' : ∀ {n : ℕ}, n ∈ s' ↔ n.Prime := by
    intro n
    simp [s'_def]
    apply h
  -- 构造所有这些素数的乘积加一。
  have : 2 ≤ (∏ i ∈ s', i) + 1 := by
    sorry
  rcases exists_prime_factor this with ⟨p, pp, pdvd⟩
  -- 这个素数也应在 `s'` 中，因此整除原乘积。
  have : p ∣ ∏ i ∈ s', i := by
    sorry
  -- 于是 `p` 整除乘积加一和乘积，推出 `p ∣ 1`，矛盾。
  have : p ∣ 1 := by
    convert Nat.dvd_sub pdvd this
    simp
  show False
  sorry

-- 如果一个性质的所有解都包含在某个有限集合中，那么这些解有上界。
theorem bounded_of_ex_finset (Q : ℕ → Prop) :
    (∃ s : Finset ℕ, ∀ k, Q k → k ∈ s) → ∃ n, ∀ k, Q k → k < n := by
  rintro ⟨s, hs⟩
  -- 用有限集合上的 `sup id` 作为最大值。
  use s.sup id + 1
  intro k Qk
  apply Nat.lt_succ_of_le
  show id k ≤ s.sup id
  apply le_sup (hs k Qk)

-- 反过来，若满足 `Q` 的自然数有上界，且 `Q` 可判定，则可用 `range` 和 `filter` 做成有限集合。
theorem ex_finset_of_bounded (Q : ℕ → Prop) [DecidablePred Q] :
    (∃ n, ∀ k, Q k → k ≤ n) → ∃ s : Finset ℕ, ∀ k, Q k ↔ k ∈ s := by
  rintro ⟨n, hn⟩
  use (range (n + 1)).filter Q
  intro k
  simpa using hn k

example : 27 % 4 = 3 := by norm_num

-- 形如 `4n+3` 的数模 4 等于 3。
example (n : ℕ) : (4 * n + 3) % 4 = 3 := by
  rw [add_comm, Nat.add_mul_mod_self_left]

-- 若乘积模 4 等于 3，则至少一个因子模 4 等于 3。
theorem mod_4_eq_3_or_mod_4_eq_3 {m n : ℕ} (h : m * n % 4 = 3) : m % 4 = 3 ∨ n % 4 = 3 := by
  revert h
  rw [Nat.mul_mod]
  -- 模 4 的余数只有 0、1、2、3，可用 `interval_cases` 枚举。
  have : m % 4 < 4 := Nat.mod_lt m (by norm_num)
  interval_cases m % 4 <;> simp [-Nat.mul_mod_mod]
  have : n % 4 < 4 := Nat.mod_lt n (by norm_num)
  interval_cases n % 4 <;> simp

-- 如果 `n % 4 = 3`，则 `n` 既不是 0 也不是 1，所以 `2 ≤ n`。
theorem two_le_of_mod_4_eq_3 {n : ℕ} (h : n % 4 = 3) : 2 ≤ n := by
  apply two_le <;>
    · intro neq
      rw [neq] at h
      norm_num at h

-- 若 `m` 是 `n` 的真因子且 `m ≥ 2`，则互补因子 `n / m` 也整除 `n` 且小于 `n`。
theorem aux {m n : ℕ} (h₀ : m ∣ n) (h₁ : 2 ≤ m) (h₂ : m < n) : n / m ∣ n ∧ n / m < n := by
  sorry

-- 任何模 4 等于 3 的自然数都有一个模 4 等于 3 的素因子。
theorem exists_prime_factor_mod_4_eq_3 {n : Nat} (h : n % 4 = 3) :
    ∃ p : Nat, p.Prime ∧ p ∣ n ∧ p % 4 = 3 := by
  -- 若 `n` 本身是素数，直接取 `n`。
  by_cases np : n.Prime
  · use n
  -- 否则强归纳，在非平凡因子或互补因子中继续寻找。
  induction' n using Nat.strong_induction_on with n ih
  rw [Nat.prime_def_lt] at np
  push_neg at np
  -- 非素数给出一个非平凡因子 `m`。
  rcases np (two_le_of_mod_4_eq_3 h) with ⟨m, mltn, mdvdn, mne1⟩
  have mge2 : 2 ≤ m := by
    apply two_le _ mne1
    intro mz
    rw [mz, zero_dvd_iff] at mdvdn
    linarith
  -- 把 `n` 写成 `m * (n / m)`。
  have neq : m * (n / m) = n := Nat.mul_div_cancel' mdvdn
  -- 由乘积模 4 为 3，推出两个因子之一模 4 为 3。
  have : m % 4 = 3 ∨ n / m % 4 = 3 := by
    apply mod_4_eq_3_or_mod_4_eq_3
    rw [neq, h]
  rcases this with h1 | h1
  . sorry
  . sorry
example (m n : ℕ) (s : Finset ℕ) (h : m ∈ erase s n) : m ≠ n ∧ m ∈ s := by
  rwa [mem_erase] at h

-- `simp` 也会把 `m ∈ erase s n` 展开成 `m ≠ n ∧ m ∈ s`。
example (m n : ℕ) (s : Finset ℕ) (h : m ∈ erase s n) : m ≠ n ∧ m ∈ s := by
  simp at h
  assumption

-- 欧几里得型证明：模 4 等于 3 的素数也有无穷多个。
theorem primes_mod_4_eq_3_infinite : ∀ n, ∃ p > n, Nat.Prime p ∧ p % 4 = 3 := by
  -- 反设所有这样的素数都有上界。
  by_contra h
  push_neg at h
  rcases h with ⟨n, hn⟩
  -- 利用有界性，把所有 `p ≡ 3 mod 4` 的素数收集成一个有限集合 `s`。
  have : ∃ s : Finset Nat, ∀ p : ℕ, p.Prime ∧ p % 4 = 3 ↔ p ∈ s := by
    apply ex_finset_of_bounded
    use n
    contrapose! hn
    rcases hn with ⟨p, ⟨pp, p4⟩, pltn⟩
    exact ⟨p, pltn, pp, p4⟩
  rcases this with ⟨s, hs⟩
  -- 构造数 `4 * product + 3`，它模 4 等于 3。
  have h₁ : ((4 * ∏ i ∈ erase s 3, i) + 3) % 4 = 3 := by
    sorry
  -- 它有一个模 4 等于 3 的素因子 `p`。
  rcases exists_prime_factor_mod_4_eq_3 h₁ with ⟨p, pp, pdvd, p4eq⟩
  -- 由 `hs`，这个 `p` 必须在有限集合 `s` 里。
  have ps : p ∈ s := by
    sorry
  -- 构造时从乘积里擦除了 3，因此还要单独处理 `p ≠ 3`。
  have pne3 : p ≠ 3 := by
    sorry
  -- 若 `p ∈ erase s 3`，则 `p` 整除乘积部分。
  have : p ∣ 4 * ∏ i ∈ erase s 3, i := by
    sorry
  -- 同时 `p` 整除 `4 * product + 3`，所以 `p ∣ 3`。
  have : p ∣ 3 := by
    sorry
  -- 素数整除素数 3，推出 `p = 3`，与 `p ≠ 3` 矛盾。
  have : p = 3 := by
    sorry
  contradiction
