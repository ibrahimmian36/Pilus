import Erdos486

/-!
# Erdős 486 without the activation threshold

Millennium Research. Machine-checked companion to
`ERDOS486_THRESHOLD_THEOREM.md`.

We show that if the modulus is required positive but the activation
condition `n < m` is dropped, the assertion is FALSE. This isolates the
threshold: it is not a technical nicety, it is the hypothesis that makes
the problem hard.

The claim was asserted by GPT-5.2 and endorsed by T. Tao on
erdosproblems.com/486 (2026-01-11). Only the proof is ours.

Logarithmic-density definitions are reused from the `Erdos486`
development of Shouqiao Wang (MIT, commit d28713ac), so that the
statement here is expressed in exactly the terms of the verified
resolution of the real problem.
-/

open Filter Set

namespace MRThreshold

/-! ## The construction

`a j` starts a block, `b j = (a j)^10` ends it, `c j = (b j)^10` ends the
recovery window, and the next block starts past `c j`. Powers of ten give
`log b j = 10 * log a j` and `log c j = 10 * log b j` on the nose, which is
what the density estimates need. -/

def a : ℕ → ℕ
  | 0 => 3
  | (j + 1) => (((a j) ^ 10) ^ 10) + 1

def b (j : ℕ) : ℕ := (a j) ^ 10

def c (j : ℕ) : ℕ := (b j) ^ 10

/-- The modulus assigned to block `j`. Chosen larger than `b j` so that it
deletes the whole block outright, and large enough that its density
`|X| / n` is at most `2^-(j+1) / 100`. -/
def nn (j : ℕ) : ℕ := 100 * 2 ^ (j + 1) * b j

/-- The congruence system: modulus `nn j` forbids exactly the residues of
the block `[a j, b j]`. Every other modulus forbids nothing. -/
def badX : (n : ℕ) → Set (ZMod n) :=
  fun n => {z | ∃ j, n = nn j ∧ ∃ m : ℕ, a j ≤ m ∧ m ≤ b j ∧ z = (m : ZMod n)}

/-- Survivors when the modulus must be positive but there is NO activation
threshold. Compare `Erdos486.survivors`, which carries `(n : ℕ) < m`. -/
def survivorsNoThreshold (X : (n : ℕ) → Set (ZMod n)) : Set ℕ :=
  {m : ℕ | 0 < m ∧ ∀ n : ℕ, 0 < n → (m : ZMod n) ∉ X n}

/-! ## Basic growth facts -/

lemma a_pos (j : ℕ) : 0 < a j := by
  induction j with
  | zero => norm_num [a]
  | succ k ih => simp only [a]; positivity

lemma three_le_a (j : ℕ) : 3 ≤ a j := by
  induction j with
  | zero => norm_num [a]
  | succ k ih =>
      simp only [a]
      have h1 : (3:ℕ) ^ 10 ≤ (a k) ^ 10 := Nat.pow_le_pow_left ih 10
      have h2 : (3:ℕ) ≤ (a k) ^ 10 := le_trans (by norm_num) h1
      have h3 : (3:ℕ) ^ 10 ≤ ((a k) ^ 10) ^ 10 := Nat.pow_le_pow_left h2 10
      have h4 : (3:ℕ) ≤ ((a k) ^ 10) ^ 10 := le_trans (by norm_num) h3
      omega

lemma a_lt_b (j : ℕ) : a j < b j := by
  have h3 : 3 ≤ a j := three_le_a j
  have : a j ^ 1 < a j ^ 10 := by
    apply Nat.pow_lt_pow_right (by omega) (by norm_num)
  simpa [b] using this

lemma b_lt_c (j : ℕ) : b j < c j := by
  have h3 : 3 ≤ b j := le_trans (three_le_a j) (le_of_lt (a_lt_b j))
  have : b j ^ 1 < b j ^ 10 := by
    apply Nat.pow_lt_pow_right (by omega) (by norm_num)
  simpa [c] using this

lemma b_lt_nn (j : ℕ) : b j < nn j := by
  have hb : 0 < b j := lt_of_le_of_lt (Nat.zero_le _) (a_lt_b j)
  have h2 : 1 ≤ 2 ^ (j + 1) := Nat.one_le_two_pow
  have hcoef : 1 < 100 * 2 ^ (j + 1) := by nlinarith
  calc b j = 1 * b j := (one_mul _).symm
    _ < (100 * 2 ^ (j+1)) * b j := (Nat.mul_lt_mul_right hb).mpr hcoef
    _ = nn j := by rw [nn]

lemma c_lt_a_succ (j : ℕ) : c j < a (j + 1) := by
  simp only [a, c, b]; omega

lemma a_strictMono : StrictMono a := by
  apply strictMono_nat_of_lt_succ
  intro j
  have h1 := a_lt_b j
  have h2 := b_lt_c j
  have h3 := c_lt_a_succ j
  omega

lemma b_strictMono : StrictMono b := by
  intro i j h
  exact Nat.pow_lt_pow_left (a_strictMono h) (by norm_num)

lemma nn_strictMono : StrictMono nn := by
  intro i j h
  have hbij : b i < b j := b_strictMono h
  have hbi : 0 < b i := lt_of_le_of_lt (Nat.zero_le _) (a_lt_b i)
  have h2 : (2:ℕ) ^ (i + 1) ≤ 2 ^ (j + 1) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  have hpos : 0 < 100 * 2 ^ (i + 1) := by positivity
  simp only [nn]
  calc 100 * 2 ^ (i+1) * b i
      < 100 * 2 ^ (i+1) * b j := by
        exact Nat.mul_lt_mul_of_le_of_lt (le_refl _) hbij hpos
    _ ≤ 100 * 2 ^ (j+1) * b j := by
        gcongr

lemma nn_injective : Function.Injective nn := nn_strictMono.injective

/-- L1. `logSum` is monotone in the set. Every term is nonnegative and the
index set is the same, so this is termwise. -/
lemma logSum_mono_set {B C : Set ℕ} (h : B ⊆ C) (x : ℝ) :
    Erdos486.logSum B x ≤ Erdos486.logSum C x := by
  classical
  simp only [Erdos486.logSum]
  refine Finset.sum_le_sum ?_
  intro i _
  by_cases hiB : i ∈ B ∧ (i : ℝ) < x
  · rw [if_pos hiB, if_pos ⟨h hiB.1, hiB.2⟩]
  · rw [if_neg hiB]
    by_cases hiC : i ∈ C ∧ (i : ℝ) < x
    · rw [if_pos hiC]; positivity
    · rw [if_neg hiC]

/-- L2. If nothing in `B` lies between `y` and `x`, the two cutoffs agree.
The two integrands are equal pointwise, so the only real content is
discarding the tail of the longer range. -/
lemma logSum_eq_of_subset_below {B : Set ℕ} {x y : ℝ}
    (hyx : y ≤ x)
    (hsub : ∀ m : ℕ, m ∈ B → (m : ℝ) < x → (m : ℝ) < y) :
    Erdos486.logSum B x = Erdos486.logSum B y := by
  classical
  simp only [Erdos486.logSum]
  have hpoint : ∀ m : ℕ,
      (if m ∈ B ∧ (m : ℝ) < x then (m : ℝ)⁻¹ else 0)
        = (if m ∈ B ∧ (m : ℝ) < y then (m : ℝ)⁻¹ else 0) := by
    intro m
    by_cases hmB : m ∈ B
    · by_cases hmx : (m : ℝ) < x
      · rw [if_pos ⟨hmB, hmx⟩, if_pos ⟨hmB, hsub m hmB hmx⟩]
      · have hmy : ¬ (m : ℝ) < y := fun hc => hmx (lt_of_lt_of_le hc hyx)
        rw [if_neg (fun h => hmx h.2), if_neg (fun h => hmy h.2)]
    · rw [if_neg (fun h => hmB h.1), if_neg (fun h => hmB h.1)]
  simp only [hpoint]
  have hss : Finset.range ⌈y⌉₊ ⊆ Finset.range ⌈x⌉₊ := by
    intro k hk
    exact Finset.mem_range.mpr
      (lt_of_lt_of_le (Finset.mem_range.mp hk) (Nat.ceil_mono hyx))
  refine (Finset.sum_subset hss ?_).symm
  intro k _ hk
  have hky : (y : ℝ) ≤ (k : ℝ) := by
    have h1 : ⌈y⌉₊ ≤ k := by
      by_contra hc
      exact hk (Finset.mem_range.mpr (by omega))
    calc y ≤ (⌈y⌉₊ : ℝ) := Nat.le_ceil y
      _ ≤ (k : ℝ) := by exact_mod_cast h1
  exact if_neg (fun h => absurd h.2 (not_lt.mpr hky))

/-- L3. Interval lower bound, expressed with `range` sums so that Wang's
public cast bridge `sum_range_succ_natCast_inv_eq_harmonic` applies
directly. Going through `Finset.Icc` instead would drag the rational-valued
`harmonic` and its ℚ→ℝ coercion into every step. -/
lemma interval_lower {M N : ℕ} (hM : 1 ≤ M) (hMN : M ≤ N) :
    Real.log N - Real.log M - 1 ≤
      (∑ m ∈ Finset.range (N + 1), (m : ℝ)⁻¹)
        - (∑ m ∈ Finset.range (M + 1), (m : ℝ)⁻¹) := by
  rw [Erdos486.sum_range_succ_natCast_inv_eq_harmonic,
      Erdos486.sum_range_succ_natCast_inv_eq_harmonic]
  have hNpos : (0 : ℝ) < N := by
    have : 1 ≤ N := le_trans hM hMN
    exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one this
  have hlow : Real.log ((N : ℝ) + 1) ≤ (harmonic N : ℝ) := by
    have := log_add_one_le_harmonic N
    push_cast at this ⊢
    exact this
  have hup : (harmonic M : ℝ) ≤ 1 + Real.log M := harmonic_le_one_add_log M
  have hmono : Real.log (N : ℝ) ≤ Real.log ((N : ℝ) + 1) :=
    Real.log_le_log hNpos (by linarith)
  linarith

/-! ## Step 1: every block is deleted outright -/

theorem block_deleted {j m : ℕ} (h1 : a j ≤ m) (h2 : m ≤ b j) :
    m ∉ survivorsNoThreshold badX := by
  intro hm
  have hnpos : 0 < nn j := lt_of_le_of_lt (Nat.zero_le _) (b_lt_nn j)
  exact hm.2 (nn j) hnpos ⟨j, rfl, m, h1, h2, rfl⟩

/-! ## Step 2: a later block never disturbs an earlier integer.

This is the lemma that keeps the recovery estimate finite: without it the
sum over interfering moduli would be infinite at every scale. -/

theorem later_block_inert {i m : ℕ} (h : m < a i) :
    (m : ZMod (nn i)) ∉ badX (nn i) := by
  rintro ⟨j, hj, m', hm'1, hm'2, hz⟩
  -- `nn` is injective, so the witness block is `i` itself
  have hij : j = i := nn_injective hj.symm
  subst hij
  -- both `m` and `m'` are below the modulus, so equal residues force equality
  have hm_lt : m < nn j := lt_trans h (lt_of_le_of_lt (le_of_lt (a_lt_b j)) (b_lt_nn j))
  have hm'_lt : m' < nn j := lt_of_le_of_lt hm'2 (b_lt_nn j)
  have hmod : m ≡ m' [MOD nn j] := (ZMod.natCast_eq_natCast_iff m m' (nn j)).mp hz
  have : m = m' := by
    have h := hmod
    unfold Nat.ModEq at h
    rwa [Nat.mod_eq_of_lt hm_lt, Nat.mod_eq_of_lt hm'_lt] at h
  omega

/-! ## Step 4: the average falls at the end of each block -/

/-- Below `b j`, the only survivors are below `a j`: the block itself is
gone by Step 1. -/
lemma survivors_below_block {j m : ℕ}
    (hm : m ∈ survivorsNoThreshold badX) (hlt : (m : ℝ) < (b j : ℝ)) :
    (m : ℝ) < (a j : ℝ) := by
  by_contra hc
  push_neg at hc
  have h1 : a j ≤ m := by exact_mod_cast hc
  have h2 : m ≤ b j := by
    have : (m : ℝ) ≤ (b j : ℝ) := le_of_lt hlt
    exact_mod_cast this
  exact block_deleted h1 h2 hm

/-- L5. At `b j` the logarithmic average has fallen to `1/10` plus a term
that vanishes. The exponent ten is what makes `log (b j) = 10 * log (a j)`
exact, so no asymptotics are needed here. -/
theorem logAverage_block_le (j : ℕ) :
    Erdos486.logAverage (survivorsNoThreshold badX) (b j : ℝ)
      ≤ 1 / 10 + 1 / (10 * Real.log (a j)) := by
  have ha3 : (3 : ℝ) ≤ (a j : ℝ) := by exact_mod_cast three_le_a j
  have hapos : (0 : ℝ) < (a j : ℝ) := by linarith
  have hlogpos : 0 < Real.log (a j : ℝ) := Real.log_pos (by linarith)
  -- the cutoff may be lowered from b j to a j
  have hcut : Erdos486.logSum (survivorsNoThreshold badX) (b j : ℝ)
      = Erdos486.logSum (survivorsNoThreshold badX) (a j : ℝ) := by
    refine logSum_eq_of_subset_below ?_ ?_
    · exact_mod_cast le_of_lt (a_lt_b j)
    · intro m hmB hmx
      exact survivors_below_block hmB hmx
  -- and then bounded by the full harmonic mass below a j
  have hbound : Erdos486.logSum (survivorsNoThreshold badX) (a j : ℝ)
      ≤ 1 + Real.log (a j) :=
    Erdos486.logSum_natCast_le_one_add_log _ (a j)
  -- log (b j) = 10 * log (a j), exactly
  have hlogb : Real.log (b j : ℝ) = 10 * Real.log (a j : ℝ) := by
    have : ((b j : ℕ) : ℝ) = ((a j : ℕ) : ℝ) ^ 10 := by
      simp only [b]; push_cast; ring
    rw [this, Real.log_pow]
    push_cast; ring
  have hlogbpos : 0 < Real.log (b j : ℝ) := by rw [hlogb]; linarith
  unfold Erdos486.logAverage
  have h10L : (0 : ℝ) < 10 * Real.log (a j : ℝ) := by linarith
  have hRHS : (1 : ℝ) / 10 + 1 / (10 * Real.log (a j : ℝ))
      = (1 + Real.log (a j : ℝ)) / (10 * Real.log (a j : ℝ)) := by
    field_simp
    ring
  rw [hcut, hlogb, hRHS]
  first
    | exact (div_le_div_iff_right h10L).mpr hbound
    | exact (div_le_div_right h10L).mpr hbound
    | exact div_le_div_of_nonneg_right hbound h10L
    | gcongr

/-! ## Step 3: collateral is confined to sparse windows -/

/-- Collateral comes in windows. Anything deleted by modulus `nn i` beyond
the block itself sits in `[k * nn i, k * nn i + b i]` for some `k ≥ 1`. This
is the structural fact the density estimate rests on: the leftovers are
blocks of length at most `b i`, spaced `nn i` apart, so their mass is
governed by `b i / nn i = 1/(100 * 2^(i+1))`, in which the block length
cancels. -/
lemma collateral_window {i m : ℕ} (hm : b i < m) {r : ℕ}
    (hr2 : r ≤ b i) (hmod : m % nn i = r) :
    ∃ k : ℕ, 1 ≤ k ∧ k * nn i ≤ m ∧ m ≤ k * nn i + b i := by
  have hnpos : 0 < nn i := lt_of_le_of_lt (Nat.zero_le _) (b_lt_nn i)
  refine ⟨m / nn i, ?_, Nat.div_mul_le_self m (nn i), ?_⟩
  · rcases Nat.eq_zero_or_pos (m / nn i) with h0 | hpos
    · exfalso
      have hlt : m < nn i := by
        rcases Nat.div_eq_zero_iff.mp h0 with hz | hlt
        · omega
        · exact hlt
      rw [Nat.mod_eq_of_lt hlt] at hmod
      omega
    · exact hpos
  · have hdm : nn i * (m / nn i) + m % nn i = m := Nat.div_add_mod m (nn i)
    rw [hmod] at hdm
    have hkey : m / nn i * nn i + r = m := by rw [mul_comm]; exact hdm
    omega

/-- A2/A3. One window of collateral. Every element of
`[k * nn j, k * nn j + b j]` is at least `k * nn j`, and there are at most
`b j + 1` of them, so the window contributes at most
`(b j + 1) / (k * nn j)`. -/
lemma window_sum_le (j k : ℕ) (hk : 1 ≤ k) :
    ∑ m ∈ Finset.Icc (k * nn j) (k * nn j + b j), (m : ℝ)⁻¹
      ≤ (b j + 1) / (k * nn j) := by
  have hnpos : 0 < nn j := lt_of_le_of_lt (Nat.zero_le _) (b_lt_nn j)
  have hkn : 0 < k * nn j := Nat.mul_pos hk hnpos
  have hkn' : (0 : ℝ) < ((k * nn j : ℕ) : ℝ) := by exact_mod_cast hkn
  have hcard : (Finset.Icc (k * nn j) (k * nn j + b j)).card = b j + 1 := by
    rw [Nat.card_Icc]; omega
  have hterm : ∀ m ∈ Finset.Icc (k * nn j) (k * nn j + b j),
      (m : ℝ)⁻¹ ≤ ((k * nn j : ℕ) : ℝ)⁻¹ := by
    intro m hm
    rw [Finset.mem_Icc] at hm
    have hle : ((k * nn j : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm.1
    gcongr
  calc ∑ m ∈ Finset.Icc (k * nn j) (k * nn j + b j), (m : ℝ)⁻¹
      ≤ ∑ _m ∈ Finset.Icc (k * nn j) (k * nn j + b j),
          ((k * nn j : ℕ) : ℝ)⁻¹ := Finset.sum_le_sum hterm
    _ = ((b j : ℝ) + 1) * ((k * nn j : ℕ) : ℝ)⁻¹ := by
        rw [Finset.sum_const, nsmul_eq_mul, hcard]
        push_cast
        ring
    _ = ((b j : ℝ) + 1) / ((k : ℝ) * (nn j : ℝ)) := by
        rw [div_eq_mul_inv]
        push_cast
        ring

/-- A4. Summing the windows. The factor `(b j + 1)/nn j` comes out front,
and what remains is a harmonic sum. Note the block length cancels against
`nn j`, so this bound needs no choice of parameters: it is forced by the
definition of `nn`. -/
lemma collateral_sum_le (j K : ℕ) :
    ∑ k ∈ Finset.Icc 1 K, ((b j : ℝ) + 1) / ((k : ℝ) * (nn j : ℝ))
      ≤ ((b j : ℝ) + 1) / (nn j : ℝ) * (1 + Real.log K) := by
  have hnpos : 0 < nn j := lt_of_le_of_lt (Nat.zero_le _) (b_lt_nn j)
  have hn' : (0 : ℝ) < (nn j : ℝ) := by exact_mod_cast hnpos
  have hbpos : (0 : ℝ) ≤ (b j : ℝ) + 1 := by positivity
  -- the k = 0 term of a `range` sum vanishes, so Icc and range agree
  have hsplit : Finset.range (K + 1) = insert 0 (Finset.Icc 1 K) := by
    ext k
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  have hzero : (0 : ℕ) ∉ Finset.Icc 1 K := by simp
  have hharm : ∑ k ∈ Finset.Icc 1 K, ((k : ℝ))⁻¹ ≤ 1 + Real.log K := by
    have hr : ∑ k ∈ Finset.range (K + 1), ((k : ℝ))⁻¹
        = ∑ k ∈ Finset.Icc 1 K, ((k : ℝ))⁻¹ := by
      rw [hsplit, Finset.sum_insert hzero]
      simp
    rw [← hr, Erdos486.sum_range_succ_natCast_inv_eq_harmonic]
    exact harmonic_le_one_add_log K
  calc ∑ k ∈ Finset.Icc 1 K, ((b j : ℝ) + 1) / ((k : ℝ) * (nn j : ℝ))
      = ((b j : ℝ) + 1) / (nn j : ℝ) * ∑ k ∈ Finset.Icc 1 K, ((k : ℝ))⁻¹ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro k _
        field_simp
    _ ≤ ((b j : ℝ) + 1) / (nn j : ℝ) * (1 + Real.log K) := by
        have : (0 : ℝ) ≤ ((b j : ℝ) + 1) / (nn j : ℝ) := by positivity
        exact mul_le_mul_of_nonneg_left hharm this

/-! ## Step C1: the two evaluation sequences diverge

Both `b` and `c` are strictly monotone sequences of naturals, so they
exceed their index and tend to infinity. This is what lets a bound holding
at every `b j` control the liminf, and one holding at every `c j` control
the limsup. -/

lemma c_strictMono : StrictMono c := by
  intro i j h
  exact Nat.pow_lt_pow_left (b_strictMono h) (by norm_num)

lemma tendsto_b_atTop : Filter.Tendsto (fun j => (b j : ℝ)) Filter.atTop Filter.atTop := by
  have hnat : Filter.Tendsto b Filter.atTop Filter.atTop :=
    b_strictMono.tendsto_atTop
  exact tendsto_natCast_atTop_atTop.comp hnat

lemma tendsto_c_atTop : Filter.Tendsto (fun j => (c j : ℝ)) Filter.atTop Filter.atTop := by
  have hnat : Filter.Tendsto c Filter.atTop Filter.atTop :=
    c_strictMono.tendsto_atTop
  exact tendsto_natCast_atTop_atTop.comp hnat

lemma tendsto_log_a_atTop :
    Filter.Tendsto (fun j => Real.log (a j : ℝ)) Filter.atTop Filter.atTop := by
  have hnat : Filter.Tendsto a Filter.atTop Filter.atTop :=
    a_strictMono.tendsto_atTop
  exact Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hnat)

/-! ## The liminf half of the conclusion -/

/-- The logarithmic average drops below `1/10 + ε` arbitrarily late, for
every `ε`, so its liminf is at most `1/10`. Boundedness comes from Wang's
`logAverage_isBoundedUnder_ge`, which is why we do not re-derive it. -/
theorem liminf_le_one_tenth :
    Filter.liminf (Erdos486.logAverage (survivorsNoThreshold badX)) Filter.atTop
      ≤ 1 / 10 := by
  refine le_of_forall_pos_le_add ?_
  intro ε hε
  -- eventually in j the error term 1/(10 log (a j)) is below ε
  have hsmall : ∀ᶠ j : ℕ in Filter.atTop,
      Erdos486.logAverage (survivorsNoThreshold badX) (b j : ℝ) ≤ 1 / 10 + ε := by
    have hlog := tendsto_log_a_atTop
    have : ∀ᶠ j : ℕ in Filter.atTop, 1 / (10 * Real.log (a j : ℝ)) ≤ ε := by
      have h10 : Filter.Tendsto (fun j => 10 * Real.log (a j : ℝ))
          Filter.atTop Filter.atTop :=
        Filter.Tendsto.const_mul_atTop (by norm_num : (0:ℝ) < 10) hlog
      filter_upwards [h10.eventually_ge_atTop (1 / ε)] with j hj
      have hinv : (0 : ℝ) < 1 / ε := by positivity
      have hpos : 0 < 10 * Real.log (a j : ℝ) := lt_of_lt_of_le hinv hj
      rw [div_le_iff₀ hpos]
      calc (1 : ℝ) = ε * (1 / ε) := by field_simp
        _ ≤ ε * (10 * Real.log (a j : ℝ)) :=
            mul_le_mul_of_nonneg_left hj hε.le
    filter_upwards [this] with j hj
    exact le_trans (logAverage_block_le j) (by linarith)
  -- push it along b, which tends to infinity
  have hmapped : ∀ᶠ x : ℝ in Filter.map (fun j => (b j : ℝ)) Filter.atTop,
      Erdos486.logAverage (survivorsNoThreshold badX) x ≤ 1 / 10 + ε := hsmall
  have hfreq : ∃ᶠ x : ℝ in Filter.atTop,
      Erdos486.logAverage (survivorsNoThreshold badX) x ≤ 1 / 10 + ε :=
    (hmapped.frequently).filter_mono tendsto_b_atTop
  exact Filter.liminf_le_of_frequently_le hfreq
    (Erdos486.logAverage_isBoundedUnder_ge _)

/-! ## Wiring: what a deletion inside the recovery window must look like

The bridge from `collateral_window` to the actual survivor set. Above
`b j` and below `c j`, every deletion is collateral from one of the
finitely many moduli `nn 0, …, nn j`. Step 2 is what bounds the index;
without it the disjunction would range over all `i`. -/

lemma deleted_in_recovery {j m : ℕ} (hlo : b j < m) (hhi : m < c j)
    (hdel : m ∉ survivorsNoThreshold badX) :
    ∃ i ≤ j, ∃ k : ℕ, 1 ≤ k ∧ k * nn i ≤ m ∧ m ≤ k * nn i + b i := by
  have hmpos : 0 < m := lt_of_le_of_lt (Nat.zero_le _) hlo
  have hex : ∃ n : ℕ, 0 < n ∧ (m : ZMod n) ∈ badX n := by
    by_contra hc
    push_neg at hc
    exact hdel ⟨hmpos, fun n hn => hc n hn⟩
  obtain ⟨n, hnpos, hmem⟩ := hex
  obtain ⟨i, hni, r, hr1, hr2, hzr⟩ := hmem
  subst hni
  have hij : i ≤ j := by
    by_contra hgt
    push_neg at hgt
    have hlt : m < a i := by
      have h1 : c j < a (j + 1) := c_lt_a_succ j
      have h2 : a (j + 1) ≤ a i := a_strictMono.monotone hgt
      omega
    exact later_block_inert hlt ⟨i, rfl, r, hr1, hr2, hzr⟩
  have hrlt : r < nn i := lt_of_le_of_lt hr2 (b_lt_nn i)
  have hmod : m % nn i = r := by
    have hmodeq : m ≡ r [MOD nn i] := (ZMod.natCast_eq_natCast_iff m r (nn i)).mp hzr
    have h := hmodeq
    unfold Nat.ModEq at h
    rwa [Nat.mod_eq_of_lt hrlt] at h
  have hbi : b i < m := lt_of_le_of_lt (b_strictMono.monotone hij) hlo
  obtain ⟨k, hk1, hk2, hk3⟩ := collateral_window hbi hr2 hmod
  exact ⟨i, hij, k, hk1, hk2, hk3⟩

/-- Mathlib has `Finset.sum_biUnion` only for pairwise-disjoint families.
Our windows may overlap, so we need the inequality version for a
nonnegative summand. Proved by induction using `sum_union_inter`. -/
lemma sum_biUnion_le_of_nonneg {β : Type*} [DecidableEq β]
    (s : Finset ℕ) (t : ℕ → Finset β) (f : β → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ i ∈ s, ∑ x ∈ t i, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert ha]
      have hui : ∑ x ∈ t a ∪ s.biUnion t, f x + ∑ x ∈ t a ∩ s.biUnion t, f x
          = ∑ x ∈ t a, f x + ∑ x ∈ s.biUnion t, f x :=
        Finset.sum_union_inter
      have hinter : 0 ≤ ∑ x ∈ t a ∩ s.biUnion t, f x :=
        Finset.sum_nonneg fun x _ => hf x
      linarith [ih]

/-! ## B2: bounding the mass deleted inside a recovery window

The deletions in `(b j, c j)` are covered by finitely many windows, one
family per modulus `nn i` with `i ≤ j`. Summing the window bound over that
family is what turns `collateral_sum_le` into a statement about the actual
survivor set. -/

open scoped Classical in
/-- Every window that can contain a deletion below `c j`. -/
noncomputable def coverFinset (j : ℕ) : Finset ℕ :=
  (Finset.range (j + 1)).biUnion fun i =>
    (Finset.Icc 1 (c j)).biUnion fun k =>
      Finset.Icc (k * nn i) (k * nn i + b i)

open scoped Classical in
lemma deleted_subset_cover (j : ℕ) :
    (Finset.Ioo (b j) (c j)).filter (fun m => m ∉ survivorsNoThreshold badX)
      ⊆ coverFinset j := by
  intro m hm
  simp only [Finset.mem_filter, Finset.mem_Ioo] at hm
  obtain ⟨⟨hlo, hhi⟩, hdel⟩ := hm
  obtain ⟨i, hij, k, hk1, hk2, hk3⟩ := deleted_in_recovery hlo hhi hdel
  have hnpos : 0 < nn i := lt_of_le_of_lt (Nat.zero_le _) (b_lt_nn i)
  have hkle : k ≤ c j := by
    have : k ≤ k * nn i := Nat.le_mul_of_pos_right k hnpos
    omega
  simp only [coverFinset, Finset.mem_biUnion, Finset.mem_range,
    Finset.mem_Icc]
  exact ⟨i, by omega, k, ⟨hk1, hkle⟩, hk2, hk3⟩

open scoped Classical in
/-- B2. The total mass deleted strictly inside a recovery window, bounded
by the window sums of the finitely many moduli that can reach it. -/
lemma deleted_mass_le (j : ℕ) :
    ∑ m ∈ (Finset.Ioo (b j) (c j)).filter
        (fun m => m ∉ survivorsNoThreshold badX), (m : ℝ)⁻¹
      ≤ ∑ i ∈ Finset.range (j + 1),
          ((b i : ℝ) + 1) / (nn i : ℝ) * (1 + Real.log (c j : ℝ)) := by
  have hnn : ∀ x : ℕ, (0 : ℝ) ≤ (x : ℝ)⁻¹ := fun x => by positivity
  calc ∑ m ∈ (Finset.Ioo (b j) (c j)).filter
          (fun m => m ∉ survivorsNoThreshold badX), (m : ℝ)⁻¹
      ≤ ∑ m ∈ coverFinset j, (m : ℝ)⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg (deleted_subset_cover j)
          (fun x _ _ => hnn x)
    _ ≤ ∑ i ∈ Finset.range (j + 1),
          ∑ m ∈ (Finset.Icc 1 (c j)).biUnion
            (fun k => Finset.Icc (k * nn i) (k * nn i + b i)), (m : ℝ)⁻¹ := by
        exact sum_biUnion_le_of_nonneg _ _ _ hnn
    _ ≤ ∑ i ∈ Finset.range (j + 1),
          ∑ k ∈ Finset.Icc 1 (c j),
            ∑ m ∈ Finset.Icc (k * nn i) (k * nn i + b i), (m : ℝ)⁻¹ := by
        refine Finset.sum_le_sum ?_
        intro i _
        exact sum_biUnion_le_of_nonneg _ _ _ hnn
    _ ≤ ∑ i ∈ Finset.range (j + 1),
          ∑ k ∈ Finset.Icc 1 (c j), ((b i : ℝ) + 1) / ((k : ℝ) * (nn i : ℝ)) := by
        refine Finset.sum_le_sum ?_
        intro i _
        refine Finset.sum_le_sum ?_
        intro k hk
        exact window_sum_le i k (Finset.mem_Icc.mp hk).1
    _ ≤ ∑ i ∈ Finset.range (j + 1),
          ((b i : ℝ) + 1) / (nn i : ℝ) * (1 + Real.log (c j : ℝ)) := by
        refine Finset.sum_le_sum ?_
        intro i _
        exact collateral_sum_le i (c j)

/-- The densities sum to a constant, with no dependence on `j`. This is
where the definition `nn i = 100 * 2^(i+1) * b i` pays off: the block
length cancels, leaving a geometric series. -/
lemma density_sum_le (j : ℕ) :
    ∑ i ∈ Finset.range (j + 1), ((b i : ℝ) + 1) / (nn i : ℝ) ≤ 1 / 50 := by
  have hterm : ∀ i ∈ Finset.range (j + 1),
      ((b i : ℝ) + 1) / (nn i : ℝ) ≤ (1 / 100) * (1 / 2) ^ i := by
    intro i _
    have hb1 : (1 : ℝ) ≤ (b i : ℝ) := by
      have h3 : 3 ≤ a i := three_le_a i
      have hab : a i < b i := a_lt_b i
      have hone : 1 ≤ b i := by omega
      exact_mod_cast hone
    have hbpos : (0 : ℝ) < (b i : ℝ) := by linarith
    have hnn : (nn i : ℝ) = 100 * 2 ^ (i + 1) * (b i : ℝ) := by
      simp only [nn]; push_cast; ring
    rw [hnn, div_le_iff₀ (by positivity)]
    have h2 : (0 : ℝ) < 2 ^ i := by positivity
    have hpow : (1 / 2 : ℝ) ^ i = 1 / 2 ^ i := by
      rw [div_pow]; norm_num
    rw [hpow]
    have hexp : (2 : ℝ) ^ (i + 1) = 2 * 2 ^ i := by ring
    rw [hexp]
    field_simp
    nlinarith [hb1, h2]
  calc ∑ i ∈ Finset.range (j + 1), ((b i : ℝ) + 1) / (nn i : ℝ)
      ≤ ∑ i ∈ Finset.range (j + 1), (1 / 100) * (1 / 2 : ℝ) ^ i :=
        Finset.sum_le_sum hterm
    _ = (1 / 100) * ∑ i ∈ Finset.range (j + 1), (1 / 2 : ℝ) ^ i := by
        rw [Finset.mul_sum]
    _ ≤ (1 / 100) * 2 := by
        have hgeo : ∑ i ∈ Finset.range (j + 1), (1 / 2 : ℝ) ^ i ≤ 2 := by
          first
            | exact sum_geometric_two_le _
            | · rw [geom_sum_eq (by norm_num)]
                have : (0:ℝ) < 1 - 1/2 := by norm_num
                rw [div_le_iff₀ this]
                nlinarith [pow_nonneg (by norm_num : (0:ℝ) ≤ 1/2) (j+1)]
        linarith
    _ = 1 / 50 := by norm_num

open scoped Classical in
/-- `logSum` at `c j` is at least the mass of the survivors strictly inside
the recovery window. Everything else it counts is nonnegative. -/
lemma logSum_ge_window (j : ℕ) :
    ∑ m ∈ (Finset.Ioo (b j) (c j)).filter
        (fun m => m ∈ survivorsNoThreshold badX), (m : ℝ)⁻¹
      ≤ Erdos486.logSum (survivorsNoThreshold badX) (c j : ℝ) := by
  simp only [Erdos486.logSum]
  have hsub : (Finset.Ioo (b j) (c j)).filter
      (fun m => m ∈ survivorsNoThreshold badX) ⊆ Finset.range ⌈(c j : ℝ)⌉₊ := by
    intro m hm
    simp only [Finset.mem_filter, Finset.mem_Ioo] at hm
    refine Finset.mem_range.mpr (lt_of_lt_of_le hm.1.2 ?_)
    exact Nat.le_ceil _ |>.trans (le_refl _) |>.trans (le_refl _) |>.trans
      (by exact_mod_cast Nat.le_ceil ((c j : ℝ)))
  have heq : ∀ m ∈ (Finset.Ioo (b j) (c j)).filter
      (fun m => m ∈ survivorsNoThreshold badX),
      (m : ℝ)⁻¹ = if m ∈ survivorsNoThreshold badX ∧ (m : ℝ) < (c j : ℝ)
                   then (m : ℝ)⁻¹ else 0 := by
    intro m hm
    simp only [Finset.mem_filter, Finset.mem_Ioo] at hm
    have hlt : (m : ℝ) < (c j : ℝ) := by exact_mod_cast hm.1.2
    rw [if_pos ⟨hm.2, hlt⟩]
  rw [Finset.sum_congr rfl heq]
  refine Finset.sum_le_sum_of_subset_of_nonneg hsub ?_
  intro x _ _
  positivity

/-- Mass of an open integer interval. Stated for `Ioo` because that is the
shape `deleted_in_recovery` needs, and derived from the same harmonic
bounds as `interval_lower`. -/
lemma Ioo_mass_ge {M N : ℕ} (hM : 1 ≤ M) (hMN : M < N) :
    Real.log N - Real.log M - 1 ≤ ∑ m ∈ Finset.Ioo M N, (m : ℝ)⁻¹ := by
  have hsub : Finset.range (M + 1) ⊆ Finset.range N := by
    intro k hk
    exact Finset.mem_range.mpr
      (lt_of_lt_of_le (Finset.mem_range.mp hk) (by omega))
  have hsdiff : Finset.range N \ Finset.range (M + 1) = Finset.Ioo M N := by
    ext k
    simp only [Finset.mem_sdiff, Finset.mem_range, Finset.mem_Ioo]
    omega
  have hsplit : ∑ m ∈ Finset.Ioo M N, (m : ℝ)⁻¹
      = (∑ m ∈ Finset.range N, (m : ℝ)⁻¹)
        - ∑ m ∈ Finset.range (M + 1), (m : ℝ)⁻¹ := by
    rw [← hsdiff, Finset.sum_sdiff_eq_sub hsub]
  have hN1 : 1 ≤ N := by omega
  have hNeq : N - 1 + 1 = N := by omega
  have hN : Finset.range N = Finset.range ((N - 1) + 1) := by
    rw [hNeq]
  have hlow : Real.log N ≤ ∑ m ∈ Finset.range N, (m : ℝ)⁻¹ := by
    rw [hN, Erdos486.sum_range_succ_natCast_inv_eq_harmonic]
    have h := log_add_one_le_harmonic (N - 1)
    rwa [hNeq] at h
  have hup : ∑ m ∈ Finset.range (M + 1), (m : ℝ)⁻¹ ≤ 1 + Real.log M := by
    rw [Erdos486.sum_range_succ_natCast_inv_eq_harmonic]
    exact harmonic_le_one_add_log M
  linarith

open scoped Classical in
/-- B3. At `c j` the logarithmic average has recovered to `22/25` up to a
vanishing term. The constant is `1 - 1/10 - 1/50`: the block costs `1/10`
because `log c j = 10 log b j`, and all collateral together costs `1/50`. -/
theorem logAverage_recovery_ge (j : ℕ) :
    (22 : ℝ) / 25 - (51 / 50) / Real.log (c j : ℝ)
      ≤ Erdos486.logAverage (survivorsNoThreshold badX) (c j : ℝ) := by
  have hb3 : (3 : ℝ) ≤ (b j : ℝ) := by
    have : 3 ≤ b j := le_trans (three_le_a j) (le_of_lt (a_lt_b j))
    exact_mod_cast this
  have hbpos : (0 : ℝ) < (b j : ℝ) := by linarith
  have hlogb : 0 < Real.log (b j : ℝ) := Real.log_pos (by linarith)
  have hlogc : Real.log (c j : ℝ) = 10 * Real.log (b j : ℝ) := by
    have hcb : ((c j : ℕ) : ℝ) = ((b j : ℕ) : ℝ) ^ 10 := by
      simp only [c]; push_cast; ring
    rw [hcb, Real.log_pow]; push_cast; ring
  have hlogcpos : 0 < Real.log (c j : ℝ) := by rw [hlogc]; linarith
  -- split the window into survivors and deletions
  have hsplit : ∑ m ∈ Finset.Ioo (b j) (c j), (m : ℝ)⁻¹
      = (∑ m ∈ (Finset.Ioo (b j) (c j)).filter
            (fun m => m ∈ survivorsNoThreshold badX), (m : ℝ)⁻¹)
        + ∑ m ∈ (Finset.Ioo (b j) (c j)).filter
            (fun m => m ∉ survivorsNoThreshold badX), (m : ℝ)⁻¹ := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.Ioo (b j) (c j))
      (fun m => m ∈ survivorsNoThreshold badX)]
  -- the deletions cost at most (1/50)(1 + log c j)
  have hdel : ∑ m ∈ (Finset.Ioo (b j) (c j)).filter
      (fun m => m ∉ survivorsNoThreshold badX), (m : ℝ)⁻¹
      ≤ (1 / 50) * (1 + Real.log (c j : ℝ)) := by
    refine le_trans (deleted_mass_le j) ?_
    rw [← Finset.sum_mul]
    have hpos : (0 : ℝ) ≤ 1 + Real.log (c j : ℝ) := by linarith
    exact mul_le_mul_of_nonneg_right (density_sum_le j) hpos
  -- the window itself carries at least log c j - log b j - 1
  have hwin : Real.log (c j : ℝ) - Real.log (b j : ℝ) - 1
      ≤ ∑ m ∈ Finset.Ioo (b j) (c j), (m : ℝ)⁻¹ := by
    refine Ioo_mass_ge ?_ (b_lt_c j)
    have : 3 ≤ b j := le_trans (three_le_a j) (le_of_lt (a_lt_b j))
    omega
  have hnum : Real.log (c j : ℝ) - Real.log (b j : ℝ) - 1
      - (1 / 50) * (1 + Real.log (c j : ℝ))
      ≤ Erdos486.logSum (survivorsNoThreshold badX) (c j : ℝ) :=
    le_trans (by linarith) (logSum_ge_window j)
  unfold Erdos486.logAverage
  rw [le_div_iff₀ hlogcpos]
  have hexp : ((22 : ℝ) / 25 - (51 / 50) / Real.log (c j : ℝ))
      * Real.log (c j : ℝ)
      = (22 / 25) * Real.log (c j : ℝ) - 51 / 50 := by
    field_simp
  rw [hexp, hlogc]
  linarith [hnum, hlogc]

lemma tendsto_log_c_atTop :
    Filter.Tendsto (fun j => Real.log (c j : ℝ)) Filter.atTop Filter.atTop :=
  Real.tendsto_log_atTop.comp tendsto_c_atTop

/-- The limsup half, mirroring `liminf_le_one_tenth`. -/
theorem le_limsup_twentytwo_twentyfifths :
    (22 : ℝ) / 25
      ≤ Filter.limsup (Erdos486.logAverage (survivorsNoThreshold badX))
          Filter.atTop := by
  refine le_of_forall_pos_le_add ?_
  intro ε hε
  have hbig : ∀ᶠ j : ℕ in Filter.atTop,
      (22 : ℝ) / 25 - ε
        ≤ Erdos486.logAverage (survivorsNoThreshold badX) (c j : ℝ) := by
    have hsmall : ∀ᶠ j : ℕ in Filter.atTop,
        (51 / 50 : ℝ) / Real.log (c j : ℝ) ≤ ε := by
      filter_upwards [tendsto_log_c_atTop.eventually_ge_atTop ((51 / 50) / ε)]
        with j hj
      have hinv : (0 : ℝ) < (51 / 50) / ε := by positivity
      have hpos : 0 < Real.log (c j : ℝ) := lt_of_lt_of_le hinv hj
      rw [div_le_iff₀ hpos]
      calc (51 / 50 : ℝ) = ε * ((51 / 50) / ε) := by field_simp
        _ ≤ ε * Real.log (c j : ℝ) := mul_le_mul_of_nonneg_left hj hε.le
    filter_upwards [hsmall] with j hj
    have hrec := logAverage_recovery_ge j
    linarith
  have hmapped : ∀ᶠ x : ℝ in Filter.map (fun j => (c j : ℝ)) Filter.atTop,
      (22 : ℝ) / 25 - ε
        ≤ Erdos486.logAverage (survivorsNoThreshold badX) x := hbig
  have hfreq : ∃ᶠ x : ℝ in Filter.atTop,
      (22 : ℝ) / 25 - ε
        ≤ Erdos486.logAverage (survivorsNoThreshold badX) x :=
    (hmapped.frequently).filter_mono tendsto_c_atTop
  have hlim := Filter.le_limsup_of_frequently_le hfreq
    (Erdos486.logAverage_isBoundedUnder_le _)
  linarith

/-- Erdős 486 without the activation threshold: the survivor set of this
congruence system has no logarithmic density. -/
theorem no_log_density :
    ¬ ∃ d : ℝ, Erdos486.HasLogDensity (survivorsNoThreshold badX) d := by
  rintro ⟨d, hd⟩
  have hlim : Filter.liminf (Erdos486.logAverage (survivorsNoThreshold badX))
      Filter.atTop = d := hd.liminf_eq
  have hlims : Filter.limsup (Erdos486.logAverage (survivorsNoThreshold badX))
      Filter.atTop = d := hd.limsup_eq
  have h1 : d ≤ 1 / 10 := hlim ▸ liminf_le_one_tenth
  have h2 : (22 : ℝ) / 25 ≤ d := hlims ▸ le_limsup_twentytwo_twentyfifths
  linarith

/-- The assertion with the modulus required positive but no activation
threshold is FALSE. Compare `Erdos486.Erdos486Assertion`, which carries
both guards and is the real problem. -/
theorem not_assertion_noThreshold :
    ¬ ∀ X : (n : ℕ) → Set (ZMod n),
        ∃ d : ℝ, Erdos486.HasLogDensity (survivorsNoThreshold X) d := by
  intro h
  exact no_log_density (h badX)

end MRThreshold

#print axioms MRThreshold.not_assertion_noThreshold
#print axioms MRThreshold.no_log_density
#print axioms MRThreshold.le_limsup_twentytwo_twentyfifths
#print axioms MRThreshold.logAverage_recovery_ge
#print axioms MRThreshold.Ioo_mass_ge
#print axioms MRThreshold.logSum_ge_window
#print axioms MRThreshold.density_sum_le
#print axioms MRThreshold.deleted_mass_le
#print axioms MRThreshold.sum_biUnion_le_of_nonneg
#print axioms MRThreshold.deleted_subset_cover
#print axioms MRThreshold.deleted_in_recovery
#print axioms MRThreshold.liminf_le_one_tenth
#print axioms MRThreshold.tendsto_b_atTop
#print axioms MRThreshold.tendsto_c_atTop
#print axioms MRThreshold.tendsto_log_a_atTop
#print axioms MRThreshold.collateral_sum_le
#print axioms MRThreshold.window_sum_le
#print axioms MRThreshold.collateral_window
#print axioms MRThreshold.logSum_mono_set
#print axioms MRThreshold.interval_lower
#print axioms MRThreshold.logAverage_block_le
#print axioms MRThreshold.block_deleted
#print axioms MRThreshold.later_block_inert
#print axioms MRThreshold.nn_injective
