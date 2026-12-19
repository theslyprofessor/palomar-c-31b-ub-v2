module

public import Mathlib.Tactic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecificLimits.Normed

/-!
# C_31b_ub_v2: Kernel-Verified Upper Bound on the Four-Letter Chvatal-Sankoff Constant

Formalizes and kernel-verifies in Lean 4 + Mathlib the exact rational certificate
establishing the new record upper bound on the four-letter Chvatal-Sankoff constant
`C_31b = γ_4`:
$$
C_{31b} \le \frac{2\log(4z) + 3 \cdot 4^{-13}\Delta}{\log \lambda}
< \frac{677442958670554}{10^{15}} = 0.677442958670554^*.
$$

Key results proved (zero `sorry`, zero `native_decide`, zero custom axioms):
1. **Atanh Logarithm Enclosure Engine** (`le_log_one_add_div_one_sub`,
   `log_one_add_div_one_sub_le`): For all `v ∈ [0, 1)` and `N : ℕ`,
   $$\sum_{k=0}^{N-1} \frac{2 v^{2k+1}}{2k+1} \le \log\frac{1+v}{1-v}
     \le \sum_{k=0}^{N-1} \frac{2 v^{2k+1}}{2k+1} + \frac{2 v^{2N+1}}{(2N+1)(1-v^2)},$$
   proved via `HasDerivAt` and `monotoneOn_of_deriv_nonneg`.
2. **Exact Parameter Ordering & `lcsuf` Preimage Weight Bound**
   (`param_order`, `lcsuf_preimage_bound`):
   Certifies `0 < z < r < 1/4`, `0 < q < 1`, `kappa > 1`, `0 < v_star < 1`,
   `0 < theta < 1`, `H > 0`, `M_0 > 0`, `M_tot > 0`, and for all `u : ℕ`,
   `(z^2 / lam) * z^u * ((1 - 3*z^2) / (1 - 3*z)^2) ≤ r * kappa`.
3. **Universal Slice-Mass Identity & Balance** (`sliceMass_eq`, `hasSum_sliceMass`,
   `hasSum_sliceMass_mul_f`):
   Proves the exact slice-mass formula for **all** `t : ℕ`, proves
   `∑' t, sliceMass t = M_tot` (`Q_dist` is a probability distribution), and
   `∑' t, sliceMass t * f t = 0`.
4. **Universal Sign-Change & Prefix-Extension Monotonicity** (`f_pos_of_ge_two`,
   `prefix_extension_growth`):
   Proves `f 0 < 0`, `f 1 < 0`, `∀ t ≥ 2, f t > 0`, and
   `∀ t ≥ 1, g t / g (t - 1) < 1 / (4 * r) < 1 / (4 * z)`.
5. **Universal Max-Flow Lower-Set Positivity** (`Z_zero_neg`, `Z_one_neg`,
   `Z_pos_of_ge_two`, `maxflow_lower_set_pos`):
   Proves `Summable` for `Z m` and `B m` for all `m : ℕ`, certifies `Z 0 < 0`,
   `Z 1 < 0`, `∀ m ≥ 2, Z m > 0`, and proves the exact lower-set max-flow
   inequality strictly positive for **all** `m ≥ 1` (finite certification for
   `m = 1..6`, analytic positivity for `m ≥ 7`).
6. **Master Certificate** (`c31b_ub_v2_master_theorem`, `c31b_ub_v2_beats_live`):
   Proves `Delta ≥ 1521959 / 2000000000 > 0`,
   `(2 * Real.log (4 * z) + (3 / 4 ^ 13) * Delta) / Real.log lam < 677442958670554 / 10 ^ 15`,
   and strict improvement over `[Tir2026-31b-v2]` (`677442958690899 / 10^15`).
-/

namespace PalomarBase.C_31b_ub_v2

noncomputable section

open scoped BigOperators
open Finset

/-! ## Section 1: Rigorous Atanh Logarithm Enclosure Engine -/

/-- Partial sum of the atanh series for `log ((1 + v) / (1 - v))`. -/
@[expose] public def atanhSum (N : ℕ) (v : ℝ) : ℝ :=
  ∑ k ∈ range N, 2 * v ^ (2 * k + 1) / (2 * k + 1 : ℝ)

public lemma hasDerivAt_atanhSum (N : ℕ) (t : ℝ) :
    HasDerivAt (atanhSum N) (∑ k ∈ range N, 2 * t ^ (2 * k)) t := by
  unfold atanhSum
  have hterm : ∀ k ∈ range N,
      HasDerivAt (fun x : ℝ => 2 * x ^ (2 * k + 1) / (2 * k + 1 : ℝ)) (2 * t ^ (2 * k)) t := by
    intro k _
    have hp : HasDerivAt (fun x : ℝ => x ^ (2 * k + 1)) (((2 * k + 1 : ℕ) : ℝ) * t ^ (2 * k)) t := by
      simpa using hasDerivAt_pow (2 * k + 1) t
    have h1 := (hp.const_mul 2).div_const (2 * k + 1 : ℝ)
    convert h1 using 1
    have hne : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
    push_cast
    field_simp [hne]
  exact HasDerivAt.fun_sum hterm

public lemma sum_two_mul_pow_two_mul (N : ℕ) {t : ℝ} (ht : t ^ 2 ≠ 1) :
    (∑ k ∈ range N, 2 * t ^ (2 * k)) = 2 * (1 - t ^ (2 * N)) / (1 - t ^ 2) := by
  have h1 : (∑ k ∈ range N, 2 * t ^ (2 * k)) = 2 * ∑ k ∈ range N, (t ^ 2) ^ k := by
    rw [mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [← pow_mul]
  rw [h1, geom_sum_eq ht]
  have hne : 1 - t ^ 2 ≠ 0 := sub_ne_zero.mpr (Ne.symm ht)
  have hne' : t ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr ht
  rw [← pow_mul]
  field_simp [hne, hne']
  ring

public lemma hasDerivAt_log_one_add_div_one_sub {t : ℝ} (ht1 : -1 < t) (ht2 : t < 1) :
    HasDerivAt (fun x : ℝ => Real.log ((1 + x) / (1 - x))) (2 / (1 - t ^ 2)) t := by
  have hpos1 : (0 : ℝ) < 1 + t := by linarith
  have hpos2 : (0 : ℝ) < 1 - t := by linarith
  have hfn : (fun x : ℝ => Real.log ((1 + x) / (1 - x))) =ᶠ[nhds t]
      (fun x : ℝ => Real.log (1 + x) - Real.log (1 - x)) := by
    filter_upwards [Ioo_mem_nhds ht1 ht2] with x hx
    exact Real.log_div (by linarith [hx.1]) (by linarith [hx.2])
  have hd1 : HasDerivAt (fun x : ℝ => Real.log (1 + x)) (1 / (1 + t)) t := by
    have := ((hasDerivAt_id t).const_add 1).log (ne_of_gt hpos1)
    simpa using this
  have hd2 : HasDerivAt (fun x : ℝ => Real.log (1 - x)) (-1 / (1 - t)) t := by
    have := ((hasDerivAt_id t).const_sub 1).log (ne_of_gt hpos2)
    simpa [neg_div] using this
  have hd := hd1.sub hd2
  have hval : 1 / (1 + t) - -1 / (1 - t) = 2 / (1 - t ^ 2) := by
    have h1 : 1 + t ≠ 0 := ne_of_gt hpos1
    have h2 : 1 - t ≠ 0 := ne_of_gt hpos2
    have h3 : 1 - t ^ 2 ≠ 0 := by nlinarith
    field_simp [h1, h2, h3]
    ring
  rw [hval] at hd
  exact hd.congr_of_eventuallyEq hfn

/-- Lower bound: `atanhSum N v ≤ Real.log ((1 + v) / (1 - v))` for `0 ≤ v < 1`. -/
public theorem le_log_one_add_div_one_sub (N : ℕ) {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v < 1) :
    atanhSum N v ≤ Real.log ((1 + v) / (1 - v)) := by
  let g : ℝ → ℝ := fun t => Real.log ((1 + t) / (1 - t)) - atanhSum N t
  have hg_deriv : ∀ t ∈ Set.Icc (0 : ℝ) v,
      HasDerivAt g (2 * t ^ (2 * N) / (1 - t ^ 2)) t := by
    intro t ht
    have ht1 : -1 < t := by linarith [ht.1]
    have ht2 : t < 1 := by linarith [ht.2]
    have ht2_sq : t ^ 2 ≠ 1 := by nlinarith [ht.1, ht.2]
    have hd := (hasDerivAt_log_one_add_div_one_sub ht1 ht2).sub (hasDerivAt_atanhSum N t)
    convert hd using 1
    rw [sum_two_mul_pow_two_mul N ht2_sq]
    have hne : 1 - t ^ 2 ≠ 0 := by nlinarith [ht.1, ht.2]
    field_simp [hne]
    ring
  have hmono : MonotoneOn g (Set.Icc 0 v) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 v)
    · exact fun t ht => (hg_deriv t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hg_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have htm := interior_subset ht
      rw [(hg_deriv t htm).deriv]
      have ht0 : 0 ≤ t := htm.1
      have hden : 0 < 1 - t ^ 2 := by nlinarith [htm.1, htm.2]
      positivity
  have h0v := hmono ⟨le_rfl, hv0⟩ ⟨hv0, le_rfl⟩ hv0
  have hg0 : g 0 = 0 := by
    simp [g, atanhSum]
  linarith [h0v, hg0]

/-- Upper bound: `Real.log ((1 + v) / (1 - v)) ≤ atanhSum N v + 2 * v^(2N+1) / ((2N+1)*(1 - v^2))`. -/
public theorem log_one_add_div_one_sub_le (N : ℕ) {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v < 1) :
    Real.log ((1 + v) / (1 - v)) ≤
      atanhSum N v + 2 * v ^ (2 * N + 1) / ((2 * N + 1 : ℝ) * (1 - v ^ 2)) := by
  let g : ℝ → ℝ := fun t =>
    atanhSum N t + 2 * t ^ (2 * N + 1) / ((2 * N + 1 : ℝ) * (1 - v ^ 2)) -
      Real.log ((1 + t) / (1 - t))
  have hv_den : 0 < 1 - v ^ 2 := by nlinarith
  have hg_deriv : ∀ t ∈ Set.Icc (0 : ℝ) v,
      HasDerivAt g (2 * t ^ (2 * N) / (1 - v ^ 2) - 2 * t ^ (2 * N) / (1 - t ^ 2)) t := by
    intro t ht
    have ht1 : -1 < t := by linarith [ht.1]
    have ht2 : t < 1 := by linarith [ht.2]
    have ht2_sq : t ^ 2 ≠ 1 := by nlinarith [ht.1, ht.2]
    have hrem : HasDerivAt (fun x : ℝ => 2 * x ^ (2 * N + 1) / ((2 * N + 1 : ℝ) * (1 - v ^ 2)))
        (2 * t ^ (2 * N) / (1 - v ^ 2)) t := by
      have hp : HasDerivAt (fun x : ℝ => x ^ (2 * N + 1)) (((2 * N + 1 : ℕ) : ℝ) * t ^ (2 * N)) t := by
        simpa using hasDerivAt_pow (2 * N + 1) t
      have h1 := (hp.const_mul 2).div_const ((2 * N + 1 : ℝ) * (1 - v ^ 2))
      convert h1 using 1
      have hne1 : (2 * (N : ℝ) + 1) ≠ 0 := by positivity
      have hne2 : 1 - v ^ 2 ≠ 0 := ne_of_gt hv_den
      push_cast
      field_simp [hne1, hne2]
    have hd := ((hasDerivAt_atanhSum N t).add hrem).sub (hasDerivAt_log_one_add_div_one_sub ht1 ht2)
    convert hd using 1
    rw [sum_two_mul_pow_two_mul N ht2_sq]
    have hne : 1 - t ^ 2 ≠ 0 := by nlinarith [ht.1, ht.2]
    have hnev : 1 - v ^ 2 ≠ 0 := ne_of_gt hv_den
    field_simp [hne, hnev]
    ring
  have hmono : MonotoneOn g (Set.Icc 0 v) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 v)
    · exact fun t ht => (hg_deriv t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hg_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have htm := interior_subset ht
      rw [(hg_deriv t htm).deriv]
      have ht0 : 0 ≤ t := htm.1
      have hden_t : 0 < 1 - t ^ 2 := by nlinarith [htm.1, htm.2]
      have hle : 1 - v ^ 2 ≤ 1 - t ^ 2 := by nlinarith [htm.1, htm.2]
      have hnum : 0 ≤ 2 * t ^ (2 * N) := by positivity
      have hdiv : 2 * t ^ (2 * N) / (1 - t ^ 2) ≤ 2 * t ^ (2 * N) / (1 - v ^ 2) :=
        div_le_div_of_nonneg_left hnum hv_den hle
      linarith
  have h0v := hmono ⟨le_rfl, hv0⟩ ⟨hv0, le_rfl⟩ hv0
  have hg0 : g 0 = 0 := by
    simp [g, atanhSum]
  linarith [h0v, hg0]

/-- Lower bound for `Real.log x` when `x ≥ 1`. -/
public lemma le_log_of_ge_one (N : ℕ) {x : ℝ} (hx : 1 ≤ x) :
    atanhSum N ((x - 1) / (x + 1)) ≤ Real.log x := by
  have hv0 : 0 ≤ (x - 1) / (x + 1) := div_nonneg (by linarith) (by linarith)
  have hv1 : (x - 1) / (x + 1) < 1 := by
    rw [div_lt_one (by linarith)]
    linarith
  have heq : (1 + (x - 1) / (x + 1)) / (1 - (x - 1) / (x + 1)) = x := by
    have hne : x + 1 ≠ 0 := by linarith
    field_simp [hne]
    ring
  have h := le_log_one_add_div_one_sub N hv0 hv1
  rwa [heq] at h

/-- Upper bound for `Real.log x` when `x ≥ 1`. -/
public lemma log_le_of_ge_one (N : ℕ) {x : ℝ} (hx : 1 ≤ x) :
    Real.log x ≤ atanhSum N ((x - 1) / (x + 1)) +
      2 * ((x - 1) / (x + 1)) ^ (2 * N + 1) /
        ((2 * N + 1 : ℝ) * (1 - ((x - 1) / (x + 1)) ^ 2)) := by
  have hv0 : 0 ≤ (x - 1) / (x + 1) := div_nonneg (by linarith) (by linarith)
  have hv1 : (x - 1) / (x + 1) < 1 := by
    rw [div_lt_one (by linarith)]
    linarith
  have heq : (1 + (x - 1) / (x + 1)) / (1 - (x - 1) / (x + 1)) = x := by
    have hne : x + 1 ≠ 0 := by linarith
    field_simp [hne]
    ring
  have h := log_one_add_div_one_sub_le N hv0 hv1
  rwa [heq] at h

/-- Lower bound for `Real.log x` when `0 < x ≤ 1`. -/
public lemma le_log_of_le_one (N : ℕ) {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    -(atanhSum N ((1 - x) / (1 + x)) +
      2 * ((1 - x) / (1 + x)) ^ (2 * N + 1) /
        ((2 * N + 1 : ℝ) * (1 - ((1 - x) / (1 + x)) ^ 2))) ≤ Real.log x := by
  have hinv : 1 ≤ x⁻¹ := (one_le_inv₀ hx0).mpr hx1
  have hv : (x⁻¹ - 1) / (x⁻¹ + 1) = (1 - x) / (1 + x) := by
    have hne : x ≠ 0 := ne_of_gt hx0
    field_simp [hne]
  have h := log_le_of_ge_one N hinv
  rw [Real.log_inv, hv] at h
  linarith

/-- Upper bound for `Real.log x` when `0 < x ≤ 1`. -/
public lemma log_le_of_le_one (N : ℕ) {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    Real.log x ≤ -atanhSum N ((1 - x) / (1 + x)) := by
  have hinv : 1 ≤ x⁻¹ := (one_le_inv₀ hx0).mpr hx1
  have hv : (x⁻¹ - 1) / (x⁻¹ + 1) = (1 - x) / (1 + x) := by
    have hne : x ≠ 0 := ne_of_gt hx0
    field_simp [hne]
  have h := le_log_of_ge_one N hinv
  rw [Real.log_inv, hv] at h
  linarith

/-! ## Section 2: Certified Parameters of `C_31b_ub_v2` -/

@[expose] public def zVal : ℝ := 1617 / 10000
@[expose] public def lamVal : ℝ := 2762742772 / 10 ^ 10
@[expose] public def betaVal : ℝ := 14 / 25

@[expose] public def rVal : ℝ := zVal ^ 2 / (lamVal * (1 - 3 * zVal))
@[expose] public def qVal : ℝ := zVal / rVal
@[expose] public def kappaVal : ℝ := (1 - 3 * zVal ^ 2) / (1 - 3 * zVal)
@[expose] public def vStar : ℝ := qVal / kappaVal
@[expose] public def S5Val : ℝ := ∑ j ∈ Icc (1 : ℕ) 5, vStar ^ j
@[expose] public def thetaVal : ℝ := qVal - (1 - qVal) * S5Val
@[expose] public def HVal : ℝ := 1 / (1 - rVal) - thetaVal / (1 - zVal)
@[expose] public def MtotVal : ℝ := HVal / (1 - qVal) + betaVal * vStar ^ 6
@[expose] public def M0Val : ℝ := (1 - thetaVal) / (1 - qVal) + betaVal * vStar ^ 6

/-- Exact rational enclosures for all derived parameters. -/
public lemma rVal_bounds : 22975591957 / 125000000000 ≤ rVal ∧ rVal ≤ 183804735657 / 1000000000000 := by
  unfold rVal zVal lamVal; constructor <;> norm_num

public lemma qVal_bounds : 879737942673 / 1000000000000 ≤ qVal ∧ qVal ≤ 439868971337 / 500000000000 := by
  unfold qVal rVal zVal lamVal; constructor <;> norm_num

public lemma kappaVal_gt_one : 1 < kappaVal := by
  unfold kappaVal zVal; norm_num

public lemma vStar_bounds : 491533265343 / 1000000000000 ≤ vStar ∧ vStar ≤ 7680207271 / 15625000000 := by
  unfold vStar qVal rVal kappaVal zVal lamVal; constructor <;> norm_num

public lemma sum_Icc_1_5 (f : ℕ → ℝ) :
    ∑ j ∈ Icc 1 5, f j = f 1 + f 2 + f 3 + f 4 + f 5 := by
  have h5 : Icc 1 5 = insert 5 (Icc 1 4) := by decide
  have h4 : Icc 1 4 = insert 4 (Icc 1 3) := by decide
  have h3 : Icc 1 3 = insert 3 (Icc 1 2) := by decide
  have h2 : Icc 1 2 = insert 2 (Icc 1 1) := by decide
  have h1 : Icc 1 1 = {1} := by decide
  rw [h5, sum_insert (by decide), h4, sum_insert (by decide), h3, sum_insert (by decide),
    h2, sum_insert (by decide), h1, sum_singleton]
  ring

public lemma S5Val_eq : S5Val = vStar + vStar ^ 2 + vStar ^ 3 + vStar ^ 4 + vStar ^ 5 := by
  unfold S5Val
  rw [sum_Icc_1_5, pow_one]

public lemma S5Val_bounds :
    9389602869 / 10000000000 ≤ S5Val ∧ S5Val ≤ 938960287 / 1000000000 := by
  rw [S5Val_eq]
  have ⟨hv1, hv2⟩ := vStar_bounds
  have hv0 : 0 ≤ vStar := by linarith
  have p2l : (491533265343 / 1000000000000 : ℝ) ^ 2 ≤ vStar ^ 2 := pow_le_pow_left₀ (by norm_num) hv1 2
  have p3l : (491533265343 / 1000000000000 : ℝ) ^ 3 ≤ vStar ^ 3 := pow_le_pow_left₀ (by norm_num) hv1 3
  have p4l : (491533265343 / 1000000000000 : ℝ) ^ 4 ≤ vStar ^ 4 := pow_le_pow_left₀ (by norm_num) hv1 4
  have p5l : (491533265343 / 1000000000000 : ℝ) ^ 5 ≤ vStar ^ 5 := pow_le_pow_left₀ (by norm_num) hv1 5
  have p2u : vStar ^ 2 ≤ (7680207271 / 15625000000 : ℝ) ^ 2 := pow_le_pow_left₀ hv0 hv2 2
  have p3u : vStar ^ 3 ≤ (7680207271 / 15625000000 : ℝ) ^ 3 := pow_le_pow_left₀ hv0 hv2 3
  have p4u : vStar ^ 4 ≤ (7680207271 / 15625000000 : ℝ) ^ 4 := pow_le_pow_left₀ hv0 hv2 4
  have p5u : vStar ^ 5 ≤ (7680207271 / 15625000000 : ℝ) ^ 5 := pow_le_pow_left₀ hv0 hv2 5
  constructor <;> linarith

public lemma thetaVal_bounds :
    1917041617 / 2500000000 ≤ thetaVal ∧ thetaVal ≤ 7668166469 / 10000000000 := by
  unfold thetaVal
  have ⟨hq1, hq2⟩ := qVal_bounds
  have ⟨hs1, hs2⟩ := S5Val_bounds
  constructor <;> nlinarith

public lemma HVal_bounds :
    388086021 / 1250000000 ≤ HVal ∧ HVal ≤ 3104688171 / 10000000000 := by
  unfold HVal zVal
  have ⟨hr1, hr2⟩ := rVal_bounds
  have ⟨ht1, ht2⟩ := thetaVal_bounds
  have h1r1 : 0 < 1 - rVal := by linarith
  have h1 : 1 / (1 - (22975591957 / 125000000000 : ℝ)) ≤ 1 / (1 - rVal) :=
    one_div_le_one_div_of_le h1r1 (by linarith)
  have h2 : 1 / (1 - rVal) ≤ 1 / (1 - (183804735657 / 1000000000000 : ℝ)) :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  norm_num at h1 h2 ⊢
  constructor <;> linarith

public lemma MtotVal_bounds :
    25895001969 / 10000000000 ≤ MtotVal ∧ MtotVal ≤ 5179000399 / 2000000000 := by
  unfold MtotVal betaVal
  have ⟨hq1, hq2⟩ := qVal_bounds
  have ⟨hH1, hH2⟩ := HVal_bounds
  have ⟨hv1, hv2⟩ := vStar_bounds
  have hv0 : 0 ≤ vStar := by linarith
  have h1q : 0 < 1 - qVal := by linarith
  have hdiv1 : (388086021 / 1250000000 : ℝ) / (1 - 879737942673 / 1000000000000) ≤
      HVal / (1 - qVal) :=
    div_le_div₀ (by positivity) hH1 h1q (by linarith)
  have hdiv2 : HVal / (1 - qVal) ≤
      (3104688171 / 10000000000 : ℝ) / (1 - 439868971337 / 500000000000) :=
    div_le_div₀ (by positivity) hH2 (by norm_num) (by linarith)
  have hp1 : (491533265343 / 1000000000000 : ℝ) ^ 6 ≤ vStar ^ 6 :=
    pow_le_pow_left₀ (by norm_num) hv1 6
  have hp2 : vStar ^ 6 ≤ (7680207271 / 15625000000 : ℝ) ^ 6 :=
    pow_le_pow_left₀ hv0 hv2 6
  constructor <;> linarith

public lemma M0Val_bounds :
    77874323 / 40000000 ≤ M0Val ∧ M0Val ≤ 19468580759 / 10000000000 := by
  unfold M0Val betaVal
  have ⟨hq1, hq2⟩ := qVal_bounds
  have ⟨ht1, ht2⟩ := thetaVal_bounds
  have ⟨hv1, hv2⟩ := vStar_bounds
  have hv0 : 0 ≤ vStar := by linarith
  have h1q : 0 < 1 - qVal := by linarith
  have hdiv1 : (1 - 7668166469 / 10000000000 : ℝ) / (1 - 879737942673 / 1000000000000) ≤
      (1 - thetaVal) / (1 - qVal) :=
    div_le_div₀ (by linarith) (by linarith) h1q (by linarith)
  have hdiv2 : (1 - thetaVal) / (1 - qVal) ≤
      (1 - 1917041617 / 2500000000 : ℝ) / (1 - 439868971337 / 500000000000) :=
    div_le_div₀ (by linarith) (by linarith) (by norm_num) (by linarith)
  have hp1 : (491533265343 / 1000000000000 : ℝ) ^ 6 ≤ vStar ^ 6 :=
    pow_le_pow_left₀ (by norm_num) hv1 6
  have hp2 : vStar ^ 6 ≤ (7680207271 / 15625000000 : ℝ) ^ 6 :=
    pow_le_pow_left₀ hv0 hv2 6
  constructor <;> linarith

/-- Complete parameter ordering theorem. -/
public theorem param_order :
    0 < zVal ∧ zVal < rVal ∧ rVal < 1 / 4 ∧ 0 < qVal ∧ qVal < 1 ∧
    1 < kappaVal ∧ 0 < vStar ∧ vStar < 1 ∧ 0 < thetaVal ∧ thetaVal < 1 ∧
    0 < HVal ∧ 0 < M0Val ∧ 0 < MtotVal := by
  have ⟨hr1, hr2⟩ := rVal_bounds
  have ⟨hq1, hq2⟩ := qVal_bounds
  have ⟨hv1, hv2⟩ := vStar_bounds
  have ⟨ht1, ht2⟩ := thetaVal_bounds
  have ⟨hH1, _⟩ := HVal_bounds
  have ⟨hM01, _⟩ := M0Val_bounds
  have ⟨hMt1, _⟩ := MtotVal_bounds
  have hk := kappaVal_gt_one
  have hz : zVal = 1617 / 10000 := rfl
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, hk,
    by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- Four-letter `lcsuf` preimage weight bound: for every output gap length `u : ℕ`,
    the paired preimage weight factor is at most `r * kappa`. -/
public theorem lcsuf_preimage_bound (u : ℕ) :
    (zVal ^ 2 / lamVal) * zVal ^ u * ((1 - 3 * zVal ^ 2) / (1 - 3 * zVal) ^ 2) ≤
      rVal * kappaVal := by
  have h1 : (zVal ^ 2 / lamVal) * ((1 - 3 * zVal ^ 2) / (1 - 3 * zVal) ^ 2) = rVal * kappaVal := by
    unfold rVal kappaVal
    have hlam : lamVal ≠ 0 := by unfold lamVal; norm_num
    have hz : 1 - 3 * zVal ≠ 0 := by unfold zVal; norm_num
    field_simp [hlam, hz]
  have hzu : zVal ^ u ≤ 1 := pow_le_one₀ (by unfold zVal; norm_num) (by unfold zVal; norm_num)
  have hrk : 0 ≤ rVal * kappaVal := by
    have h := param_order
    nlinarith
  calc (zVal ^ 2 / lamVal) * zVal ^ u * ((1 - 3 * zVal ^ 2) / (1 - 3 * zVal) ^ 2)
      = zVal ^ u * ((zVal ^ 2 / lamVal) * ((1 - 3 * zVal ^ 2) / (1 - 3 * zVal) ^ 2)) := by ring
    _ = zVal ^ u * (rVal * kappaVal) := by rw [h1]
    _ ≤ 1 * (rVal * kappaVal) := mul_le_mul_of_nonneg_right hzu hrk
    _ = rVal * kappaVal := one_mul _

/-! ## Section 3: Universal Slice-Mass Identity & Max-Flow Balance -/

/-- Exact slice mass `M_t = ∑_{d+s=t, (d,s)∈D} μ(d, s)` on the max-flow domain `D`. -/
@[expose] public def sliceMass (t : ℕ) : ℝ :=
  (∑ d ∈ range (t + 1), rVal ^ d * zVal ^ (t - d)) +
  (∑ j ∈ Icc (1 : ℕ) 5, (rVal * kappaVal) ^ (-(j : ℤ)) * zVal ^ (t + j)) +
  (if t = 0 then betaVal * (rVal * kappaVal) ^ (-6 : ℤ) * zVal ^ 6 else 0)

/-- Universal slice-mass identity for **all** `t : ℕ`. -/
public theorem sliceMass_eq (t : ℕ) :
    sliceMass t = if t = 0 then M0Val else rVal ^ t * (1 - thetaVal * qVal ^ t) / (1 - qVal) := by
  have hp := param_order
  have hr_ne : rVal ≠ 0 := ne_of_gt (by linarith)
  have hk_ne : kappaVal ≠ 0 := ne_of_gt (by linarith)
  have h1q_ne : 1 - qVal ≠ 0 := ne_of_gt (by linarith)
  have hq_ne1 : qVal ≠ 1 := ne_of_lt hp.2.2.2.2.1
  have hzq : zVal = rVal * qVal := by unfold qVal; field_simp [hr_ne]
  have hnonneg : (∑ d ∈ range (t + 1), rVal ^ d * zVal ^ (t - d)) =
      rVal ^ t * (1 - qVal ^ (t + 1)) / (1 - qVal) := by
    have hsum : (∑ d ∈ range (t + 1), rVal ^ d * zVal ^ (t - d)) =
        rVal ^ t * ∑ d ∈ range (t + 1), qVal ^ (t - d) := by
      rw [mul_sum]
      refine sum_congr rfl fun d hd => ?_
      have hdt : d ≤ t := Nat.lt_succ_iff.mp (mem_range.mp hd)
      rw [hzq, mul_pow]
      have hpow : rVal ^ d * rVal ^ (t - d) = rVal ^ t := by
        rw [← pow_add, Nat.add_sub_of_le hdt]
      linear_combination (qVal ^ (t - d)) * hpow
    have hrev : (∑ d ∈ range (t + 1), qVal ^ (t - d)) = ∑ d ∈ range (t + 1), qVal ^ d := by
      clear hsum
      induction t with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ' (fun d => qVal ^ (n + 1 - d)),
          Finset.sum_range_succ (fun d => qVal ^ d)]
        simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero]
        linarith
    rw [hsum, hrev, geom_sum_eq hq_ne1]
    have hne' : qVal - 1 ≠ 0 := sub_ne_zero.mpr hq_ne1
    field_simp [h1q_ne, hne']
    ring
  have hneg : (∑ j ∈ Icc (1 : ℕ) 5, (rVal * kappaVal) ^ (-(j : ℤ)) * zVal ^ (t + j)) =
      zVal ^ t * S5Val := by
    unfold S5Val
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [zpow_neg, zpow_natCast, pow_add]
    have hv : vStar = zVal / (rVal * kappaVal) := by
      unfold vStar qVal; field_simp [hr_ne, hk_ne]
    rw [hv, div_pow]
    field_simp [hr_ne, hk_ne]
  have hextra : betaVal * (rVal * kappaVal) ^ (-6 : ℤ) * zVal ^ 6 = betaVal * vStar ^ 6 := by
    have hv : vStar = zVal / (rVal * kappaVal) := by
      unfold vStar qVal; field_simp [hr_ne, hk_ne]
    rw [hv, div_pow, show (-6 : ℤ) = -((6 : ℕ) : ℤ) by rfl, zpow_neg, zpow_natCast]
    field_simp [hr_ne, hk_ne]
  have hcomb : rVal ^ t * (1 - qVal ^ (t + 1)) / (1 - qVal) + zVal ^ t * S5Val =
      rVal ^ t * (1 - thetaVal * qVal ^ t) / (1 - qVal) := by
    rw [hzq, mul_pow]
    unfold thetaVal
    field_simp [h1q_ne]
    ring
  unfold sliceMass
  rw [hnonneg, hneg]
  split_ifs with ht
  · subst ht
    rw [hextra, hcomb]
    unfold M0Val
    simp
  · rw [add_zero, hcomb]

/-- Target probability distribution `P_t = 3 * 4^{-(t+1)}`. -/
@[expose] public def Pdist (t : ℕ) : ℝ := 3 / (4 : ℝ) ^ (t + 1)

/-- Normalized slice distribution `Q_t = sliceMass t / M_tot`. -/
@[expose] public def Qdist (t : ℕ) : ℝ := sliceMass t / MtotVal

/-- Radon-Nikodym multiplier `g_t = P_t / Q_t`. -/
@[expose] public def gVal (t : ℕ) : ℝ := Pdist t / Qdist t

/-- Net supply/demand `f_t = g_t - 1`. -/
@[expose] public def fVal (t : ℕ) : ℝ := gVal t - 1

/-- `∑' t, sliceMass t = M_tot`, proving `Qdist` is a probability distribution. -/
public theorem hasSum_sliceMass : HasSum sliceMass MtotVal := by
  have hp := param_order
  have hzq : rVal * qVal = zVal := by unfold qVal; field_simp [ne_of_gt (by linarith : 0 < rVal)]
  have hbase : HasSum (fun t : ℕ => rVal ^ t * (1 - thetaVal * qVal ^ t) / (1 - qVal))
      (HVal / (1 - qVal)) := by
    have h1 : HasSum (fun t : ℕ => rVal ^ t) (1 - rVal)⁻¹ :=
      hasSum_geometric_of_lt_one (by linarith) (by linarith)
    have h2 : HasSum (fun t : ℕ => thetaVal * zVal ^ t) (thetaVal * (1 - zVal)⁻¹) :=
      (hasSum_geometric_of_lt_one (by linarith) (by linarith)).mul_left thetaVal
    have hsub := (h1.sub h2).div_const (1 - qVal)
    convert hsub using 1
    · ext t
      have hpow : (rVal * qVal) ^ t = zVal ^ t := by rw [hzq]
      rw [mul_pow] at hpow
      have : rVal ^ t * (1 - thetaVal * qVal ^ t) = rVal ^ t - thetaVal * zVal ^ t := by
        linear_combination -thetaVal * hpow
      rw [this]
    · unfold HVal; simp [one_div, div_eq_mul_inv]
  have hdelta : HasSum (fun t : ℕ => if t = 0 then betaVal * vStar ^ 6 else 0)
      (betaVal * vStar ^ 6) := hasSum_ite_eq 0 (betaVal * vStar ^ 6)
  have hsum := hbase.add hdelta
  have heq : (fun t => rVal ^ t * (1 - thetaVal * qVal ^ t) / (1 - qVal) +
      if t = 0 then betaVal * vStar ^ 6 else 0) = sliceMass := by
    ext t
    rw [sliceMass_eq t]
    split_ifs with ht
    · subst ht; unfold M0Val; simp
    · simp
  rw [heq] at hsum
  exact hsum

public theorem hasSum_Pdist : HasSum Pdist 1 := by
  have h : HasSum (fun t : ℕ => ((1 / 4 : ℝ)) ^ t) (1 - 1 / 4)⁻¹ :=
    hasSum_geometric_of_lt_one (by norm_num) (by norm_num)
  have h3 := h.mul_left (3 / 4 : ℝ)
  have hfn : (fun t : ℕ => (3 / 4 : ℝ) * (1 / 4 : ℝ) ^ t) = Pdist := by
    ext t; unfold Pdist; rw [pow_succ, one_div_pow]; ring
  have hval : (3 / 4 : ℝ) * (1 - 1 / 4)⁻¹ = 1 := by norm_num
  rwa [hfn, hval] at h3

public lemma sliceMass_pos (t : ℕ) : 0 < sliceMass t := by
  have hp := param_order
  rw [sliceMass_eq t]
  split_ifs with ht
  · exact hp.2.2.2.2.2.2.2.2.2.2.2.1
  · have hqt : qVal ^ t ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    have hnum : 0 < 1 - thetaVal * qVal ^ t := by nlinarith
    have hrt : 0 < rVal ^ t := pow_pos (by linarith) t
    have h1q : 0 < 1 - qVal := by linarith
    positivity

/-- Exact max-flow balance `∑' t, sliceMass t * f t = 0`. -/
public theorem hasSum_sliceMass_mul_f : HasSum (fun t => sliceMass t * fVal t) 0 := by
  have hp := param_order
  have hMt : MtotVal ≠ 0 := ne_of_gt hp.2.2.2.2.2.2.2.2.2.2.2.2
  have h1 : HasSum (fun t => MtotVal * Pdist t) MtotVal := by
    simpa using hasSum_Pdist.mul_left MtotVal
  have hsub := h1.sub hasSum_sliceMass
  convert hsub using 1
  · ext t
    unfold fVal gVal Qdist
    have hsm : sliceMass t ≠ 0 := ne_of_gt (sliceMass_pos t)
    field_simp [hMt, hsm]
  · ring

/-! ## Section 4: Universal Sign-Change & Prefix-Extension Monotonicity -/

public lemma gVal_eq_of_pos {t : ℕ} (ht : t ≠ 0) :
    gVal t = 3 * (1 - qVal) * MtotVal / ((4 : ℝ) ^ (t + 1) * rVal ^ t * (1 - thetaVal * qVal ^ t)) := by
  unfold gVal Pdist Qdist
  rw [sliceMass_eq t, if_neg ht]
  have hp := param_order
  have hMt : MtotVal ≠ 0 := ne_of_gt hp.2.2.2.2.2.2.2.2.2.2.2.2
  have h1q : 1 - qVal ≠ 0 := ne_of_gt (by linarith)
  have hrt : rVal ^ t ≠ 0 := pow_ne_zero t (ne_of_gt (by linarith))
  have hqt : qVal ^ t ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  have hth : 1 - thetaVal * qVal ^ t ≠ 0 := ne_of_gt (by nlinarith)
  have h4 : (4 : ℝ) ^ (t + 1) ≠ 0 := by positivity
  field_simp [hMt, h1q, hrt, hth, h4]

public lemma gVal_zero_eq : gVal 0 = 3 * MtotVal / (4 * M0Val) := by
  unfold gVal Pdist Qdist
  rw [sliceMass_eq 0, if_pos rfl]
  have hp := param_order
  have hMt : MtotVal ≠ 0 := ne_of_gt hp.2.2.2.2.2.2.2.2.2.2.2.2
  have hM0 : M0Val ≠ 0 := ne_of_gt hp.2.2.2.2.2.2.2.2.2.2.2.1
  rw [zero_add, pow_one]
  field_simp [hMt, hM0]

public lemma gVal_ratio_of_ge_one {t : ℕ} (ht : 1 ≤ t) :
    gVal (t + 1) / gVal t =
      (1 / (4 * rVal)) * ((1 - thetaVal * qVal ^ t) / (1 - thetaVal * qVal ^ (t + 1))) := by
  have ht0 : t ≠ 0 := by omega
  have ht1 : t + 1 ≠ 0 := by omega
  rw [gVal_eq_of_pos ht0, gVal_eq_of_pos ht1]
  have hp := param_order
  have h1q : 1 - qVal ≠ 0 := ne_of_gt (by linarith)
  have hMt : MtotVal ≠ 0 := ne_of_gt hp.2.2.2.2.2.2.2.2.2.2.2.2
  have hr : rVal ≠ 0 := ne_of_gt (by linarith)
  have hrt : rVal ^ t ≠ 0 := pow_ne_zero t hr
  have h4 : (4 : ℝ) ^ (t + 1) ≠ 0 := by positivity
  have hqt1 : 1 - thetaVal * qVal ^ t ≠ 0 :=
    ne_of_gt (by nlinarith [pow_le_one₀ (by linarith : 0 ≤ qVal) (by linarith : qVal ≤ 1) (n := t)])
  have hqt2 : 1 - thetaVal * qVal ^ (t + 1) ≠ 0 :=
    ne_of_gt (by nlinarith [pow_le_one₀ (by linarith : 0 ≤ qVal) (by linarith : qVal ≤ 1) (n := t + 1)])
  rw [pow_succ (4 : ℝ) (t + 1), pow_succ rVal t]
  field_simp [h1q, hMt, hr, hrt, h4, hqt1, hqt2]

public lemma fVal_zero_bounds : -38 / 15625 ≤ fVal 0 ∧ fVal 0 ≤ -2431 / 1000000 := by
  unfold fVal; rw [gVal_zero_eq]
  have ⟨hMt1, hMt2⟩ := MtotVal_bounds
  have ⟨hM01, hM02⟩ := M0Val_bounds
  have hM0_pos : 0 < 4 * M0Val := by linarith
  have hlo : (3 * (25895001969 / 10000000000 : ℝ)) / (4 * (19468580759 / 10000000000)) ≤
      3 * MtotVal / (4 * M0Val) :=
    div_le_div₀ (by positivity) (by linarith) hM0_pos (by linarith)
  have hhi : 3 * MtotVal / (4 * M0Val) ≤
      (3 * (5179000399 / 2000000000 : ℝ)) / (4 * (77874323 / 40000000)) :=
    div_le_div₀ (by positivity) (by linarith) (by norm_num) (by linarith)
  constructor <;> linarith

/-- Helper to bound `fVal t` for `t ≥ 1` from the parameter enclosures. -/
public lemma fVal_ge_of_pos {t : ℕ} (ht : t ≠ 0) {c : ℝ}
    (hc : c ≤ 3 * (1 - 439868971337 / 500000000000) * (25895001969 / 10000000000) /
      ((4 : ℝ) ^ (t + 1) * (183804735657 / 1000000000000) ^ t *
        (1 - (1917041617 / 2500000000) * (879737942673 / 1000000000000) ^ t)) - 1) :
    c ≤ fVal t := by
  unfold fVal; rw [gVal_eq_of_pos ht]
  have hp := param_order
  have ⟨_, hr2⟩ := rVal_bounds
  have ⟨hq1, hq2⟩ := qVal_bounds
  have ⟨ht1, _⟩ := thetaVal_bounds
  have ⟨hMt1, _⟩ := MtotVal_bounds
  have hnum : 3 * (1 - 439868971337 / 500000000000 : ℝ) * (25895001969 / 10000000000) ≤
      3 * (1 - qVal) * MtotVal := by nlinarith
  have hrt : rVal ^ t ≤ (183804735657 / 1000000000000 : ℝ) ^ t :=
    pow_le_pow_left₀ (by linarith) hr2 t
  have hqt : (879737942673 / 1000000000000 : ℝ) ^ t ≤ qVal ^ t :=
    pow_le_pow_left₀ (by norm_num) hq1 t
  have hth_le : 1 - thetaVal * qVal ^ t ≤
      1 - (1917041617 / 2500000000 : ℝ) * (879737942673 / 1000000000000) ^ t := by
    have : (1917041617 / 2500000000 : ℝ) * (879737942673 / 1000000000000) ^ t ≤
        thetaVal * qVal ^ t := mul_le_mul ht1 hqt (by positivity) (by linarith)
    linarith
  have hth_pos : 0 < 1 - thetaVal * qVal ^ t := by
    have : qVal ^ t ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    nlinarith
  have hden_pos : 0 < (4 : ℝ) ^ (t + 1) * rVal ^ t * (1 - thetaVal * qVal ^ t) := by
    have : 0 < rVal ^ t := pow_pos (by linarith) t
    positivity
  have hden_le : (4 : ℝ) ^ (t + 1) * rVal ^ t * (1 - thetaVal * qVal ^ t) ≤
      (4 : ℝ) ^ (t + 1) * (183804735657 / 1000000000000) ^ t *
        (1 - (1917041617 / 2500000000) * (879737942673 / 1000000000000) ^ t) := by
    have h4p : (0 : ℝ) ≤ (4 : ℝ) ^ (t + 1) := by positivity
    have h1 : (4 : ℝ) ^ (t + 1) * rVal ^ t ≤
        (4 : ℝ) ^ (t + 1) * (183804735657 / 1000000000000 : ℝ) ^ t :=
      mul_le_mul_of_nonneg_left hrt h4p
    exact mul_le_mul h1 hth_le (le_of_lt hth_pos) (by positivity)
  have hdiv := div_le_div₀ (by positivity) hnum hden_pos hden_le
  linarith

public lemma fVal_le_of_pos {t : ℕ} (ht : t ≠ 0) {c : ℝ}
    (hc : 3 * (1 - 879737942673 / 1000000000000) * (5179000399 / 2000000000) /
      ((4 : ℝ) ^ (t + 1) * (22975591957 / 125000000000) ^ t *
        (1 - (7668166469 / 10000000000) * (439868971337 / 500000000000) ^ t)) - 1 ≤ c) :
    fVal t ≤ c := by
  unfold fVal; rw [gVal_eq_of_pos ht]
  have hp := param_order
  have ⟨hr1, _⟩ := rVal_bounds
  have ⟨hq1, hq2⟩ := qVal_bounds
  have ⟨_, ht2⟩ := thetaVal_bounds
  have ⟨_, hMt2⟩ := MtotVal_bounds
  have hnum : 3 * (1 - qVal) * MtotVal ≤
      3 * (1 - 879737942673 / 1000000000000 : ℝ) * (5179000399 / 2000000000) := by
    nlinarith
  have hrt : (22975591957 / 125000000000 : ℝ) ^ t ≤ rVal ^ t :=
    pow_le_pow_left₀ (by norm_num) hr1 t
  have hqt : qVal ^ t ≤ (439868971337 / 500000000000 : ℝ) ^ t :=
    pow_le_pow_left₀ (by linarith) hq2 t
  have hth_le : 1 - (7668166469 / 10000000000 : ℝ) * (439868971337 / 500000000000) ^ t ≤
      1 - thetaVal * qVal ^ t := by
    have : thetaVal * qVal ^ t ≤
        (7668166469 / 10000000000 : ℝ) * (439868971337 / 500000000000) ^ t :=
      mul_le_mul ht2 hqt (by positivity) (by norm_num)
    linarith
  have hth_pos : 0 < 1 - (7668166469 / 10000000000 : ℝ) * (439868971337 / 500000000000) ^ t := by
    have : (439868971337 / 500000000000 : ℝ) ^ t ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    nlinarith
  have hden_pos : 0 < (4 : ℝ) ^ (t + 1) * (22975591957 / 125000000000) ^ t *
      (1 - (7668166469 / 10000000000) * (439868971337 / 500000000000) ^ t) := by
    positivity
  have hden_le : (4 : ℝ) ^ (t + 1) * (22975591957 / 125000000000) ^ t *
      (1 - (7668166469 / 10000000000) * (439868971337 / 500000000000) ^ t) ≤
      (4 : ℝ) ^ (t + 1) * rVal ^ t * (1 - thetaVal * qVal ^ t) := by
    have h4p : (0 : ℝ) ≤ (4 : ℝ) ^ (t + 1) := by positivity
    have h1 : (4 : ℝ) ^ (t + 1) * (22975591957 / 125000000000 : ℝ) ^ t ≤
        (4 : ℝ) ^ (t + 1) * rVal ^ t := mul_le_mul_of_nonneg_left hrt h4p
    exact mul_le_mul h1 hth_le (le_of_lt hth_pos) (by positivity)
  have hdiv := div_le_div₀ (by positivity) hnum hden_pos hden_le
  linarith

public lemma fVal_one_bounds : -11867 / 500000 ≤ fVal 1 ∧ fVal 1 ≤ -23733 / 1000000 :=
  ⟨fVal_ge_of_pos (by omega) (by norm_num), fVal_le_of_pos (by omega) (by norm_num)⟩

public lemma fVal_two_ge : 62867 / 1000000 ≤ fVal 2 := fVal_ge_of_pos (by omega) (by norm_num)

public lemma gVal_pos (t : ℕ) : 0 < gVal t := by
  unfold gVal Pdist Qdist
  have h1 : 0 < sliceMass t := sliceMass_pos t
  have h2 : 0 < MtotVal := param_order.2.2.2.2.2.2.2.2.2.2.2.2
  positivity

/-- For all `t ≥ 2`, `g (t + 1) > g t` (strictly increasing for `t ≥ 2`). -/
public lemma gVal_lt_succ_of_ge_two {t : ℕ} (ht : 2 ≤ t) : gVal t < gVal (t + 1) := by
  have hratio := gVal_ratio_of_ge_one (by omega : 1 ≤ t)
  have hgt : 0 < gVal t := gVal_pos t
  rw [← one_lt_div hgt, hratio]
  have hp := param_order
  have ⟨hr1, hr2⟩ := rVal_bounds
  have ⟨hq1, hq2⟩ := qVal_bounds
  have ⟨_, ht2⟩ := thetaVal_bounds
  have hqt_le : qVal ^ t ≤ qVal ^ 2 := pow_le_pow_of_le_one (by linarith) (by linarith) ht
  have hden_pos : 0 < 1 - thetaVal * qVal ^ (t + 1) := by
    have : qVal ^ (t + 1) ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    nlinarith
  have hnum_gt : 4 * rVal * (1 - thetaVal * qVal ^ (t + 1)) < 1 - thetaVal * qVal ^ t := by
    have hrew : 1 - thetaVal * qVal ^ t - 4 * rVal * (1 - thetaVal * qVal ^ (t + 1)) =
        (1 - 4 * rVal) - thetaVal * qVal ^ t * (1 - 4 * rVal * qVal) := by
      rw [pow_succ]; ring
    have h14z : 0 < 1 - 4 * rVal * qVal := by nlinarith
    have hq2_le : qVal ^ 2 ≤ (439868971337 / 500000000000 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by linarith) hq2 2
    have hprod : thetaVal * qVal ^ t * (1 - 4 * rVal * qVal) ≤
        (7668166469 / 10000000000) * (439868971337 / 500000000000) ^ 2 *
          (1 - 4 * (22975591957 / 125000000000) * (879737942673 / 1000000000000)) := by
      have ha : thetaVal * qVal ^ t ≤
          (7668166469 / 10000000000) * (439868971337 / 500000000000) ^ 2 :=
        mul_le_mul ht2 (le_trans hqt_le hq2_le) (by positivity) (by norm_num)
      have hb : 1 - 4 * rVal * qVal ≤
          1 - 4 * (22975591957 / 125000000000) * (879737942673 / 1000000000000) := by nlinarith
      exact mul_le_mul ha hb (le_of_lt h14z) (by positivity)
    linarith
  have h4r : 0 < 4 * rVal := by linarith
  have hprod_pos : 0 < 4 * rVal * (1 - thetaVal * qVal ^ (t + 1)) := mul_pos h4r hden_pos
  have heq : (1 / (4 * rVal)) * ((1 - thetaVal * qVal ^ t) / (1 - thetaVal * qVal ^ (t + 1))) =
      (1 - thetaVal * qVal ^ t) / (4 * rVal * (1 - thetaVal * qVal ^ (t + 1))) := by
    field_simp [ne_of_gt h4r, ne_of_gt hden_pos]
  rw [heq, one_lt_div hprod_pos]
  exact hnum_gt

/-- Universal sign-change theorem: `f t > 0` for **all** `t ≥ 2`. -/
public theorem f_pos_of_ge_two {t : ℕ} (ht : 2 ≤ t) : 0 < fVal t := by
  induction t, ht using Nat.le_induction with
  | base => linarith [fVal_two_ge]
  | succ k hk ih =>
    have hlt := gVal_lt_succ_of_ge_two hk
    unfold fVal at ih ⊢
    linarith

/-- Universal prefix-extension growth bound for **all** `t ≥ 1`. -/
public theorem prefix_extension_growth :
    gVal 0 < 1 ∧ 1 < 1 / (4 * rVal) ∧ 1 / (4 * rVal) < 1 / (4 * zVal) ∧
    ∀ t : ℕ, 1 ≤ t → gVal t / gVal (t - 1) < 1 / (4 * rVal) := by
  have hp := param_order
  have h4r : 0 < 4 * rVal := by linarith
  have h4z : 0 < 4 * zVal := by linarith
  refine ⟨by linarith [fVal_zero_bounds.2, show fVal 0 = gVal 0 - 1 from rfl],
    by rw [one_lt_div h4r]; linarith,
    one_div_lt_one_div_of_lt h4z (by linarith), ?_⟩
  intro t ht
  cases t with
  | zero => omega
  | succ k =>
    simp only [Nat.add_sub_cancel]
    cases k with
    | zero =>
      have hg0 : 1 - 38 / 15625 ≤ gVal 0 := by linarith [fVal_zero_bounds.1, show fVal 0 = gVal 0 - 1 from rfl]
      have hg1 : gVal 1 ≤ 1 - 23733 / 1000000 := by linarith [fVal_one_bounds.2, show fVal 1 = gVal 1 - 1 from rfl]
      have hdiv : gVal 1 / gVal 0 < 1 := by
        rw [div_lt_one (by linarith)]; linarith
      have h14r : 1 < 1 / (4 * rVal) := by rw [one_lt_div h4r]; linarith
      linarith
    | succ m =>
      rw [gVal_ratio_of_ge_one (by omega)]
      have hqt_lt : qVal ^ (m + 2) < qVal ^ (m + 1) := by
        rw [pow_succ]
        have : 0 < qVal ^ (m + 1) := pow_pos (by linarith) (m + 1)
        nlinarith
      have hden_pos : 0 < 1 - thetaVal * qVal ^ (m + 2) := by
        have : qVal ^ (m + 2) ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
        nlinarith
      have hfrac : (1 - thetaVal * qVal ^ (m + 1)) / (1 - thetaVal * qVal ^ (m + 2)) < 1 := by
        rw [div_lt_one hden_pos]; nlinarith
      nlinarith [one_div_pos.mpr h4r]

/-! ## Section 5: Rigorous Infinite-Series `Z(m)`, `B(m)` & Universal Max-Flow Inequalities -/

/-- Uniform geometric upper bound constant `C_g = 3(1 - q)M_tot / (4(1 - θ))`. -/
@[expose] public def CgVal : ℝ := 3 * (1 - qVal) * MtotVal / (4 * (1 - thetaVal))

public lemma gVal_le_Cg {t : ℕ} (ht : 1 ≤ t) :
    gVal t ≤ CgVal * (1 / (4 * rVal)) ^ t := by
  have ht0 : t ≠ 0 := by omega
  rw [gVal_eq_of_pos ht0]
  unfold CgVal
  have hp := param_order
  have h1t : 0 < 1 - thetaVal := by linarith
  have hqt : qVal ^ t ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  have hth_ge : 1 - thetaVal ≤ 1 - thetaVal * qVal ^ t := by nlinarith
  have h4rt : 0 < (4 * rVal) ^ t := pow_pos (by linarith) t
  have h1 : (4 : ℝ) ^ (t + 1) * rVal ^ t = 4 * (4 * rVal) ^ t := by
    rw [pow_succ, mul_pow]; ring
  have h2 : 3 * (1 - qVal) * MtotVal / (4 * (1 - thetaVal)) * (1 / (4 * rVal)) ^ t =
      3 * (1 - qVal) * MtotVal / (4 * (4 * rVal) ^ t * (1 - thetaVal)) := by
    rw [one_div_pow]
    field_simp [ne_of_gt h1t, ne_of_gt h4rt]
  rw [h1, h2]
  have hnum : 0 ≤ 3 * (1 - qVal) * MtotVal := by nlinarith
  have hden_le : 4 * (4 * rVal) ^ t * (1 - thetaVal) ≤
      4 * (4 * rVal) ^ t * (1 - thetaVal * qVal ^ t) :=
    mul_le_mul_of_nonneg_left hth_ge (by positivity)
  exact div_le_div₀ hnum le_rfl (by positivity) hden_le

public lemma summable_Z_term (m : ℕ) : Summable (fun u : ℕ => zVal ^ u * fVal (m + u)) := by
  have hp := param_order
  have hq4 : 0 ≤ qVal / 4 ∧ qVal / 4 < 1 := ⟨by linarith, by linarith⟩
  have hgeom : Summable (fun u : ℕ => (CgVal * (1 / (4 * rVal)) ^ m) * (qVal / 4) ^ u) :=
    (summable_geometric_of_lt_one hq4.1 hq4.2).mul_left _
  have hdom : ∀ u : ℕ, 2 ≤ u → ‖zVal ^ u * fVal (m + u)‖ ≤
      (CgVal * (1 / (4 * rVal)) ^ m) * (qVal / 4) ^ u := by
    intro u hu
    have hfpos : 0 < fVal (m + u) := f_pos_of_ge_two (by omega)
    have hnonneg : 0 ≤ zVal ^ u * fVal (m + u) := mul_nonneg (pow_nonneg (by linarith) u) (le_of_lt hfpos)
    rw [Real.norm_of_nonneg hnonneg]
    have hfle : fVal (m + u) ≤ gVal (m + u) := by unfold fVal; linarith
    have hgle := gVal_le_Cg (t := m + u) (by omega)
    have hzq : zVal * (1 / (4 * rVal)) = qVal / 4 := by
      unfold qVal; field_simp [ne_of_gt (by linarith : 0 < rVal)]
    calc zVal ^ u * fVal (m + u)
        ≤ zVal ^ u * (CgVal * (1 / (4 * rVal)) ^ (m + u)) :=
          mul_le_mul_of_nonneg_left (le_trans hfle hgle) (pow_nonneg (by linarith) u)
      _ = (CgVal * (1 / (4 * rVal)) ^ m) * (zVal * (1 / (4 * rVal))) ^ u := by
          rw [pow_add, mul_pow]; ring
      _ = (CgVal * (1 / (4 * rVal)) ^ m) * (qVal / 4) ^ u := by rw [hzq]
  exact Summable.of_norm_bounded_eventually_nat hgeom
    (Filter.eventually_atTop.mpr ⟨2, hdom⟩)

/-- Infinite series `Z(m) = ∑_{u ≥ 0} z^u f_{m + u}`. -/
@[expose] public def ZVal (m : ℕ) : ℝ := ∑' u : ℕ, zVal ^ u * fVal (m + u)

/-- Exact lower bound on `Z(m)` from a finite partial sum when `m + N ≥ 2`. -/
public lemma ZVal_ge_sum (m N : ℕ) (hN : 2 ≤ m + N) :
    (∑ u ∈ range N, zVal ^ u * fVal (m + u)) ≤ ZVal m := by
  unfold ZVal
  have hs := summable_Z_term m
  rw [← hs.sum_add_tsum_nat_add N]
  have htail : 0 ≤ ∑' u : ℕ, zVal ^ (u + N) * fVal (m + (u + N)) := by
    apply tsum_nonneg
    intro u
    exact mul_nonneg (pow_nonneg (by linarith [param_order]) _) (le_of_lt (f_pos_of_ge_two (by omega)))
  linarith

/-- Exact upper bound on `Z(m)` from a finite partial sum plus geometric tail when `m + N ≥ 2`. -/
public lemma ZVal_le_sum_add_tail (m N : ℕ) (hN : 2 ≤ m + N) :
    ZVal m ≤ (∑ u ∈ range N, zVal ^ u * fVal (m + u)) +
      CgVal * (1 / (4 * rVal)) ^ m * (qVal / 4) ^ N / (1 - qVal / 4) := by
  unfold ZVal
  have hp := param_order
  have hs := summable_Z_term m
  rw [← hs.sum_add_tsum_nat_add N]
  have hq4 : 0 ≤ qVal / 4 ∧ qVal / 4 < 1 := ⟨by linarith, by linarith⟩
  have hgeom : HasSum (fun u : ℕ => (CgVal * (1 / (4 * rVal)) ^ m * (qVal / 4) ^ N) * (qVal / 4) ^ u)
      ((CgVal * (1 / (4 * rVal)) ^ m * (qVal / 4) ^ N) * (1 - qVal / 4)⁻¹) :=
    (hasSum_geometric_of_lt_one hq4.1 hq4.2).mul_left _
  have hle : (∑' u : ℕ, zVal ^ (u + N) * fVal (m + (u + N))) ≤
      ∑' u : ℕ, (CgVal * (1 / (4 * rVal)) ^ m * (qVal / 4) ^ N) * (qVal / 4) ^ u := by
    apply (hs.comp_injective (add_left_injective N)).tsum_le_tsum _ hgeom.summable
    intro u
    have hfle : fVal (m + (u + N)) ≤ gVal (m + (u + N)) := by unfold fVal; linarith
    have hgle := gVal_le_Cg (t := m + (u + N)) (by omega)
    have hzq : zVal * (1 / (4 * rVal)) = qVal / 4 := by
      unfold qVal; field_simp [ne_of_gt (by linarith : 0 < rVal)]
    calc zVal ^ (u + N) * fVal (m + (u + N))
        ≤ zVal ^ (u + N) * (CgVal * (1 / (4 * rVal)) ^ (m + (u + N))) :=
          mul_le_mul_of_nonneg_left (le_trans hfle hgle) (pow_nonneg (by linarith) _)
      _ = (CgVal * (1 / (4 * rVal)) ^ m) * (zVal * (1 / (4 * rVal))) ^ (u + N) := by
          rw [pow_add, mul_pow]; ring
      _ = (CgVal * (1 / (4 * rVal)) ^ m * (qVal / 4) ^ N) * (qVal / 4) ^ u := by
          rw [hzq, pow_add]; ring
  rw [hgeom.tsum_eq, ← div_eq_mul_inv] at hle
  linarith

/-- For all `m ≥ 2`, `Z(m) > 0`. -/
public theorem Z_pos_of_ge_two {m : ℕ} (hm : 2 ≤ m) : 0 < ZVal m := by
  have h0 : fVal m ≤ ZVal m := by
    have h := ZVal_ge_sum m 1 (by omega)
    simpa using h
  linarith [f_pos_of_ge_two hm]

/-- Upper bound `Z(m) ≤ C_g * (4r)^(-m) / (1 - q/4)` for all `m ≥ 2`, used for summability of `B(m)`. -/
public lemma ZVal_le_Cg_of_ge_two {m : ℕ} (hm : 2 ≤ m) :
    ZVal m ≤ CgVal * (1 / (4 * rVal)) ^ m / (1 - qVal / 4) := by
  have h := ZVal_le_sum_add_tail m 0 (by omega)
  simpa using h

public lemma summable_B_term (m : ℕ) : Summable (fun d : ℕ => rVal ^ d * ZVal (m + d)) := by
  have hp := param_order
  have hgeom : Summable (fun d : ℕ => (CgVal * (1 / (4 * rVal)) ^ m / (1 - qVal / 4)) * (1 / 4 : ℝ) ^ d) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hdom : ∀ d : ℕ, 2 ≤ d → ‖rVal ^ d * ZVal (m + d)‖ ≤
      (CgVal * (1 / (4 * rVal)) ^ m / (1 - qVal / 4)) * (1 / 4 : ℝ) ^ d := by
    intro d hd
    have hZp : 0 < ZVal (m + d) := Z_pos_of_ge_two (by omega)
    have hnn : 0 ≤ rVal ^ d * ZVal (m + d) := mul_nonneg (pow_nonneg (by linarith) d) (le_of_lt hZp)
    rw [Real.norm_of_nonneg hnn]
    have hle := ZVal_le_Cg_of_ge_two (m := m + d) (by omega)
    have hrr : rVal * (1 / (4 * rVal)) = 1 / 4 := by
      field_simp [ne_of_gt (by linarith : 0 < rVal)]
    calc rVal ^ d * ZVal (m + d)
        ≤ rVal ^ d * (CgVal * (1 / (4 * rVal)) ^ (m + d) / (1 - qVal / 4)) :=
          mul_le_mul_of_nonneg_left hle (pow_nonneg (by linarith) d)
      _ = (CgVal * (1 / (4 * rVal)) ^ m / (1 - qVal / 4)) * (rVal * (1 / (4 * rVal))) ^ d := by
          rw [pow_add, mul_pow]; ring
      _ = (CgVal * (1 / (4 * rVal)) ^ m / (1 - qVal / 4)) * (1 / 4 : ℝ) ^ d := by rw [hrr]
  exact Summable.of_norm_bounded_eventually_nat hgeom
    (Filter.eventually_atTop.mpr ⟨2, hdom⟩)

/-- Infinite series `B(m) = ∑_{d ≥ 0} r^d Z(m + d)`. -/
@[expose] public def BVal (m : ℕ) : ℝ := ∑' d : ℕ, rVal ^ d * ZVal (m + d)

public lemma BVal_ge_sum (m D : ℕ) (hD : 2 ≤ m + D) :
    (∑ d ∈ range D, rVal ^ d * ZVal (m + d)) ≤ BVal m := by
  unfold BVal
  have hs := summable_B_term m
  rw [← hs.sum_add_tsum_nat_add D]
  have htail : 0 ≤ ∑' d : ℕ, rVal ^ (d + D) * ZVal (m + (d + D)) := by
    apply tsum_nonneg
    intro d
    exact mul_nonneg (pow_nonneg (by linarith [param_order]) _) (le_of_lt (Z_pos_of_ge_two (by omega)))
  linarith

public theorem B_pos_of_ge_two {m : ℕ} (hm : 2 ≤ m) : 0 < BVal m := by
  have h := BVal_ge_sum m 1 (by omega)
  simp only [range_one, sum_singleton, pow_zero, one_mul, add_zero] at h
  linarith [Z_pos_of_ge_two hm]

/-! ### Finite rational enclosures for `fVal (0..15)` and `ZVal (0..11)` -/

public lemma fVal_ge_3 : 57437 / 250000 ≤ fVal 3 := fVal_ge_of_pos (by omega) (by norm_num)
public lemma fVal_ge_4 : 59799 / 125000 ≤ fVal 4 := fVal_ge_of_pos (by omega) (by norm_num)
public lemma fVal_ge_5 : 412217 / 500000 ≤ fVal 5 := fVal_ge_of_pos (by omega) (by norm_num)
public lemma fVal_ge_6 : 129439 / 100000 ≤ fVal 6 := fVal_ge_of_pos (by omega) (by norm_num)
public lemma fVal_ge_7 : 1926573 / 1000000 ≤ fVal 7 := fVal_ge_of_pos (by omega) (by norm_num)
public lemma fVal_ge_8 : 346753 / 125000 ≤ fVal 8 := fVal_ge_of_pos (by omega) (by norm_num)
public lemma fVal_ge_9 : 3909127 / 1000000 ≤ fVal 9 := fVal_ge_of_pos (by omega) (by norm_num)
public lemma fVal_ge_10 : 678771 / 125000 ≤ fVal 10 := fVal_ge_of_pos (by omega) (by norm_num)
public lemma fVal_ge_11 : 7470348 / 1000000 ≤ fVal 11 := fVal_ge_of_pos (by omega) (by norm_num)
public lemma fVal_ge_12 : 10210113 / 1000000 ≤ fVal 12 := fVal_ge_of_pos (by omega) (by norm_num)
public lemma fVal_ge_13 : 13893907 / 1000000 ≤ fVal 13 := fVal_ge_of_pos (by omega) (by norm_num)
public lemma fVal_ge_14 : 2356621 / 125000 ≤ fVal 14 := fVal_ge_of_pos (by omega) (by norm_num)
public lemma fVal_ge_15 : 25536289 / 1000000 ≤ fVal 15 := fVal_ge_of_pos (by omega) (by norm_num)

public lemma fVal_le_2 : fVal 2 ≤ 62869 / 1000000 := fVal_le_of_pos (by omega) (by norm_num)
public lemma fVal_le_3 : fVal 3 ≤ 229749 / 1000000 := fVal_le_of_pos (by omega) (by norm_num)
public lemma fVal_le_4 : fVal 4 ≤ 478393 / 1000000 := fVal_le_of_pos (by omega) (by norm_num)
public lemma fVal_le_5 : fVal 5 ≤ 164887 / 200000 := fVal_le_of_pos (by omega) (by norm_num)
public lemma fVal_le_6 : fVal 6 ≤ 1294391 / 1000000 := fVal_le_of_pos (by omega) (by norm_num)
public lemma fVal_le_7 : fVal 7 ≤ 963287 / 500000 := fVal_le_of_pos (by omega) (by norm_num)
public lemma fVal_le_8 : fVal 8 ≤ 110961 / 40000 := fVal_le_of_pos (by omega) (by norm_num)

public lemma CgVal_le : CgVal ≤ 1003 / 1000 := by
  unfold CgVal
  have ⟨hq1, _⟩ := qVal_bounds
  have ⟨_, ht2⟩ := thetaVal_bounds
  have ⟨_, hMt2⟩ := MtotVal_bounds
  have hden : 0 < 4 * (1 - thetaVal) := by linarith
  rw [div_le_iff₀ hden]
  nlinarith

public lemma Z_zero_bounds : -401 / 125000 ≤ ZVal 0 ∧ ZVal 0 ≤ -318 / 100000 := by
  constructor
  · have h := ZVal_ge_sum 0 8 (by omega)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h
    have hz : zVal = 1617 / 10000 := rfl
    rw [hz] at h
    linarith [h, fVal_zero_bounds.1, fVal_one_bounds.1, fVal_two_ge, fVal_ge_3,
      fVal_ge_4, fVal_ge_5, fVal_ge_6, fVal_ge_7]
  · have h := ZVal_le_sum_add_tail 0 8 (by omega)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      pow_zero, mul_one] at h
    have hz : zVal = 1617 / 10000 := rfl
    rw [hz] at h
    have ⟨_, hq2⟩ := qVal_bounds
    have hq4_le : qVal / 4 ≤ 439868971337 / 2000000000000 := by linarith
    have htail : CgVal * (qVal / 4) ^ 8 / (1 - qVal / 4) ≤ 1 / 100000 := by
      have hnum : CgVal * (qVal / 4) ^ 8 ≤ (1003 / 1000) * (439868971337 / 2000000000000 : ℝ) ^ 8 :=
        mul_le_mul CgVal_le (pow_le_pow_left₀ (by linarith [param_order]) hq4_le 8)
          (by positivity) (by norm_num)
      have hden : 0 < 1 - qVal / 4 := by linarith [param_order]
      rw [div_le_iff₀ hden]
      have h1 : (1003 / 1000 : ℝ) * (439868971337 / 2000000000000) ^ 8 ≤
          (1 / 100000) * (1 - 439868971337 / 2000000000000) := by norm_num
      nlinarith
    linarith [h, htail, fVal_zero_bounds.2, fVal_one_bounds.2, fVal_le_2, fVal_le_3,
      fVal_le_4, fVal_le_5, fVal_le_6, fVal_le_7]

public lemma Z_one_bounds : -479 / 100000 ≤ ZVal 1 ∧ ZVal 1 ≤ -475 / 100000 := by
  constructor
  · have h := ZVal_ge_sum 1 8 (by omega)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h
    have hz : zVal = 1617 / 10000 := rfl
    rw [hz] at h
    norm_num at h
    linarith [h, fVal_one_bounds.1, fVal_two_ge, fVal_ge_3, fVal_ge_4,
      fVal_ge_5, fVal_ge_6, fVal_ge_7, fVal_ge_8]
  · have h := ZVal_le_sum_add_tail 1 8 (by omega)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_one] at h
    have hz : zVal = 1617 / 10000 := rfl
    rw [hz] at h
    norm_num at h
    rw [show rVal⁻¹ * (1 / 4) = 1 / (4 * rVal) by ring] at h
    have ⟨hr1, _⟩ := rVal_bounds
    have ⟨_, hq2⟩ := qVal_bounds
    have hq4_le : qVal / 4 ≤ 439868971337 / 2000000000000 := by linarith
    have h4r_ge : 1 / (4 * rVal) ≤ 125000000000 / (4 * 22975591957) := by
      have hpos : (0 : ℝ) < 4 * (22975591957 / 125000000000) := by norm_num
      have hle : 4 * (22975591957 / 125000000000 : ℝ) ≤ 4 * rVal := by linarith
      have hd := one_div_le_one_div_of_le hpos hle
      norm_num at hd ⊢
      exact hd
    have htail : CgVal * (1 / (4 * rVal)) * (qVal / 4) ^ 8 / (1 - qVal / 4) ≤ 1 / 100000 := by
      have h1 : CgVal * (1 / (4 * rVal)) ≤ (1003 / 1000) * (125000000000 / (4 * 22975591957)) :=
        mul_le_mul CgVal_le h4r_ge (by positivity) (by norm_num)
      have hnum : CgVal * (1 / (4 * rVal)) * (qVal / 4) ^ 8 ≤
          (1003 / 1000) * (125000000000 / (4 * 22975591957)) *
            (439868971337 / 2000000000000 : ℝ) ^ 8 :=
        mul_le_mul h1 (pow_le_pow_left₀ (by linarith [param_order]) hq4_le 8)
          (by positivity) (by norm_num)
      have hden : 0 < 1 - qVal / 4 := by linarith [param_order]
      rw [div_le_iff₀ hden]
      have h2 : (1003 / 1000 : ℝ) * (125000000000 / (4 * 22975591957)) *
            (439868971337 / 2000000000000) ^ 8 ≤
          (1 / 100000) * (1 - 439868971337 / 2000000000000) := by norm_num
      nlinarith
    linarith [h, htail, fVal_one_bounds.2, fVal_le_2, fVal_le_3, fVal_le_4,
      fVal_le_5, fVal_le_6, fVal_le_7, fVal_le_8]

public theorem Z_zero_neg : ZVal 0 < 0 := by linarith [Z_zero_bounds.2]
public theorem Z_one_neg : ZVal 1 < 0 := by linarith [Z_one_bounds.2]

public lemma Z_ge_2 : 3653 / 31250 ≤ ZVal 2 := by
  have h := ZVal_ge_sum 2 5 (by omega)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h
  have hz : zVal = 1617 / 10000 := rfl; rw [hz] at h; norm_num at h
  linarith [h, fVal_two_ge, fVal_ge_3, fVal_ge_4, fVal_ge_5, fVal_ge_6]

public lemma Z_ge_3 : 6709 / 20000 ≤ ZVal 3 := by
  have h := ZVal_ge_sum 3 5 (by omega)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h
  have hz : zVal = 1617 / 10000 := rfl; rw [hz] at h; norm_num at h
  linarith [h, fVal_ge_3, fVal_ge_4, fVal_ge_5, fVal_ge_6, fVal_ge_7]

public lemma Z_ge_4 : 655589 / 1000000 ≤ ZVal 4 := by
  have h := ZVal_ge_sum 4 5 (by omega)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h
  have hz : zVal = 1617 / 10000 := rfl; rw [hz] at h; norm_num at h
  linarith [h, fVal_ge_4, fVal_ge_5, fVal_ge_6, fVal_ge_7, fVal_ge_8]

public lemma Z_ge_5 : 1098511 / 1000000 ≤ ZVal 5 := by
  have h := ZVal_ge_sum 5 5 (by omega)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h
  have hz : zVal = 1617 / 10000 := rfl; rw [hz] at h; norm_num at h
  linarith [h, fVal_ge_5, fVal_ge_6, fVal_ge_7, fVal_ge_8, fVal_ge_9]

public lemma Z_ge_6 : 26542 / 15625 ≤ ZVal 6 := by
  have h := ZVal_ge_sum 6 5 (by omega)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h
  have hz : zVal = 1617 / 10000 := rfl; rw [hz] at h; norm_num at h
  linarith [h, fVal_ge_6, fVal_ge_7, fVal_ge_8, fVal_ge_9, fVal_ge_10]

public lemma Z_ge_7 : 2505409 / 1000000 ≤ ZVal 7 := by
  have h := ZVal_ge_sum 7 5 (by omega)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h
  have hz : zVal = 1617 / 10000 := rfl; rw [hz] at h; norm_num at h
  linarith [h, fVal_ge_7, fVal_ge_8, fVal_ge_9, fVal_ge_10, fVal_ge_11]

public lemma Z_ge_8 : 896669 / 250000 ≤ ZVal 8 := by
  have h := ZVal_ge_sum 8 5 (by omega)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h
  have hz : zVal = 1617 / 10000 := rfl; rw [hz] at h; norm_num at h
  linarith [h, fVal_ge_8, fVal_ge_9, fVal_ge_10, fVal_ge_11, fVal_ge_12]

public lemma Z_ge_9 : 2517589 / 500000 ≤ ZVal 9 := by
  have h := ZVal_ge_sum 9 5 (by omega)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h
  have hz : zVal = 1617 / 10000 := rfl; rw [hz] at h; norm_num at h
  linarith [h, fVal_ge_9, fVal_ge_10, fVal_ge_11, fVal_ge_12, fVal_ge_13]

public lemma Z_ge_10 : 6976717 / 1000000 ≤ ZVal 10 := by
  have h := ZVal_ge_sum 10 5 (by omega)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h
  have hz : zVal = 1617 / 10000 := rfl; rw [hz] at h; norm_num at h
  linarith [h, fVal_ge_10, fVal_ge_11, fVal_ge_12, fVal_ge_13, fVal_ge_14]

public lemma Z_ge_11 : 958177 / 100000 ≤ ZVal 11 := by
  have h := ZVal_ge_sum 11 5 (by omega)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h
  have hz : zVal = 1617 / 10000 := rfl; rw [hz] at h; norm_num at h
  linarith [h, fVal_ge_11, fVal_ge_12, fVal_ge_13, fVal_ge_14, fVal_ge_15]

/-- Helper: lower bound `r^d * Z` when `Z ≥ c ≥ 0`. -/
public lemma rpow_mul_Z_ge {d : ℕ} {Z c : ℝ} (hc : 0 ≤ c) (hZ : c ≤ Z) :
    (22975591957 / 125000000000 : ℝ) ^ d * c ≤ rVal ^ d * Z := by
  have hr0 : 0 ≤ rVal := by linarith [param_order]
  exact mul_le_mul (pow_le_pow_left₀ (by norm_num) rVal_bounds.1 d) hZ hc (pow_nonneg hr0 d)

public lemma B_ge_1 : 337 / 10000 ≤ BVal 1 := by
  have h := BVal_ge_sum 1 6 (by omega)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, one_mul] at h
  linarith [h, Z_one_bounds.1,
    rpow_mul_Z_ge (d := 1) (by norm_num) Z_ge_2,
    rpow_mul_Z_ge (d := 2) (by norm_num) Z_ge_3,
    rpow_mul_Z_ge (d := 3) (by norm_num) Z_ge_4,
    rpow_mul_Z_ge (d := 4) (by norm_num) Z_ge_5,
    rpow_mul_Z_ge (d := 5) (by norm_num) Z_ge_6]

public lemma B_ge_2 : 2099 / 10000 ≤ BVal 2 := by
  have h := BVal_ge_sum 2 6 (by omega)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, one_mul] at h
  linarith [h, Z_ge_2,
    rpow_mul_Z_ge (d := 1) (by norm_num) Z_ge_3,
    rpow_mul_Z_ge (d := 2) (by norm_num) Z_ge_4,
    rpow_mul_Z_ge (d := 3) (by norm_num) Z_ge_5,
    rpow_mul_Z_ge (d := 4) (by norm_num) Z_ge_6,
    rpow_mul_Z_ge (d := 5) (by norm_num) Z_ge_7]

public lemma B_ge_3 : 5072 / 10000 ≤ BVal 3 := by
  have h := BVal_ge_sum 3 6 (by omega)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, one_mul] at h
  linarith [h, Z_ge_3,
    rpow_mul_Z_ge (d := 1) (by norm_num) Z_ge_4,
    rpow_mul_Z_ge (d := 2) (by norm_num) Z_ge_5,
    rpow_mul_Z_ge (d := 3) (by norm_num) Z_ge_6,
    rpow_mul_Z_ge (d := 4) (by norm_num) Z_ge_7,
    rpow_mul_Z_ge (d := 5) (by norm_num) Z_ge_8]

public lemma B_ge_4 : 9355 / 10000 ≤ BVal 4 := by
  have h := BVal_ge_sum 4 6 (by omega)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, one_mul] at h
  linarith [h, Z_ge_4,
    rpow_mul_Z_ge (d := 1) (by norm_num) Z_ge_5,
    rpow_mul_Z_ge (d := 2) (by norm_num) Z_ge_6,
    rpow_mul_Z_ge (d := 3) (by norm_num) Z_ge_7,
    rpow_mul_Z_ge (d := 4) (by norm_num) Z_ge_8,
    rpow_mul_Z_ge (d := 5) (by norm_num) Z_ge_9]

public lemma B_ge_5 : 15248 / 10000 ≤ BVal 5 := by
  have h := BVal_ge_sum 5 6 (by omega)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, one_mul] at h
  linarith [h, Z_ge_5,
    rpow_mul_Z_ge (d := 1) (by norm_num) Z_ge_6,
    rpow_mul_Z_ge (d := 2) (by norm_num) Z_ge_7,
    rpow_mul_Z_ge (d := 3) (by norm_num) Z_ge_8,
    rpow_mul_Z_ge (d := 4) (by norm_num) Z_ge_9,
    rpow_mul_Z_ge (d := 5) (by norm_num) Z_ge_10]

public lemma B_ge_6 : 23216 / 10000 ≤ BVal 6 := by
  have h := BVal_ge_sum 6 6 (by omega)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, one_mul] at h
  linarith [h, Z_ge_6,
    rpow_mul_Z_ge (d := 1) (by norm_num) Z_ge_7,
    rpow_mul_Z_ge (d := 2) (by norm_num) Z_ge_8,
    rpow_mul_Z_ge (d := 3) (by norm_num) Z_ge_9,
    rpow_mul_Z_ge (d := 4) (by norm_num) Z_ge_10,
    rpow_mul_Z_ge (d := 5) (by norm_num) Z_ge_11]

/-- The exact lower-set max-flow margin for threshold `m ≥ 1`. -/
@[expose] public def maxFlowMargin (m : ℕ) : ℝ :=
  BVal m +
  (∑ j ∈ Icc 1 5, vStar ^ j * zVal ^ (-((min j m : ℕ) : ℤ)) * min 0 (ZVal (m - j))) +
  (if m ≤ 6 then betaVal * vStar ^ 6 * zVal ^ (-(m : ℤ)) * fVal 0 else 0)

public lemma vStar_pow_le (j : ℕ) : vStar ^ j ≤ (7680207271 / 15625000000 : ℝ) ^ j :=
  pow_le_pow_left₀ (le_of_lt param_order.2.2.2.2.2.2.1) vStar_bounds.2 j

public lemma neg_term_ge {j m : ℕ} {c : ℝ} (hc : c ≤ 0) (hZ : c ≤ ZVal (m - j)) :
    (7680207271 / 15625000000 : ℝ) ^ j * zVal ^ (-((min j m : ℕ) : ℤ)) * c ≤
      vStar ^ j * zVal ^ (-((min j m : ℕ) : ℤ)) * min 0 (ZVal (m - j)) := by
  have hmin : c ≤ min 0 (ZVal (m - j)) := le_min hc hZ
  have hv0 : 0 ≤ vStar := le_of_lt param_order.2.2.2.2.2.2.1
  have hz0 : 0 < zVal := param_order.1
  have h1 : vStar ^ j * zVal ^ (-((min j m : ℕ) : ℤ)) * c ≤
      vStar ^ j * zVal ^ (-((min j m : ℕ) : ℤ)) * min 0 (ZVal (m - j)) :=
    mul_le_mul_of_nonneg_left hmin (mul_nonneg (pow_nonneg hv0 j) (zpow_nonneg (le_of_lt hz0) _))
  have h2 : (7680207271 / 15625000000 : ℝ) ^ j * zVal ^ (-((min j m : ℕ) : ℤ)) * c ≤
      vStar ^ j * zVal ^ (-((min j m : ℕ) : ℤ)) * c := by
    have hv := vStar_pow_le j
    have hz : 0 ≤ zVal ^ (-((min j m : ℕ) : ℤ)) := zpow_nonneg (le_of_lt hz0) _
    nlinarith [mul_le_mul_of_nonneg_right hv hz]
  linarith

public lemma single_pt_ge {m : ℕ} :
    betaVal * (7680207271 / 15625000000 : ℝ) ^ 6 * zVal ^ (-(m : ℤ)) * (-38 / 15625) ≤
      betaVal * vStar ^ 6 * zVal ^ (-(m : ℤ)) * fVal 0 := by
  have hv0 : 0 ≤ vStar := le_of_lt param_order.2.2.2.2.2.2.1
  have hz0 : 0 < zVal := param_order.1
  have hbe0 : 0 ≤ betaVal := by unfold betaVal; norm_num
  have h1 : betaVal * vStar ^ 6 * zVal ^ (-(m : ℤ)) * (-38 / 15625) ≤
      betaVal * vStar ^ 6 * zVal ^ (-(m : ℤ)) * fVal 0 :=
    mul_le_mul_of_nonneg_left fVal_zero_bounds.1
      (mul_nonneg (mul_nonneg hbe0 (pow_nonneg hv0 6)) (zpow_nonneg (le_of_lt hz0) _))
  have hv := vStar_pow_le 6
  have hbz : 0 ≤ betaVal * zVal ^ (-(m : ℤ)) := mul_nonneg hbe0 (zpow_nonneg (le_of_lt hz0) _)
  have h2 : betaVal * (7680207271 / 15625000000 : ℝ) ^ 6 * zVal ^ (-(m : ℤ)) * (-38 / 15625) ≤
      betaVal * vStar ^ 6 * zVal ^ (-(m : ℤ)) * (-38 / 15625) := by
    nlinarith [mul_le_mul_of_nonneg_right hv hbz]
  linarith

/-- Universal lower-set max-flow positivity: `maxFlowMargin m > 0` for **all** `m ≥ 1`. -/
public theorem maxflow_lower_set_pos (m : ℕ) (hm : 1 ≤ m) : 0 < maxFlowMargin m := by
  unfold maxFlowMargin
  by_cases hm7 : 7 ≤ m
  · have hsum : (∑ j ∈ Icc 1 5, vStar ^ j * zVal ^ (-((min j m : ℕ) : ℤ)) * min 0 (ZVal (m - j))) = 0 := by
      apply sum_eq_zero
      intro j hj
      have hj5 : j ≤ 5 := (mem_Icc.mp hj).2
      have hZp : 0 < ZVal (m - j) := Z_pos_of_ge_two (by omega)
      rw [min_eq_left (le_of_lt hZp), mul_zero]
    rw [hsum, add_zero, if_neg (by omega), add_zero]
    exact B_pos_of_ge_two (by omega)
  · rw [sum_Icc_1_5]
    have hsp := single_pt_ge (m := m)
    have hZ0 := Z_zero_bounds.1
    have hZ1 := Z_one_bounds.1
    have hz : zVal = 1617 / 10000 := rfl
    have hbe : betaVal = 14 / 25 := rfl
    interval_cases m
    · -- m = 1
      simp only [show (1 : ℕ) ≤ 6 by omega, ↓reduceIte]
      have t1 := neg_term_ge (j := 1) (m := 1) (c := -401 / 125000) (by norm_num) hZ0
      have t2 := neg_term_ge (j := 2) (m := 1) (c := -401 / 125000) (by norm_num) hZ0
      have t3 := neg_term_ge (j := 3) (m := 1) (c := -401 / 125000) (by norm_num) hZ0
      have t4 := neg_term_ge (j := 4) (m := 1) (c := -401 / 125000) (by norm_num) hZ0
      have t5 := neg_term_ge (j := 5) (m := 1) (c := -401 / 125000) (by norm_num) hZ0
      norm_num [hz, hbe] at t1 t2 t3 t4 t5 hsp ⊢
      linarith [B_ge_1, t1, t2, t3, t4, t5, hsp]
    · -- m = 2
      simp only [show (2 : ℕ) ≤ 6 by omega, ↓reduceIte]
      have t1 := neg_term_ge (j := 1) (m := 2) (c := -479 / 100000) (by norm_num) hZ1
      have t2 := neg_term_ge (j := 2) (m := 2) (c := -401 / 125000) (by norm_num) hZ0
      have t3 := neg_term_ge (j := 3) (m := 2) (c := -401 / 125000) (by norm_num) hZ0
      have t4 := neg_term_ge (j := 4) (m := 2) (c := -401 / 125000) (by norm_num) hZ0
      have t5 := neg_term_ge (j := 5) (m := 2) (c := -401 / 125000) (by norm_num) hZ0
      norm_num [hz, hbe] at t1 t2 t3 t4 t5 hsp ⊢
      linarith [B_ge_2, t1, t2, t3, t4, t5, hsp]
    · -- m = 3
      simp only [show (3 : ℕ) ≤ 6 by omega, ↓reduceIte]
      have t1 : vStar ^ 1 * zVal ^ (-((min 1 3 : ℕ) : ℤ)) * min 0 (ZVal (3 - 1)) = 0 := by
        rw [min_eq_left (le_of_lt (Z_pos_of_ge_two (by omega))), mul_zero]
      have t2 := neg_term_ge (j := 2) (m := 3) (c := -479 / 100000) (by norm_num) hZ1
      have t3 := neg_term_ge (j := 3) (m := 3) (c := -401 / 125000) (by norm_num) hZ0
      have t4 := neg_term_ge (j := 4) (m := 3) (c := -401 / 125000) (by norm_num) hZ0
      have t5 := neg_term_ge (j := 5) (m := 3) (c := -401 / 125000) (by norm_num) hZ0
      rw [t1]
      norm_num [hz, hbe] at t2 t3 t4 t5 hsp ⊢
      linarith [B_ge_3, t2, t3, t4, t5, hsp]
    · -- m = 4
      simp only [show (4 : ℕ) ≤ 6 by omega, ↓reduceIte]
      have t1 : vStar ^ 1 * zVal ^ (-((min 1 4 : ℕ) : ℤ)) * min 0 (ZVal (4 - 1)) = 0 := by
        rw [min_eq_left (le_of_lt (Z_pos_of_ge_two (by omega))), mul_zero]
      have t2 : vStar ^ 2 * zVal ^ (-((min 2 4 : ℕ) : ℤ)) * min 0 (ZVal (4 - 2)) = 0 := by
        rw [min_eq_left (le_of_lt (Z_pos_of_ge_two (by omega))), mul_zero]
      have t3 := neg_term_ge (j := 3) (m := 4) (c := -479 / 100000) (by norm_num) hZ1
      have t4 := neg_term_ge (j := 4) (m := 4) (c := -401 / 125000) (by norm_num) hZ0
      have t5 := neg_term_ge (j := 5) (m := 4) (c := -401 / 125000) (by norm_num) hZ0
      rw [t1, t2]
      norm_num [hz, hbe] at t3 t4 t5 hsp ⊢
      linarith [B_ge_4, t3, t4, t5, hsp]
    · -- m = 5
      simp only [show (5 : ℕ) ≤ 6 by omega, ↓reduceIte]
      have t1 : vStar ^ 1 * zVal ^ (-((min 1 5 : ℕ) : ℤ)) * min 0 (ZVal (5 - 1)) = 0 := by
        rw [min_eq_left (le_of_lt (Z_pos_of_ge_two (by omega))), mul_zero]
      have t2 : vStar ^ 2 * zVal ^ (-((min 2 5 : ℕ) : ℤ)) * min 0 (ZVal (5 - 2)) = 0 := by
        rw [min_eq_left (le_of_lt (Z_pos_of_ge_two (by omega))), mul_zero]
      have t3 : vStar ^ 3 * zVal ^ (-((min 3 5 : ℕ) : ℤ)) * min 0 (ZVal (5 - 3)) = 0 := by
        rw [min_eq_left (le_of_lt (Z_pos_of_ge_two (by omega))), mul_zero]
      have t4 := neg_term_ge (j := 4) (m := 5) (c := -479 / 100000) (by norm_num) hZ1
      have t5 := neg_term_ge (j := 5) (m := 5) (c := -401 / 125000) (by norm_num) hZ0
      rw [t1, t2, t3]
      norm_num [hz, hbe] at t4 t5 hsp ⊢
      linarith [B_ge_5, t4, t5, hsp]
    · -- m = 6
      simp only [show (6 : ℕ) ≤ 6 by omega, ↓reduceIte]
      have t1 : vStar ^ 1 * zVal ^ (-((min 1 6 : ℕ) : ℤ)) * min 0 (ZVal (6 - 1)) = 0 := by
        rw [min_eq_left (le_of_lt (Z_pos_of_ge_two (by omega))), mul_zero]
      have t2 : vStar ^ 2 * zVal ^ (-((min 2 6 : ℕ) : ℤ)) * min 0 (ZVal (6 - 2)) = 0 := by
        rw [min_eq_left (le_of_lt (Z_pos_of_ge_two (by omega))), mul_zero]
      have t3 : vStar ^ 3 * zVal ^ (-((min 3 6 : ℕ) : ℤ)) * min 0 (ZVal (6 - 3)) = 0 := by
        rw [min_eq_left (le_of_lt (Z_pos_of_ge_two (by omega))), mul_zero]
      have t4 : vStar ^ 4 * zVal ^ (-((min 4 6 : ℕ) : ℤ)) * min 0 (ZVal (6 - 4)) = 0 := by
        rw [min_eq_left (le_of_lt (Z_pos_of_ge_two (by omega))), mul_zero]
      have t5 := neg_term_ge (j := 5) (m := 6) (c := -479 / 100000) (by norm_num) hZ1
      rw [t1, t2, t3, t4]
      norm_num [hz, hbe] at t5 hsp ⊢
      linarith [B_ge_6, t5, hsp]

/-! ## Section 6: Exact KL Divergence `Delta` & Master Theorem -/

/-- Exact infinite-series KL divergence `Delta` of Theorem 1. -/
@[expose] public def deltaSeries : ℝ :=
  ∑' d : ℕ, 3 * (thetaVal * qVal) ^ (d + 1) / (4 * (d + 1 : ℝ) * (4 - qVal ^ (d + 1)))

@[expose] public def DeltaVal : ℝ :=
  (3 / 4 : ℝ) * Real.log (3 * MtotVal / (4 * M0Val)) +
  (1 / 4 : ℝ) * Real.log (3 * (1 - qVal) * MtotVal / 4) -
  (1 / 3 : ℝ) * Real.log (4 * rVal) +
  deltaSeries

public lemma summable_deltaSeries :
    Summable (fun d : ℕ => 3 * (thetaVal * qVal) ^ (d + 1) / (4 * (d + 1 : ℝ) * (4 - qVal ^ (d + 1)))) := by
  have hp := param_order
  have hq0 : 0 < qVal := hp.2.2.2.1
  have ht0 : 0 < thetaVal := hp.2.2.2.2.2.2.2.2.1
  have htq : 0 ≤ thetaVal * qVal ∧ thetaVal * qVal < 1 := ⟨by nlinarith, by nlinarith⟩
  have hgeom : Summable (fun d : ℕ => (thetaVal * qVal) ^ d) :=
    summable_geometric_of_lt_one htq.1 htq.2
  refine Summable.of_nonneg_of_le (fun d => ?_) (fun d => ?_) hgeom
  · have hq : qVal ^ (d + 1) ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    have hden : 0 < 4 - qVal ^ (d + 1) := by linarith
    positivity
  · have hq : qVal ^ (d + 1) ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    have hden : (12 : ℝ) ≤ 4 * (d + 1 : ℝ) * (4 - qVal ^ (d + 1)) := by
      have hd1 : (1 : ℝ) ≤ d + 1 := by linarith
      nlinarith
    have htqp : (thetaVal * qVal) ^ (d + 1) ≤ (thetaVal * qVal) ^ d := by
      rw [pow_succ]; nlinarith [pow_nonneg htq.1 d]
    rw [div_le_iff₀ (by linarith)]
    nlinarith [pow_nonneg htq.1 d]

/-- Exact geometric-series lower bound for `deltaSeries` via `-Real.log (1 - θ q^{k+1})`. -/
public lemma deltaSeries_ge_log_sum (K : ℕ) :
    (∑ k ∈ range K, (3 / (4 : ℝ) ^ (k + 2)) * (-Real.log (1 - thetaVal * qVal ^ (k + 1)))) ≤
      deltaSeries := by
  have hp := param_order
  have hq0 : 0 < qVal := hp.2.2.2.1
  have ht0 : 0 < thetaVal := hp.2.2.2.2.2.2.2.2.1
  have hlog : ∀ k : ℕ, HasSum (fun d : ℕ => (thetaVal * qVal ^ (k + 1)) ^ (d + 1) / (d + 1 : ℝ))
      (-Real.log (1 - thetaVal * qVal ^ (k + 1))) := by
    intro k
    have hq : qVal ^ (k + 1) ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    have habs : |thetaVal * qVal ^ (k + 1)| < 1 := by
      rw [abs_of_nonneg (by positivity)]
      nlinarith
    have hs := Real.hasSum_pow_div_log_of_abs_lt_one habs
    simpa [Nat.cast_add, Nat.cast_one] using hs
  have hsum_k : HasSum
      (fun d : ℕ => ∑ k ∈ range K, (3 / (4 : ℝ) ^ (k + 2)) *
        ((thetaVal * qVal ^ (k + 1)) ^ (d + 1) / (d + 1 : ℝ)))
      (∑ k ∈ range K, (3 / (4 : ℝ) ^ (k + 2)) * (-Real.log (1 - thetaVal * qVal ^ (k + 1)))) := by
    have h1 := hasSum_sum (s := range K) fun k _ => (hlog k).mul_left (3 / (4 : ℝ) ^ (k + 2))
    simpa using h1
  rw [← hsum_k.tsum_eq]
  unfold deltaSeries
  refine hsum_k.summable.tsum_le_tsum (fun d => ?_) summable_deltaSeries
  have hfact : (∑ k ∈ range K, (3 / (4 : ℝ) ^ (k + 2)) *
      ((thetaVal * qVal ^ (k + 1)) ^ (d + 1) / (d + 1 : ℝ))) =
      (3 * (thetaVal * qVal) ^ (d + 1) / (4 * (d + 1 : ℝ))) *
        ((1 / 4 : ℝ) * ∑ k ∈ range K, (qVal ^ (d + 1) / 4) ^ k) := by
    rw [mul_sum, mul_sum]
    refine sum_congr rfl fun k _ => ?_
    have hpow : (thetaVal * qVal ^ (k + 1)) ^ (d + 1) =
        (thetaVal * qVal) ^ (d + 1) * (qVal ^ (d + 1)) ^ k := by
      rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul]
      have hexp : (k + 1) * (d + 1) = (d + 1) + (d + 1) * k := by ring
      rw [hexp, pow_add]
      ring
    have h4 : (4 : ℝ) ^ (k + 2) = 4 * 4 * (4 : ℝ) ^ k := by
      rw [pow_add]; ring
    rw [hpow, h4, div_pow]
    have hd1 : (d : ℝ) + 1 ≠ 0 := by positivity
    have h4k : (4 : ℝ) ^ k ≠ 0 := by positivity
    field_simp [hd1, h4k]
  rw [hfact]
  have hqd_nn : 0 ≤ qVal ^ (d + 1) / 4 := by positivity
  have hqd_lt : qVal ^ (d + 1) / 4 < 1 := by
    have : qVal ^ (d + 1) ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    linarith
  have hgeom_le : ∑ k ∈ range K, (qVal ^ (d + 1) / 4) ^ k ≤ 1 / (1 - qVal ^ (d + 1) / 4) := by
    rw [geom_sum_eq (ne_of_lt hqd_lt)]
    have hden : 0 < 1 - qVal ^ (d + 1) / 4 := by linarith
    have h1 : ((qVal ^ (d + 1) / 4) ^ K - 1) / (qVal ^ (d + 1) / 4 - 1) =
        (1 - (qVal ^ (d + 1) / 4) ^ K) / (1 - qVal ^ (d + 1) / 4) := by
      rw [← neg_div_neg_eq]
      congr 1 <;> ring
    rw [h1]
    exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hqd_nn K]) (le_of_lt hden)
  have h4q : (1 / 4 : ℝ) * (1 / (1 - qVal ^ (d + 1) / 4)) = 1 / (4 - qVal ^ (d + 1)) := by
    have hne : 4 - qVal ^ (d + 1) ≠ 0 := by linarith
    have hne2 : 1 - qVal ^ (d + 1) / 4 ≠ 0 := by linarith
    field_simp [hne, hne2]
  have hstep : (1 / 4 : ℝ) * ∑ k ∈ range K, (qVal ^ (d + 1) / 4) ^ k ≤ 1 / (4 - qVal ^ (d + 1)) := by
    rw [← h4q]
    exact mul_le_mul_of_nonneg_left hgeom_le (by norm_num)
  have hpre : 0 ≤ 3 * (thetaVal * qVal) ^ (d + 1) / (4 * (d + 1 : ℝ)) := by positivity
  calc (3 * (thetaVal * qVal) ^ (d + 1) / (4 * (d + 1 : ℝ))) *
        ((1 / 4 : ℝ) * ∑ k ∈ range K, (qVal ^ (d + 1) / 4) ^ k)
      ≤ (3 * (thetaVal * qVal) ^ (d + 1) / (4 * (d + 1 : ℝ))) * (1 / (4 - qVal ^ (d + 1))) :=
        mul_le_mul_of_nonneg_left hstep hpre
    _ = 3 * (thetaVal * qVal) ^ (d + 1) / (4 * (d + 1 : ℝ) * (4 - qVal ^ (d + 1))) := by
        rw [div_mul_div_comm, mul_one]

/-! ### High-precision `Real.log` rational enclosures -/

public lemma log_two_bounds :
    693147180559945309 / 1000000000000000000 ≤ Real.log 2 ∧
    Real.log 2 ≤ 69314718055994531 / 100000000000000000 := by
  have h2 : (2 : ℝ) = (5 / 4) ^ 3 * (128 / 125) := by norm_num
  have hlog : Real.log 2 = 3 * Real.log (5 / 4) + Real.log (128 / 125) := by
    rw [h2, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]; norm_num
  rw [hlog]
  have h1lo := le_log_of_ge_one 10 (x := (5 / 4 : ℝ)) (by norm_num)
  have h1hi := log_le_of_ge_one 10 (x := (5 / 4 : ℝ)) (by norm_num)
  have h2lo := le_log_of_ge_one 5 (x := (128 / 125 : ℝ)) (by norm_num)
  have h2hi := log_le_of_ge_one 5 (x := (128 / 125 : ℝ)) (by norm_num)
  simp only [atanhSum, Finset.sum_range_succ, Finset.sum_range_zero] at h1lo h1hi h2lo h2hi
  norm_num at h1lo h1hi h2lo h2hi
  constructor <;> linarith

public lemma log_4z_ge : -54464768909898159 / 125000000000000000 ≤ Real.log (4 * zVal) := by
  have hz : 4 * zVal = (11 / 17 : ℝ) * (27489 / 27500) := by unfold zVal; norm_num
  rw [hz, Real.log_mul (by norm_num) (by norm_num)]
  have h1 := le_log_of_le_one 12 (x := (11 / 17 : ℝ)) (by norm_num) (by norm_num)
  have h2 := le_log_of_le_one 2 (x := (27489 / 27500 : ℝ)) (by norm_num) (by norm_num)
  simp only [atanhSum, Finset.sum_range_succ, Finset.sum_range_zero] at h1 h2
  norm_num at h1 h2
  linarith

public lemma log_lam_le : Real.log lamVal ≤ -1286361148744538471 / 1000000000000000000 := by
  have hlam : lamVal = (2 : ℝ) ^ (-2 : ℤ) * (21 / 19) * (13123028167 / 13125000000) := by
    unfold lamVal; norm_num
  have hlog : Real.log lamVal = -2 * Real.log 2 + Real.log (21 / 19) +
      Real.log (13123028167 / 13125000000) := by
    rw [hlam, Real.log_mul (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num), Real.log_zpow]
    norm_num
  rw [hlog]
  have h1 := log_le_of_ge_one 7 (x := (21 / 19 : ℝ)) (by norm_num)
  have h2 := log_le_of_le_one 2 (x := (13123028167 / 13125000000 : ℝ)) (by norm_num) (by norm_num)
  simp only [atanhSum, Finset.sum_range_succ, Finset.sum_range_zero] at h1 h2
  norm_num at h1 h2
  linarith [log_two_bounds.1]

/-- Helper for `-Real.log (1 - θ q^{k+1}) ≥ term_lo` via `2^m`-shifted atanh upper bound. -/
public lemma neg_log_sub_ge (k m : ℕ) (arg_hi term_lo : ℝ)
    (harg : 1 - thetaVal * qVal ^ (k + 1) ≤ arg_hi)
    (hpos : 0 < arg_hi)
    (hm_bound : term_lo ≤ (m : ℝ) * (693147180559945309 / 1000000000000000000) -
      if (2 : ℝ) ^ m * arg_hi ≥ 1 then
        (atanhSum 6 (((2 : ℝ) ^ m * arg_hi - 1) / ((2 : ℝ) ^ m * arg_hi + 1)) +
          2 * (((2 : ℝ) ^ m * arg_hi - 1) / ((2 : ℝ) ^ m * arg_hi + 1)) ^ 13 /
            (13 * (1 - (((2 : ℝ) ^ m * arg_hi - 1) / ((2 : ℝ) ^ m * arg_hi + 1)) ^ 2)))
      else
        -atanhSum 6 ((1 - (2 : ℝ) ^ m * arg_hi) / (1 + (2 : ℝ) ^ m * arg_hi))) :
    term_lo ≤ -Real.log (1 - thetaVal * qVal ^ (k + 1)) := by
  have hp := param_order
  have h1pos : 0 < 1 - thetaVal * qVal ^ (k + 1) := by
    have : qVal ^ (k + 1) ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    nlinarith
  have hle : Real.log (1 - thetaVal * qVal ^ (k + 1)) ≤ Real.log arg_hi :=
    Real.log_le_log h1pos harg
  have hshift : Real.log arg_hi = Real.log ((2 : ℝ) ^ m * arg_hi) - (m : ℝ) * Real.log 2 := by
    rw [Real.log_mul (by positivity) (ne_of_gt hpos), Real.log_pow]; ring
  have hlog2_m : (m : ℝ) * (693147180559945309 / 1000000000000000000) ≤ (m : ℝ) * Real.log 2 :=
    mul_le_mul_of_nonneg_left log_two_bounds.1 (Nat.cast_nonneg m)
  split_ifs at hm_bound with hge
  · have hu := log_le_of_ge_one 6 hge
    norm_num at hu
    linarith
  · have hlt : (2 : ℝ) ^ m * arg_hi < 1 := lt_of_not_ge hge
    have hu := log_le_of_le_one 6 (by positivity) (le_of_lt hlt)
    linarith

public lemma arg_hi_bound (k : ℕ) (arg_hi : ℝ)
    (h : 1 - (1917041617 / 2500000000 : ℝ) * (879737942673 / 1000000000000) ^ (k + 1) ≤ arg_hi) :
    1 - thetaVal * qVal ^ (k + 1) ≤ arg_hi := by
  have hq := pow_le_pow_left₀ (by norm_num) qVal_bounds.1 (k + 1)
  have ht := thetaVal_bounds.1
  have hprod : (1917041617 / 2500000000 : ℝ) * (879737942673 / 1000000000000) ^ (k + 1) ≤
      thetaVal * qVal ^ (k + 1) :=
    mul_le_mul ht hq (by positivity) (by linarith [param_order])
  linarith

public lemma deltaSeries_ge :
    (3 / 4 ^ 2 : ℝ) * (2245386027 / 2000000000) +
    (3 / 4 ^ 3 : ℝ) * (2250238911 / 2500000000) +
    (3 / 4 ^ 4 : ℝ) * (7383482617 / 10000000000) +
    (3 / 4 ^ 5 : ℝ) * (3074535369 / 5000000000) +
    (3 / 4 ^ 6 : ℝ) * (2588172373 / 5000000000) +
    (3 / 4 ^ 7 : ℝ) * (439244727 / 1000000000) +
    (3 / 4 ^ 8 : ℝ) * (750046149 / 2000000000) +
    (3 / 4 ^ 9 : ℝ) * (201091013 / 625000000) +
    (3 / 4 ^ 10 : ℝ) * (692782799 / 2500000000) +
    (3 / 4 ^ 11 : ℝ) * (2394305587 / 10000000000) +
    (3 / 4 ^ 12 : ℝ) * (1037073171 / 5000000000) +
    (3 / 4 ^ 13 : ℝ) * (900361711 / 5000000000) ≤ deltaSeries := by
  have hmain := deltaSeries_ge_log_sum 12
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hmain
  have h0 := neg_log_sub_ge 0 2 (101688219 / 312500000) (2245386027 / 2000000000)
    (arg_hi_bound 0 _ (by norm_num)) (by norm_num)
    (by simp only [atanhSum, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)
  have h1 := neg_log_sub_ge 1 1 (50816351 / 125000000) (2250238911 / 2500000000)
    (arg_hi_bound 1 _ (by norm_num)) (by norm_num)
    (by simp only [atanhSum, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)
  have h2 := neg_log_sub_ge 2 1 (238951317 / 500000000) (7383482617 / 10000000000)
    (arg_hi_bound 2 _ (by norm_num)) (by norm_num)
    (by simp only [atanhSum, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)
  have h3 := neg_log_sub_ge 3 1 (5406911373 / 10000000000) (3074535369 / 5000000000)
    (arg_hi_bound 3 _ (by norm_num)) (by norm_num)
    (by simp only [atanhSum, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)
  have h4 := neg_log_sub_ge 4 1 (5959285661 / 10000000000) (2588172373 / 5000000000)
    (arg_hi_bound 4 _ (by norm_num)) (by norm_num)
    (by simp only [atanhSum, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)
  have h5 := neg_log_sub_ge 5 1 (6445230281 / 10000000000) (439244727 / 1000000000)
    (arg_hi_bound 5 _ (by norm_num)) (by norm_num)
    (by simp only [atanhSum, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)
  have h6 := neg_log_sub_ge 6 1 (6872734201 / 10000000000) (750046149 / 2000000000)
    (arg_hi_bound 6 _ (by norm_num)) (by norm_num)
    (by simp only [atanhSum, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)
  have h7 := neg_log_sub_ge 7 0 (7248825619 / 10000000000) (201091013 / 625000000)
    (arg_hi_bound 7 _ (by norm_num)) (by norm_num)
    (by simp only [atanhSum, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)
  have h8 := neg_log_sub_ge 8 0 (7579687511 / 10000000000) (692782799 / 2500000000)
    (arg_hi_bound 8 _ (by norm_num)) (by norm_num)
    (by simp only [atanhSum, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)
  have h9 := neg_log_sub_ge 9 0 (787075927 / 1000000000) (2394305587 / 10000000000)
    (arg_hi_bound 9 _ (by norm_num)) (by norm_num)
    (by simp only [atanhSum, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)
  have h10 := neg_log_sub_ge 10 0 (8126826141 / 10000000000) (1037073171 / 5000000000)
    (arg_hi_bound 10 _ (by norm_num)) (by norm_num)
    (by simp only [atanhSum, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)
  have h11 := neg_log_sub_ge 11 0 (8352097883 / 10000000000) (900361711 / 5000000000)
    (arg_hi_bound 11 _ (by norm_num)) (by norm_num)
    (by simp only [atanhSum, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)
  linarith

public lemma log_t0_ge : -24340197 / 10000000000 ≤ Real.log (3 * MtotVal / (4 * M0Val)) := by
  have ⟨hMt1, _⟩ := MtotVal_bounds
  have ⟨_, hM02⟩ := M0Val_bounds
  have hle : (4987844701 / 5000000000 : ℝ) ≤ 3 * MtotVal / (4 * M0Val) := by
    rw [le_div_iff₀ (by linarith [param_order])]
    nlinarith
  have h1 := Real.log_le_log (by norm_num) hle
  have h2 := le_log_of_le_one 2 (x := (4987844701 / 5000000000 : ℝ)) (by norm_num) (by norm_num)
  simp only [atanhSum, Finset.sum_range_succ, Finset.sum_range_zero] at h2
  norm_num at h2
  linarith

public lemma log_t1_ge : -45446853 / 31250000 ≤ Real.log (3 * (1 - qVal) * MtotVal / 4) := by
  have ⟨_, hq2⟩ := qVal_bounds
  have ⟨hMt1, _⟩ := MtotVal_bounds
  have hle : (1167819829 / 5000000000 : ℝ) ≤ 3 * (1 - qVal) * MtotVal / 4 := by nlinarith
  have h1 := Real.log_le_log (by norm_num) hle
  have h4 : (1167819829 / 5000000000 : ℝ) = (2 : ℝ) ^ (-2 : ℤ) * (1167819829 / 1250000000) := by
    norm_num
  have hlog : Real.log (1167819829 / 5000000000 : ℝ) =
      -2 * Real.log 2 + Real.log (1167819829 / 1250000000) := by
    rw [h4, Real.log_mul (by norm_num) (by norm_num), Real.log_zpow]; norm_num
  have h2 := le_log_of_le_one 4 (x := (1167819829 / 1250000000 : ℝ)) (by norm_num) (by norm_num)
  simp only [atanhSum, Finset.sum_range_succ, Finset.sum_range_zero] at h2
  norm_num at h2
  linarith [log_two_bounds.2]

public lemma log_4r_le : Real.log (4 * rVal) ≤ -307586943 / 1000000000 := by
  have ⟨_, hr2⟩ := rVal_bounds
  have hle : 4 * rVal ≤ 183804735657 / 250000000000 := by linarith
  have h1 := Real.log_le_log (by linarith [param_order]) hle
  have hsplit : (183804735657 / 250000000000 : ℝ) =
      (3 / 4) * (183804735657 / 187500000000) := by norm_num
  have hlog : Real.log (183804735657 / 250000000000 : ℝ) =
      Real.log (3 / 4) + Real.log (183804735657 / 187500000000) := by
    rw [hsplit, Real.log_mul (by norm_num) (by norm_num)]
  have h2 := log_le_of_le_one 8 (x := (3 / 4 : ℝ)) (by norm_num) (by norm_num)
  have h3 := log_le_of_le_one 3 (x := (183804735657 / 187500000000 : ℝ))
    (by norm_num) (by norm_num)
  simp only [atanhSum, Finset.sum_range_succ, Finset.sum_range_zero] at h2 h3
  norm_num at h2 h3
  linarith

/-- Certified lower bound `DeltaVal ≥ 1521959 / 2000000000 > 0`. -/
public theorem DeltaVal_ge : 1521959 / 2000000000 ≤ DeltaVal := by
  unfold DeltaVal
  linarith [log_t0_ge, log_t1_ge, log_4r_le, deltaSeries_ge]

/-- **Master Theorem (`C_31b_ub_v2`):**
    Certifies the exact upper bound `< 677442958670554 / 10^15 = 0.677442958670554`. -/
public theorem c31b_ub_v2_master_theorem :
    (2 * Real.log (4 * zVal) + (3 / (4 : ℝ) ^ 13) * DeltaVal) / Real.log lamVal <
      677442958670554 / 10 ^ 15 := by
  have hlam : Real.log lamVal < 0 := by linarith [log_lam_le]
  rw [div_lt_iff_of_neg hlam]
  have hnum : (677442958670554 / 10 ^ 15 : ℝ) * Real.log lamVal ≤
      (677442958670554 / 10 ^ 15 : ℝ) * (-1286361148744538471 / 1000000000000000000) :=
    mul_le_mul_of_nonneg_left log_lam_le (by norm_num)
  have h4z := log_4z_ge
  have hD := DeltaVal_ge
  linarith

/-- Strict improvement over live `[Tir2026-31b-v2]` (`0.677442958690899`)
    and `[NW2026-31b]` (`0.677442958697`). -/
public theorem c31b_ub_v2_beats_live :
    (2 * Real.log (4 * zVal) + (3 / (4 : ℝ) ^ 13) * DeltaVal) / Real.log lamVal <
      677442958690899 / 10 ^ 15 ∧
    (677442958670554 / 10 ^ 15 : ℝ) < 677442958690899 / 10 ^ 15 ∧
    (677442958690899 / 10 ^ 15 : ℝ) < 677442958697 / 10 ^ 12 := by
  exact ⟨lt_trans c31b_ub_v2_master_theorem (by norm_num), by norm_num, by norm_num⟩

end


end PalomarBase.C_31b_ub_v2
