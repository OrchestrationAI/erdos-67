module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Data.Nat.GCD.BigOperators
public import Mathlib.Data.Nat.Nth
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.NumberTheory.Bertrand
public import Mathlib.NumberTheory.SumPrimeReciprocals
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/- Erdos67.Foundations -/
section
/-!
# Erdős Problem 67 · Foundations and intermediate reductions
C. M. Hong. See Discrepancy.lean and Complete.lean for the final theorems.
The conditional reductions below are intermediate implications.
-/
open Finset Filter Topology
noncomputable section
namespace E67
set_option maxHeartbeats 1000000

/-! ## Rational frequencies and the discrepancy implication -/
open Real
def root (q : ℕ) := Complex.exp (2 * (π : ℂ) * Complex.I / q)
def energy (q h : ℕ) := ‖∑ j ∈ range h, (root q)^j‖^2
lemma root_bound {q : ℕ} (hq : 1 < q) : ‖root q - 1‖ ≤ 2*π/q := by
  have h := Real.norm_exp_I_mul_ofReal_sub_one_le (x:=2*π/q)
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)] at h
  unfold root
  convert h using 4
  push_cast
  ring

theorem period {q H : ℕ} (hq : 1 < q) (h : q ∣ H) :
    (∑ j ∈ range H, energy q j) * ‖root q - 1‖^2 = 2 * H := by
  have hp : IsPrimitiveRoot (root q) q := Complex.isPrimitiveRoot_exp _ (by omega)
  have hz : root q ^ H = 1 := by
    obtain ⟨d,rfl⟩ := h
    rw [pow_mul,hp.pow_eq_one,one_pow]
  have ht : ∑ j ∈ range H, (root q ^ j).re = 0 := by
    rw [← Complex.re_sum,geom_sum_eq (hp.ne_one hq),hz]
    simp
  rw [sum_mul]
  calc
    _ = ∑ j ∈ range H, (2 - 2 * (root q ^ j).re) := by
      apply sum_congr rfl
      intro j _
      unfold energy
      rw [←mul_pow,←norm_mul,geom_sum_mul,Complex.sq_norm,Complex.normSq_sub,
          Complex.normSq_eq_norm_sq,norm_pow,hp.norm'_eq_one (by omega)]
      simp
      ring
    _ = _ := by rw [sum_sub_distrib,←mul_sum,ht]; simp; ring

lemma period_lower {q H : ℕ} (hq : 1 < q) (h : q ∣ H) :
    (H:ℝ)*q^2/(2*π^2) ≤ ∑ j ∈ range H, energy q j := by
  have hh : 0 ≤ ∑ j ∈ range H, energy q j := sum_nonneg fun i _ => sq_nonneg _
  have hp : 0 < (q:ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hx := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (root_bound hq) 2) hh
  rw [period hq h] at hx
  field_simp at hx ⊢
  nlinarith

/-- Only the mass at 1/q from each rational level is needed here. -/
structure Spectrum (V : ℕ → ℝ) where
  w : ℕ → ℝ
  alpha : ℝ
  nonneg : ∀ q, 0 ≤ w q
  total : HasSum (fun i => w (i+1)) (1-alpha)
  uniform : ∀ h : ℕ, alpha*h ≤ V h
  zero : ∀ h : ℕ, w 1 * (h:ℝ)^2 ≤ V h
  powers : ∀ q : ℕ, 1 < q → ∀ i : ℕ, (q:ℝ) * w q ≤ (↑(q^(i+1)) : ℝ) * w (q^(i+1))
  atoms : ∀ (h : ℕ) (s : Finset ℕ), (∀ q ∈ s, 1 < q) →
    (∑ q ∈ s, w q / q.totient * energy q h) ≤ V h

lemma level {V : ℕ → ℝ} (s : Spectrum V) {q H : ℕ} (hq : 1 < q) (hd : q ∣ H) :
    H * ((q:ℝ) * s.w q / (2*π^2)) ≤ ∑ j ∈ range H, s.w q / q.totient * energy q j := by
  rw [←mul_sum]
  have hp : 0 < (q:ℝ) := by exact_mod_cast (by omega : 0 < q)
  have ht : 0 < (q.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by omega)
  have hle : (q.totient:ℝ) ≤ q := by exact_mod_cast Nat.totient_le q
  calc
    _ = s.w q / q * ((H:ℝ)*q^2/(2*π^2)) := by field_simp
    _ ≤ _ := mul_le_mul (div_le_div_of_nonneg_left (s.nonneg q) ht hle) (period_lower hq hd)
      (by positivity) (div_nonneg (s.nonneg q) ht.le)

theorem spectrum_growth {V : ℕ → ℝ} (s : Spectrum V) (C : ℝ) : ∃ h, C < V h := by
  by_contra! cap
  have grows (a : ℝ) (ha : 0 < a) (hc : ∀ n : ℕ, a*n ≤ C) : False := by
    obtain ⟨n,hn⟩ := exists_nat_gt (C/a)
    rw [div_lt_iff₀ ha] at hn
    nlinarith [hc n]
  have hu : s.alpha ≤ 0 := le_of_not_gt fun h => grows _ h fun n => (s.uniform n).trans (cap n)
  have hz : s.w 1 = 0 := by
    apply le_antisymm _ (s.nonneg 1)
    apply le_of_not_gt
    intro h
    apply grows _ h
    intro n
    refine le_trans ?_ ((s.zero n).trans (cap n))
    apply mul_le_mul_of_nonneg_left _ h.le
    exact_mod_cast (show n ≤ n^2 by cases n <;> nlinarith)
  obtain ⟨q,hq,hp⟩ : ∃ q : ℕ, 1 < q ∧ 0 < s.w q := by
    by_contra! no
    have hh : (fun i => s.w (i+1)) = (fun _ : ℕ => (0:ℝ)) := by
      funext i
      cases i with
      | zero => exact hz
      | succ i => exact le_antisymm (no _ (by omega)) (s.nonneg _)
    have h := s.total
    rw [hh] at h
    linarith [h.unique hasSum_zero]
  have qpos : 0 < q := by omega
  let a := (q:ℝ)*s.w q / (2*π^2)
  apply grows a (by unfold a; positivity)
  intro n
  let H := q^n
  let f := fun i : ℕ => q^(i+1)
  have hf : StrictMono f := fun _ _ hij => pow_lt_pow_right₀ hq (Nat.succ_lt_succ hij)
  have hg : ∀ i, 1 < f i := fun i => one_lt_pow₀ hq (by omega)
  have ht (j : ℕ) : (∑ i ∈ range n, s.w (f i) / (f i).totient * energy (f i) j) ≤ C := by
    have h := s.atoms j ((range n).image f) (by
      intro r hr; obtain ⟨i,_,rfl⟩ := mem_image.mp hr; exact hg i)
    rw [sum_image hf.injective.injOn] at h
    exact h.trans (cap j)
  have hH : 0 < (H : ℝ) := by unfold H; positivity
  apply le_of_mul_le_mul_left _ hH
  calc
    _ = ∑ _i ∈ range n, (H:ℝ)*a := by simp; ring
    _ ≤ ∑ i ∈ range n, ∑ j ∈ range H, s.w (f i) / (f i).totient * energy (f i) j := by
      apply sum_le_sum
      intro i hi
      apply le_trans _ (level s (hg i) (show f i ∣ H from pow_dvd_pow _ (mem_range.mp hi)))
      exact mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (s.powers q hq i) (by positivity)) hH.le
    _ ≤ _ := by
      rw [sum_comm]
      simpa using sum_le_sum (s:=range H) (fun j _ => ht j)


section Prefixes
variable {E : Type*} [NormedAddCommGroup E]
def pref (u : ℕ → E) (d m : ℕ) := ∑ i ∈ range m, u ((i+1)*d)
def block (u : ℕ → E) (d a h : ℕ) := ∑ i ∈ range h, u ((a+i+1)*d)
theorem block_sub (u : ℕ → E) (d a h : ℕ) :
    block u d a h = pref u d (a+h) - pref u d a := by
  simp [pref,block,sum_range_add]


end Prefixes

/-! ## Sampling and simultaneous compactness -/
/-- The paper's sample with M = m+1. The first coordinate records exponents,
the second is the starting point minus one. -/
abbrev Box (m : ℕ) := (Fin (m+1) → Fin (m+1)) × Fin (m+1)
def step (p : ℕ → ℕ) (m : ℕ) (x : Box m) : ℕ :=
  ∏ j : Fin (m+1), (p j) ^ (x.1 j).val
def wt (m : ℕ) (x : Box m) : ℝ := 1/((x.2.val:ℝ)+1)
def mass (m : ℕ) (x : Box m) := wt m x / ∑ y, wt m y
lemma mass_nonneg (m : ℕ) (x : Box m) : 0 ≤ mass m x := by
  unfold mass wt
  positivity
lemma mass_sum (m : ℕ) : ∑ x, mass m x = 1 := by
  have h : 0 < ∑ x, wt m x := sum_pos (fun i _ => by unfold wt; positivity) univ_nonempty
  unfold mass
  rw [←sum_div,div_self h.ne']
lemma step_pos {p : ℕ → ℕ} (hp : ∀ i, (p i).Prime) (m : ℕ) (x : Box m) :
    0 < step p m x := prod_pos fun i _ => pow_pos (hp i).pos _

variable {E : Type*} [NormedAddCommGroup E]
def sampled (p : ℕ → ℕ) (u : ℕ → E) (m h : ℕ) :=
  ∑ x : Box m, mass m x * ‖block u (step p m x) x.2 h‖^2

lemma cap_sample {p : ℕ → ℕ} (hp : ∀ i, (p i).Prime) {u : ℕ → E} (m h : ℕ)
    {C : ℝ} (hc : ∀ d a, 0 < d → ‖block u d a h‖ ≤ C) : sampled p u m h ≤ C^2 := by
  calc
    _ ≤ ∑ x : Box m, mass m x * C^2 :=
      sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (hc _ _ (step_pos hp m x)) 2) (mass_nonneg _ _)
    _ = _ := by rw [←sum_mul,mass_sum,one_mul]

theorem compactness {p : ℕ → ℕ} (hp : ∀ i, (p i).Prime) {u : ℕ → E}
    (hu : ∀ n, 0 < n → ‖u n‖ = 1) :
    ∃ (V : ℕ → ℝ) (φ : ℕ → ℕ), StrictMono φ ∧
      ∀ h, Tendsto (fun i => sampled p u (φ i) h) atTop (𝓝 (V h)) := by
  have hs : IsCompact {v : ℕ → ℝ | ∀ h : ℕ, v h ∈ Set.Icc 0 ((h:ℝ)^2)} :=
    isCompact_pi_infinite fun _ => isCompact_Icc
  have hmem : ∀ m, sampled p u m ∈ {v : ℕ → ℝ | ∀ h : ℕ, v h ∈ Set.Icc 0 ((h:ℝ)^2)} := by
    intro m h
    constructor
    · exact sum_nonneg fun x _ => mul_nonneg (mass_nonneg m x) (sq_nonneg _)
    · apply cap_sample hp
      intro d a hd
      unfold block
      apply (norm_sum_le _ _).trans
      simpa using sum_le_sum (s:=range h) (fun j _ =>
        (hu ((a+j+1)*d) (by positivity)).le)
  obtain ⟨V,_,φ,hφ,hlim⟩ := hs.tendsto_subseq hmem
  exact ⟨V,φ,hφ,tendsto_pi_nhds.mp hlim⟩

/-- Conditional on existence of the indicated spectral data for a common
subsequential limit. This is NOT an unconditional proof of problem 67. -/
theorem reduction {p : ℕ → ℕ} (hp : ∀ i, (p i).Prime) {u : ℕ → E}
    (hu : ∀ n, 0 < n → ‖u n‖ = 1)
    (structure_theorem : ∀ (V : ℕ → ℝ) (φ : ℕ → ℕ), StrictMono φ →
      (∀ h, Tendsto (fun i => sampled p u (φ i) h) atTop (𝓝 (V h))) → Nonempty (Spectrum V))
    (C : ℝ) (hc : 0 ≤ C) :
    ∃ d m : ℕ, 1 ≤ d ∧ 1 ≤ m ∧ C < ‖∑ i ∈ range m, u ((i+1)*d)‖ := by
  obtain ⟨V,φ,hφ,lim⟩ := compactness hp hu
  obtain ⟨sp⟩ := structure_theorem V φ hφ lim
  obtain ⟨h,hh⟩ := spectrum_growth sp ((C+C)^2)
  by_contra! cap
  have hpr (d m : ℕ) (hd : 0 < d) : ‖pref u d m‖ ≤ C := by
    cases m with
    | zero => simpa [pref] using hc
    | succ m => exact cap _ _ hd (by omega)
  apply (not_le.mpr hh)
  apply le_of_tendsto (lim h)
  apply Eventually.of_forall
  intro M
  apply cap_sample hp
  intro d a hd
  rw [block_sub]
  exact (norm_sub_le _ _).trans (add_le_add (hpr _ _ hd) (hpr _ _ hd))


/-- The remaining spectral obligation specializes to exactly the prime
enumeration and the sampling law of the paper. -/
def SpectralClaim (u : ℕ → E) : Prop :=
  ∀ (V : ℕ → ℝ) (φ : ℕ → ℕ), StrictMono φ →
    (∀ h, Tendsto (fun i => sampled (Nat.nth Nat.Prime) u (φ i) h) atTop (𝓝 (V h))) →
      Nonempty (Spectrum V)

theorem conditional_discrepancy {u : ℕ → E} (hu : ∀ n, 0 < n → ‖u n‖ = 1)
    (required : SpectralClaim u) (C : ℝ) (hc : 0 ≤ C) :
    ∃ d m : ℕ, 1 ≤ d ∧ 1 ≤ m ∧ C < ‖∑ i ∈ range m, u ((i+1)*d)‖ :=
  reduction (p:=Nat.nth Nat.Prime) (Nat.nth_mem_of_infinite Nat.infinite_setOf_prime)
    hu required C hc

/-! ## Finite information bound -/
open Real

/-- Scalar estimate behind the Hellinger version of the information bound. -/
lemma hellinger {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : 0 < x → 0 < y) :
    (√x - √y)^2 ≤ x*(log x-log y) - x + y := by
  rcases hx.eq_or_lt with h|h
  · subst x; simp [Real.sq_sqrt hy]
  have h1 := Real.sqrt_pos.2 h
  have h2 := Real.sqrt_pos.2 (hs h)
  have hl := Real.log_le_sub_one_of_pos (div_pos h2 h1)
  rw [Real.log_div h2.ne' h1.ne',Real.log_sqrt hy,Real.log_sqrt hx] at hl
  have ha := mul_le_mul_of_nonneg_left hl hx
  have he : x*(√y/√x) = √x*√y := by
    rw [←mul_div_assoc,div_eq_iff h1.ne']
    linear_combination -√y * Real.sq_sqrt hx
  rw [mul_sub,mul_sub,he] at ha
  linarith [sq_sqrt hx,sq_sqrt hy,
    show (√x - √y)^2 = (√x)^2 + (√y)^2 - 2*√x*√y by ring]

theorem finite_information {ι : Type*} (s : Finset ι) (P Q F : ι → ℝ) {B : ℝ}
    (hp : ∀ i ∈ s, 0 ≤ P i) (hq : ∀ i ∈ s, 0 ≤ Q i)
    (supp : ∀ i ∈ s, 0 < P i → 0 < Q i)
    (p : ∑ i ∈ s, P i = 1) (q : ∑ i ∈ s, Q i = 1)
    (hf : ∀ i ∈ s, |F i| ≤ B^2) :
    (∑ i ∈ s, P i * F i - ∑ i ∈ s, Q i * F i)^2 ≤
      4*B^4*(∑ i ∈ s, P i * (log (P i)-log (Q i))) := by
  let f := fun i => (√(P i)+√(Q i))*F i
  let g := fun i => √(P i)-√(Q i)
  have h1 : ∑ i ∈ s, f i ^ 2 ≤ 4*B^4 := by
    calc
      _ ≤ ∑ i ∈ s, (P i + Q i)*(2*B^4) := by
        apply sum_le_sum
        intro i hi
        have hc : (√(P i)+√(Q i))^2 ≤ 2*(P i+Q i) := by
          nlinarith [sq_nonneg (√(P i)-√(Q i)),sq_sqrt (hp i hi),sq_sqrt (hq i hi)]
        have hd := pow_le_pow_left₀ (abs_nonneg _) (hf i hi) 2
        rw [sq_abs] at hd
        unfold f
        rw [mul_pow]
        convert mul_le_mul hc hd (sq_nonneg _) (by linarith [hp i hi,hq i hi]) using 1
        ring
      _ = _ := by rw [←sum_mul,sum_add_distrib,p,q]; ring
  have h2 : ∑ i ∈ s, g i ^ 2 ≤ ∑ i ∈ s, P i*(log (P i)-log (Q i)) := by
    have h := sum_le_sum (s:=s) fun i hi => hellinger (hp i hi) (hq i hi) (supp i hi)
    rw [sum_add_distrib,sum_sub_distrib,p,q,sub_add_cancel] at h
    exact h
  have h3 : ∑ i ∈ s, P i * F i - ∑ i ∈ s, Q i * F i = ∑ i ∈ s, f i*g i := by
    rw [←sum_sub_distrib]
    apply sum_congr rfl
    intro i hi
    unfold f g
    linear_combination - F i * sq_sqrt (hp i hi) + F i * sq_sqrt (hq i hi)
  rw [h3]
  exact (sum_mul_sq_le_sq_mul_sq s f g).trans
    (mul_le_mul h1 h2 (sum_nonneg fun _ _ => sq_nonneg _) (by positivity))

/-- An old word/residue state and a newly revealed uniform residue. -/
structure PairLaw (p : ℕ) (B : ℝ) where
  rows : ℕ
  P : Fin rows × Fin p → ℝ
  F : Fin rows × Fin p → ℝ
  nn : ∀ i, 0 ≤ P i
  prob : ∑ i, P i = 1
  bounded : ∀ i, |F i| ≤ B^2

namespace PairLaw
variable {p : ℕ} {B : ℝ} (L : PairLaw p B)
def avg (i : Fin L.rows) : ℝ := (∑ j : Fin p, L.P (i,j)) / p
def Q (x : Fin L.rows × Fin p) := L.avg x.1
def gap := (∑ x, L.P x * L.F x) - ∑ x, L.Q x * L.F x
def drop := (∑ x, L.P x * log (L.P x)) - ∑ x, L.Q x * log (L.Q x)
lemma avg_mass (hp : 0 < p) (i : Fin L.rows) :
    ∑ j : Fin p, L.Q (i,j) = ∑ j : Fin p, L.P (i,j) := by
  have h : (p:ℝ) ≠ 0 := by positivity
  simp [Q,avg,mul_div_cancel₀ _ h]
lemma information (hp : 0 < p) : L.gap ^ 2 ≤ 4*B^4 * L.drop := by
  have hn (x) : 0 ≤ L.Q x :=
    div_nonneg (sum_nonneg fun _ _ => L.nn _) (by positivity)
  have hs (x : Fin L.rows × Fin p) (h : 0 < L.P x) : 0 < L.Q x := by
    apply div_pos _ (by positivity)
    exact h.trans_le (single_le_sum (f:=fun j => L.P (x.1,j)) (fun _ _ => L.nn _) (mem_univ x.2))
  have hq : ∑ x, L.Q x = 1 := by
    rw [← L.prob,Fintype.sum_prod_type,Fintype.sum_prod_type]
    exact sum_congr rfl fun i _ => L.avg_mass hp i
  have hx : ∑ x, L.P x * log (L.Q x) = ∑ x, L.Q x * log (L.Q x) := by
    rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
    apply sum_congr rfl
    intro i _
    change ∑ j, L.P (i,j)*log (L.avg i) = ∑ j, L.Q (i,j)*log (L.avg i)
    rw [←sum_mul,←sum_mul,L.avg_mass hp]
  have h := finite_information univ L.P L.Q L.F (fun i _ => L.nn i)
    (fun i _ => hn i) (fun i _ => hs i) L.prob hq (fun i _ => L.bounded i)
  simp only [mul_sub,sum_sub_distrib,hx] at h
  unfold gap drop
  linarith
end PairLaw

/-! ## Dyadic summation -/
open Real
def band (k : ℕ) := (Ico (2^k) (2^(k+1))).filter Nat.Prime

/-- Finite probability tables for a fixed lag. This intermediate interface
is constructed from Reveals below. -/
structure Tables (a : ℕ → ℝ) (h : ℕ) where
  B : ℝ
  perSite : ℕ → ℝ
  pos : ∀ k, 0 ≤ perSite k
  table : ∀ k p : ℕ, p ∈ band k → PairLaw p B
  moment : ∀ k p (hp : p ∈ band k), (table k p hp).gap = a h - a (p*h)
  cost : ℕ → ℕ → ℝ
  eq_cost : ∀ k p (hp : p ∈ band k), cost k p = (table k p hp).drop
  budget : ∀ k, ∑ p ∈ band k, cost k p ≤
    ((h:ℝ)+1) * (2:ℝ)^(k+1) * (perSite k - perSite (k+1))

def errorTerm (a : ℕ → ℝ) (h p : ℕ) : ℝ :=
  if p.Prime then (a h - a (p*h))^2 / p else 0

lemma band_bound {a : ℕ → ℝ} {h : ℕ} (t : Tables a h) (k : ℕ) :
    ∑ p ∈ Ico (2^k) (2^(k+1)), errorTerm a h p ≤
      8*t.B^4*(h+1)*(t.perSite k - t.perSite (k+1)) := by
  unfold errorTerm
  rw [←sum_filter]
  change ∑ p ∈ band k, (a h - a (p*h))^2 / p ≤ _
  calc
    _ ≤ ∑ p ∈ band k, 4*t.B^4/(2:ℝ)^k*t.cost k p := by
      apply sum_le_sum
      intro p hp
      obtain ⟨hi,hpr⟩ := mem_filter.mp hp
      have hl : (2:ℝ)^k ≤ p := by exact_mod_cast (mem_Ico.mp hi).1
      calc
        _ ≤ (a h - a (p*h))^2 / (2:ℝ)^k :=
          div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hl
        _ ≤ _ := by
          rw [←t.moment k p hp,t.eq_cost k p hp,div_mul_eq_mul_div]
          exact div_le_div_of_nonneg_right ((t.table k p hp).information hpr.pos) (by positivity)
    _ ≤ _ := by
      rw [←mul_sum]
      apply le_trans (mul_le_mul_of_nonneg_left (t.budget k) (by positivity :
        0 ≤ 4*t.B^4/(2:ℝ)^k))
      rw [pow_succ]
      field_simp
      exact le_of_eq (by ring)

lemma entropy_sum {a : ℕ → ℝ} {h : ℕ} (t : Tables a h) :
    Summable (errorTerm a h) ∧ ∑' p, errorTerm a h p ≤ 8*t.B^4*(h+1)*t.perSite 0 := by
  let C := 8*t.B^4*((h:ℝ)+1)
  have he (p : ℕ) : 0 ≤ errorTerm a h p := by
    unfold errorTerm; split <;> positivity
  have aux (k : ℕ) :
      ∑ p ∈ range (2^k), errorTerm a h p ≤ C*(t.perSite 0-t.perSite k) := by
    induction k with
    | zero => simp [errorTerm]
    | succ k ih =>
      rw [←sum_range_add_sum_Ico _ (pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ))
        (Nat.le_succ k))]
      exact (add_le_add ih (band_bound t k)).trans (le_of_eq (by unfold C; ring))
  have hu (k : ℕ) : ∑ p ∈ range k, errorTerm a h p ≤ C*t.perSite 0 := by
    apply le_trans (sum_le_sum_of_subset_of_nonneg
      (range_mono (Nat.lt_two_pow_self (n:=k)).le) (fun p _ _ => he p))
    exact (aux k).trans (mul_le_mul_of_nonneg_left (sub_le_self _ (t.pos k)) (by unfold C; positivity))
  have sm := summable_of_sum_range_le he hu
  exact ⟨sm,le_of_tendsto sm.hasSum.tendsto_sum_nat (Eventually.of_forall hu)⟩

open Classical in
theorem exceptional {a c : ℕ → ℝ} {h : ℕ} (t : Tables a h) {ε : ℝ} (he : 0 < ε)
    (ha : ∀ i, |c i-a i| ≤ ε/4) :
    Summable (fun p : ℕ => if p.Prime ∧ ε < |c (p*h)-c h| then (1:ℝ)/p else 0) := by
  apply Summable.of_nonneg_of_le _ _ ((entropy_sum t).1.mul_left (4/ε^2))
  · intro p; split <;> positivity
  intro p
  unfold errorTerm
  split
  · rename_i hx
    rw [if_pos hx.1]
    have h1 := abs_le.mp (ha (p*h))
    have h2 := abs_le.mp (ha h)
    have hg : ε/2 ≤ |a h-a (p*h)| := by
      rcases lt_abs.mp hx.2 with hi|hi
      · exact le_trans (by linarith : ε/2 ≤ -(a h-a (p*h))) (neg_le_abs _)
      · exact le_trans (by linarith : ε/2 ≤ a h-a (p*h)) (le_abs_self _)
    have hs := pow_le_pow_left₀ (by linarith : 0 ≤ ε/2) hg 2
    rw [sq_abs] at hs
    have hp : (0:ℝ) < p := by exact_mod_cast hx.1.pos
    field_simp
    nlinarith
  · split <;> positivity

/-! ## Simultaneous good primes -/
open Classical
def GoodErrors (c : ℕ → ℝ) : Prop :=
  ∀ (h : ℕ), 0 < h → ∀ ε : ℝ, 0 < ε →
    Summable (fun p : ℕ => if p.Prime ∧ ε < |c (p*h)-c h| then (1:ℝ)/p else 0)

theorem good_of_tables (c : ℕ → ℝ)
    (ht : ∀ h : ℕ, 0 < h → ∀ δ : ℝ, 0 < δ →
      ∃ a : ℕ → ℝ, Nonempty (Tables a h) ∧ ∀ n, |c n - a n| ≤ δ) :
    GoodErrors c := by
  intro h hh ε he
  obtain ⟨a,⟨t⟩,ha⟩ := ht h hh (ε/4) (by positivity)
  exact exceptional t he ha

/-- Any set of primes with divergent reciprocal mass contains arbitrarily
large primes simultaneously controlling any prescribed initial segment. -/
theorem simultaneous {c : ℕ → ℝ} (hc : GoodErrors c)
    (A : ℕ → Prop) (ha : ¬Summable (fun p : ℕ =>
      if p.Prime ∧ A p then (1:ℝ)/p else 0)) (N m : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ p : ℕ, p.Prime ∧ A p ∧ N ≤ p ∧ ∀ h ≤ m, |c (p*h)-c h| ≤ ε := by
  let err := fun (h p : ℕ) =>
    if p.Prime ∧ ε < |c (p*(h+1))-c (h+1)| then (1:ℝ)/p else 0
  have asum (l : ℕ) : Summable (fun p => ∑ i ∈ range l, err i p) := by
    induction l with
    | zero => simp
    | succ l ih =>
      simp only [sum_range_succ]
      exact ih.add (hc (l+1) (by omega) ε he)
  let small := fun p : ℕ => if p < N then (1:ℝ)/p else 0
  have ss : Summable small :=
    summable_of_ne_finset_zero (s:=range N) (fun p hp => if_neg (by simpa using hp))
  have hn (p i : ℕ) : 0 ≤ err i p := by unfold err; split <;> positivity
  by_contra no
  apply ha
  apply Summable.of_nonneg_of_le _ _ (ss.add (asum m))
  · intro p; split <;> positivity
  intro p
  change _ ≤ small p + ∑ i ∈ range m, err i p
  have hs : 0 ≤ small p := by unfold small; split <;> positivity
  have hm : 0 ≤ ∑ i ∈ range m, err i p := sum_nonneg fun i _ => hn p i
  split
  · rename_i hh
    by_cases hp : p < N
    · unfold small; rw [if_pos hp]; exact le_add_of_nonneg_right hm
    have hn' : ¬∀ h ≤ m, |c (p*h)-c h| ≤ ε := fun h => no ⟨p,hh.1,hh.2,le_of_not_gt hp,h⟩
    push Not at hn'
    obtain ⟨h,hl,hg⟩ := hn'
    cases h with
    | zero => simp at hg; linarith
    | succ i =>
      have hh' := single_le_sum (f:=fun r => err r p) (fun i _ => hn p i)
        (mem_range.mpr (show i < m by omega))
      apply le_trans _ (le_add_of_nonneg_left hs)
      simpa only [err, if_pos (And.intro hh.1 hg)] using hh'
  · exact add_nonneg hs hm

/-! ## Conditional entropy of the two halves and telescoping -/
open Real
namespace PairLaw
variable {p : ℕ} {B : ℝ} (L : PairLaw p B)
def row (i : Fin L.rows) := ∑ j, L.P (i,j)
lemma gap_from_columns (hp : 0 < p) (x y : ℝ)
    (hx : ∀ j, ∑ i, L.P (i,j) * L.F (i,j) = x/p)
    (hy : ∀ j, ∑ i, L.row i * L.F (i,j) = y) :
    L.gap = x - y := by
  have hp' : (p:ℝ) ≠ 0 := by positivity
  have hq (j) : ∑ i, L.Q (i,j)*L.F (i,j) = y/p := by
    change ∑ i, L.row i / p * L.F (i,j) = _
    simp only [div_mul_eq_mul_div, ←sum_div, hy]
  unfold gap
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type,sum_comm,sum_comm (f:=fun i j => L.Q (i,j)*L.F (i,j))]
  simp [hx,hq,mul_div_cancel₀ _ hp']

lemma drop_identity (hp : 0 < p) :
    L.drop = (∑ x, L.P x * log (L.P x)) -
      (∑ i, L.row i * log (L.row i)) + log p := by
  have h1 : ∑ i, L.row i = 1 := by
    simpa only [row,Fintype.sum_prod_type] using L.prob
  have h2 (i) : ∑ j : Fin p, L.Q (i,j)*log (L.Q (i,j)) =
      L.row i * log (L.row i) - L.row i * log p := by
    change ∑ j : Fin p, L.Q (i,j)*log (L.avg i) = _
    rw [←sum_mul,L.avg_mass hp]
    change L.row i * log (L.row i / p) = _
    by_cases hn : L.row i = 0
    · simp [hn]
    rw [log_div hn (by positivity),mul_sub]
  unfold drop
  rw [Fintype.sum_prod_type (f:=fun x => L.Q x*log (L.Q x))]
  simp only [h2,sum_sub_distrib,←sum_mul,h1,one_mul,sub_sub_eq_add_sub]
  ring
end PairLaw


/-- A finite probability law of the two halves, conditional on one value of
the earlier residues. -/
structure Halves where
  n : ℕ
  J : Fin n × Fin n → ℝ
  nn : ∀ ij, 0 ≤ J ij
  prob : ∑ ij, J ij = 1

namespace Halves
variable (D : Halves)
def left (i : Fin D.n) := ∑ j, D.J (i,j)
def right (j : Fin D.n) := ∑ i, D.J (i,j)
def total := - ∑ x, D.J x * log (D.J x)
def first := - ∑ i, D.left i * log (D.left i)
def second := - ∑ j, D.right j * log (D.right j)

lemma subadd : D.total ≤ D.first + D.second := by
  have lp (i) : 0 ≤ D.left i := sum_nonneg fun _ _ => D.nn _
  have rp (i) : 0 ≤ D.right i := sum_nonneg fun _ _ => D.nn _
  have lm : ∑ i, D.left i = 1 := by simpa only [left,Fintype.sum_prod_type] using D.prob
  have rm : ∑ i, D.right i = 1 := by unfold right; rw [sum_comm]; exact lm
  have kl (x : Fin D.n × Fin D.n) :
      D.J x * log (D.left x.1) + D.J x * log (D.right x.2) ≤
        D.J x * log (D.J x) - D.J x + D.left x.1 * D.right x.2 := by
    rcases (D.nn x).eq_or_lt with h | h
    · rw [←h]; simpa using mul_nonneg (lp x.1) (rp x.2)
    have h1 : 0 < D.left x.1 := h.trans_le
      (single_le_sum (f:=fun j => D.J (x.1,j)) (fun _ _ => D.nn _) (mem_univ x.2))
    have h2 : 0 < D.right x.2 := h.trans_le
      (single_le_sum (f:=fun i => D.J (i,x.2)) (fun _ _ => D.nn _) (mem_univ x.1))
    have a := (sq_nonneg _).trans (hellinger (D.nn x) (mul_pos h1 h2).le (fun _ => mul_pos h1 h2))
    rw [log_mul h1.ne' h2.ne'] at a
    linarith
  have hm : ∑ x : Fin D.n × Fin D.n, D.left x.1 * D.right x.2 = 1 := by
    simp only [Fintype.sum_prod_type,←mul_sum,rm,mul_one,lm]
  have hl : ∑ x, D.J x * log (D.left x.1) = -D.first := by
    simp only [Fintype.sum_prod_type,←sum_mul,first,neg_neg,left]
  have hr : ∑ x, D.J x * log (D.right x.2) = -D.second := by
    rw [Fintype.sum_prod_type,sum_comm]
    simp only [←sum_mul,second,neg_neg,right]
  have a := sum_le_sum (s:=univ) fun x _ => kl x
  rw [sum_add_distrib,sum_add_distrib,sum_sub_distrib,hl,hr,hm,D.prob] at a
  unfold total
  linarith
end Halves

structure SplitLaw (before after : ℝ) where
  states : ℕ
  mass : Fin states → ℝ
  nn : ∀ i, 0 ≤ mass i
  D : Fin states → Halves
  left : ∑ i, mass i * (D i).first = before
  right : ∑ i, mass i * (D i).second = before
  joint : ∑ i, mass i * (D i).total = after

theorem SplitLaw.bound {x y : ℝ} (S : SplitLaw x y) : y ≤ 2*x := by
  have h := sum_le_sum (s:=univ) (fun i _ =>
    mul_le_mul_of_nonneg_left (S.D i).subadd (S.nn i))
  simp only [mul_add,sum_add_distrib,S.left,S.right,S.joint] at h
  linarith


/-- H k t denotes the entropy of the k-th block conditional on residues
at primes below t. A row records the word and all previously seen residues.
The column j corresponds to residue -j. -/
structure Reveals (a : ℕ → ℝ) (h : ℕ) where
  B : ℝ
  H : ℕ → ℕ → ℝ
  nn : ∀ k, 0 ≤ H k (2^k)
  idle : ∀ k p, p ∈ Ico (2^k) (2^(k+1)) → ¬p.Prime → H k p = H k (p+1)
  split : ∀ k, SplitLaw (H k (2^(k+1))) (H (k+1) (2^(k+1)))
  law : ∀ k p : ℕ, p ∈ band k → PairLaw p B
  selected : ∀ k p (hp : p ∈ band k), let L := law k p hp
    ∀ j, ∑ i, L.P (i,j) * L.F (i,j) = a h / p
  ordinary : ∀ k p (hp : p ∈ band k), let L := law k p hp
    ∀ j, ∑ i, L.row i * L.F (i,j) = a (p*h)
  entropies : ∀ k p (hp : p ∈ band k), let L := law k p hp
    ∃ u : ℝ, H k p = -(∑ i, L.row i * log (L.row i)) - u ∧
      H k (p+1) = -(∑ x, L.P x * log (L.P x)) - (u + log p)

namespace Reveals
variable {a : ℕ → ℝ} {h : ℕ} (R : Reveals a h)
def site (k : ℕ) := R.H k (2^k) / (((h:ℝ)+1)*2^(k+1))

theorem budget (k : ℕ) :
    ∑ p ∈ band k, (R.H k p - R.H k (p+1)) ≤
      ((h:ℝ)+1)*2^(k+1)*(R.site k - R.site (k+1)) := by
  have hsub := (R.split k).bound
  have tel := sum_Ico_sub (fun p => -R.H k p)
    (pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ)) (Nat.le_succ k))
  simp only [neg_sub_neg] at tel
  have hsum : ∑ p ∈ band k, (R.H k p - R.H k (p+1)) =
      R.H k (2^k) - R.H k (2^(k+1)) := by
    rw [band,sum_filter,←tel]
    apply sum_congr rfl
    intro p hp
    split
    · rfl
    · rename_i hn; rw [R.idle k p hp hn,sub_self]
  rw [hsum]
  have he : ((h:ℝ)+1)*2^(k+1)*(R.site k - R.site (k+1)) =
      R.H k (2^k) - R.H (k+1) (2^(k+1))/2 := by
    unfold site
    rw [pow_succ (2:ℝ) (k+1)]
    field_simp
  rw [he]
  linarith

def tables : Tables a h where
  B := R.B
  perSite := R.site
  pos := fun k => div_nonneg (R.nn k) (by positivity)
  table := R.law
  moment := fun k p hp => (R.law k p hp).gap_from_columns
    (mem_filter.mp hp).2.pos _ _ (R.selected k p hp) (R.ordinary k p hp)
  cost := fun k p => R.H k p - R.H k (p+1)
  eq_cost := by
    intro k p hp
    obtain ⟨u, hb, ha⟩ := R.entropies k p hp
    rw [(R.law k p hp).drop_identity (mem_filter.mp hp).2.pos,hb,ha]
    ring
  budget := R.budget
end Reveals

theorem good_of_reveals (c : ℕ → ℝ)
    (ht : ∀ h : ℕ, 0 < h → ∀ δ : ℝ, 0 < δ →
      ∃ a : ℕ → ℝ, Nonempty (Reveals a h) ∧ ∀ n, |c n - a n| ≤ δ) :
    GoodErrors c := by
  apply good_of_tables
  intro h hh δ hd
  obtain ⟨a, ⟨R⟩, ha⟩ := ht h hh δ hd
  exact ⟨a,⟨R.tables⟩,ha⟩

/-! ## Transfer of prime averages -/
/-- A discrete partial summation argument. An upper bound on all prefix
sums persists under any nonincreasing weights between zero and one. -/
lemma partial_summation (f w : ℕ → ℝ) (hw : Antitone w) (hn : ∀ i, 0 ≤ w i)
    (ho : w 0 ≤ 1) (C : ℝ) (hb : ∀ n, ∑ i ∈ range n, f i ≤ C) (n : ℕ) :
    ∑ i ∈ range n, f i * w i ≤ C := by
  have hc : 0 ≤ C := by simpa using hb 0
  have aux (k : ℕ) : ∑ i ∈ range k, f i * w i ≤
      C + ((∑ i ∈ range k, f i) - C) * w k := by
    induction k with
    | zero => simp only [range_zero,sum_empty]; nlinarith
    | succ k ih =>
      have ht := mul_le_mul_of_nonpos_left (hw (Nat.le_succ k)) (sub_nonpos.mpr (hb (k+1)))
      rw [sum_range_succ] at ht
      rw [sum_range_succ,sum_range_succ]
      linarith
  exact (aux n).trans (add_le_of_nonpos_right
    (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hb n)) (hn n)))

def aw (i : ℕ) : ℝ := 1 / max (1:ℝ) i
def piTerm (p : ℕ) : ℝ := if p.Prime then 1 else 0
lemma aw_nonneg (p) : 0 ≤ aw p := by unfold aw; positivity
lemma aw_prime (p : ℕ) (hp : p.Prime) : aw p = 1 / (p:ℝ) := by
  unfold aw
  rw [max_eq_right (by exact_mod_cast hp.one_le : (1:ℝ) ≤ p)]

lemma prefix_contradiction (b : ℕ → ℝ) (hb : ∀ i, 0 ≤ b i)
    (hs : Summable (fun i => b i * aw i)) {δ : ℝ} (hd : 0 < δ)
    (cap : ∀ᶠ n in atTop, δ * (∑ i ∈ range n, piTerm i) ≤ ∑ i ∈ range n, b i) :
    False := by
  let f := fun i => δ*piTerm i - b i
  obtain ⟨N, hN⟩ := eventually_atTop.1 cap
  let C := ∑ i ∈ range N, |f i|
  have hf (n) : ∑ i ∈ range n, f i ≤ C := by
    by_cases h : N ≤ n
    · simp only [f,sum_sub_distrib,←mul_sum]
      exact (sub_nonpos.mpr (hN n h)).trans (sum_nonneg fun _ _ => abs_nonneg _)
    · exact (sum_le_sum (fun i _ => le_abs_self (f i))).trans
        (sum_le_sum_of_subset_of_nonneg (range_mono (by omega : n ≤ N)) (fun _ _ _ => abs_nonneg _))
  have hw : Antitone aw := by
    intro i j hij
    exact one_div_le_one_div_of_le (by positivity) (max_le_max le_rfl (by exact_mod_cast hij))
  have hsum : Summable (fun i => piTerm i * aw i) := by
    apply summable_of_sum_range_le (c:=(C + ∑' i, b i * aw i)/δ)
    · intro i; unfold piTerm; split <;> simp [aw_nonneg]
    intro n
    have h := partial_summation f aw hw aw_nonneg (by simp [aw]) C hf n
    simp only [f,sub_mul,mul_assoc,sum_sub_distrib,←mul_sum] at h
    have h1 := hs.sum_le_tsum (range n) (fun i _ => mul_nonneg (hb i) (aw_nonneg i))
    rw [le_div_iff₀ hd]
    linarith
  apply not_summable_one_div_on_primes
  convert hsum using 1
  funext i
  by_cases hi : i.Prime
  · simp [Set.indicator,hi,piTerm,aw_prime i hi]
  · simp [Set.indicator,hi,piTerm]


/-- If c has the prime error property, r is stable at large primes, and
the residual c-r has ordinary prime mean zero at lag h, then it vanishes
at that lag. The conclusion uses no prime counting estimate. -/
theorem residual_zero {c r : ℕ → ℝ} (hc : GoodErrors c)
    {h : ℕ} (hh : 0 < h) {B : ℝ} (hb : 0 ≤ B)
    (bd : ∀ p : ℕ, p.Prime → |(c h - r h) - (c (p*h) - r (p*h))| ≤ B)
    (hr : ∀ ε : ℝ, 0 < ε → ∀ᶠ p : ℕ in atTop, p.Prime → |r (p*h) - r h| ≤ ε)
    (hz : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      |∑ i ∈ range n, piTerm i * (c (i*h) - r (i*h))| ≤ ε * ∑ i ∈ range n, piTerm i) :
    c h - r h = 0 := by
  classical
  by_contra hne
  let ε := |c h - r h| / 4
  have he : 0 < ε := div_pos (abs_pos.mpr hne) (by norm_num)
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hr ε he)
  let bad := fun p : ℕ => p.Prime ∧ ε < |c (p*h) - c h|
  let b := fun p : ℕ => (if p < N then B else 0) + (if bad p then B else 0)
  have bn (p) : 0 ≤ b p := by unfold b; split_ifs <;> linarith
  have bs : Summable (fun i => b i * aw i) := by
    simp only [b,add_mul]
    apply Summable.add
    · exact summable_of_ne_finset_zero (s:=range N) (by
        intro p hp; simp [show ¬p < N by simpa using hp])
    convert (hc h hh ε he).mul_left B using 1
    funext p
    change (if bad p then B else 0) * aw p = B * (if bad p then (1:ℝ)/p else 0)
    split
    · rename_i hbad; rw [aw_prime p hbad.1]
    · ring
  have diff (p : ℕ) : |piTerm p * (c h - r h) - piTerm p * (c (p*h) - r (p*h))| ≤
      2*ε*piTerm p + b p := by
    by_cases hp : p.Prime
    · simp only [piTerm,if_pos hp,one_mul,mul_one]
      by_cases hi : p < N
      · apply (bd p hp).trans
        unfold b; rw [if_pos hi]; split <;> linarith
      by_cases hx : bad p
      · apply (bd p hp).trans
        unfold b; rw [if_neg hi,if_pos hx]; linarith
      have hy : |c (p*h)-c h| ≤ ε := le_of_not_gt (fun ht => hx ⟨hp,ht⟩)
      have hy' := abs_le.mp hy
      have hr' := abs_le.mp (hN p (le_of_not_gt hi) hp)
      exact le_trans (abs_le.mpr (by constructor <;> linarith) :
        |(c h - r h) - (c (p*h) - r (p*h))| ≤ 2*ε) (le_add_of_nonneg_right (bn p))
    · simpa [piTerm,hp] using bn p
  apply prefix_contradiction b bn bs he
  filter_upwards [hz ε he] with n hn
  have hi := (abs_sum_le_sum_abs _ (range n)).trans (sum_le_sum (s:=range n) (fun i _ => diff i))
  rw [sum_sub_distrib,←sum_mul,sum_add_distrib,←mul_sum] at hi
  have hp : 0 ≤ ∑ i ∈ range n, piTerm i := sum_nonneg (by
    intro i _; unfold piTerm; split <;> norm_num)
  have ht := abs_sub_abs_le_abs_sub ((∑ i ∈ range n, piTerm i)*(c h-r h))
    (∑ i ∈ range n, piTerm i * (c (i*h)-r (i*h)))
  rw [abs_mul,abs_of_nonneg hp] at ht
  unfold ε at *
  linarith

/-! ## Atoms and conditional reduction from analytic data -/
def unitsAt (q : ℕ) := (range q).filter (fun i => q.Coprime i)
def weightAt (m : ℕ → ℕ → ℝ) (q : ℕ) := ∑ i ∈ unitsAt q, m q i

theorem lift_level (m : ℕ → ℕ → ℝ) (nn : ∀ q i, 0 ≤ m q i)
    {q d : ℕ} (hq : 0 < q) (hs : ∀ p : ℕ, p.Prime → p ∣ d → p ∣ q)
    (lift : ∀ i ∈ unitsAt q, m q i ≤ d * ∑ j ∈ range d, m (q*d) (i+j*q)) :
    weightAt m q ≤ d * weightAt m (q*d) := by
  let s := unitsAt q ×ˢ range d
  let f := fun x : ℕ × ℕ => x.1+x.2*q
  have incl : s.image f ⊆ unitsAt (q*d) := by
    intro i hi
    obtain ⟨⟨a,b⟩,hx,rfl⟩ := mem_image.mp hi
    obtain ⟨ha,hb⟩ := mem_product.mp hx
    obtain ⟨ha',hc⟩ := mem_filter.mp ha
    have hl := mem_range.mp ha'
    have hr := mem_range.mp hb
    have h1 := (Nat.coprime_add_mul_right_right q a b).mpr hc
    have h2 : d.Coprime (a+b*q) := by
      apply Nat.coprime_of_dvd
      intro p hp hd hx
      exact hp.not_dvd_one (h1.gcd_eq_one ▸ Nat.dvd_gcd (hs p hp hd) hx : p ∣ 1)
    apply mem_filter.mpr
    refine ⟨mem_range.mpr ?_,(h1.symm.mul_right h2.symm).symm⟩
    change a+b*q < q*d
    calc
      _ < (b+1)*q := by rw [add_mul,one_mul]; omega
      _ ≤ d*q := Nat.mul_le_mul_right q hr
      _ = _ := Nat.mul_comm _ _
  have inj : Set.InjOn f s := by
    rintro ⟨a,b⟩ h ⟨c,e⟩ h' he
    have ha := mem_range.mp (mem_filter.mp (mem_product.mp h).1).1
    have hc := mem_range.mp (mem_filter.mp (mem_product.mp h').1).1
    change a+b*q = c+e*q at he
    have hi := congrArg (fun i => i % q) he
    simp only [Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hc] at hi
    subst c
    have hj := Nat.mul_right_cancel hq (Nat.add_left_cancel he)
    subst e
    rfl
  calc
    _ ≤ ∑ a ∈ unitsAt q, d * ∑ b ∈ range d, m (q*d) (a+b*q) := sum_le_sum lift
    _ = d * ∑ i ∈ s.image f, m (q*d) i := by
      rw [sum_image inj,←mul_sum]
      unfold s f
      rw [sum_product]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg incl (fun i _ _ => nn _ i)) (by positivity)

/-- Once the different fibres over an irrational point are disjoint,
their masses are summable. This rules out an atom there. -/
theorem irrational_zero {x : ℝ} (hx : 0 ≤ x) (f : ℕ → ℝ) (hs : Summable f)
    (hn : ∀ d, 0 ≤ f d) (hl : ∀ d : ℕ, 0 < d → x ≤ d * f d) : x = 0 := by
  by_contra h
  have hp : 0 < x := lt_of_le_of_ne hx (Ne.symm h)
  apply not_summable_one_div_on_primes
  apply Summable.of_nonneg_of_le _ _ (hs.mul_left (1/x))
  · intro n; simp only [Set.indicator]; split <;> positivity
  intro n
  simp only [Set.indicator,Set.mem_setOf_eq]
  split
  · rename_i hh
    have hn' : (0:ℝ) < n := by exact_mod_cast hh.pos
    field_simp
    nlinarith [hl n hh.pos]
  · exact mul_nonneg (by positivity) (hn _)


/-- The inputs to the short trigonometric-polynomial proof of uniformity.
For target j/q choose a nonnegative polynomial equal to one there. The
first inequality uses its integral against the original measure. The
second tests its integral against every relevant prime push-forward. -/
def AtomTests (c : ℕ → ℝ) (m : ℕ → ℕ → ℝ) :=
  ∀ q : ℕ, 1 < q → ∀ i ∈ unitsAt q, ∀ j ∈ unitsAt q,
    ∀ ε : ℝ, 0 < ε → ∃ (N : ℕ) (g : ℕ → ℝ),
      (∑ k ∈ range N, |g k|) ≤ 1 ∧
      (∑ k ∈ range N, g k * c k) ≤ m q j + ε ∧
      ∀ p : ℕ, p.Prime → (p*i)%q = j → m q i ≤ ∑ k ∈ range N, g k * c (p*k)



open Classical
lemma tiny_tail {f : ℕ → ℝ} (hs : Summable f) {ε : ℝ} (he : 0 < ε) :
    ∃ N : ℕ, ∀ s : Finset ℕ, (∀ i ∈ s, N ≤ i) → ∑ i ∈ s, f i < ε := by
  obtain ⟨N,hN⟩ := hs.nat_tsum_vanishing (Iio_mem_nhds he : Set.Iio ε ∈ 𝓝 0)
  refine ⟨N,fun s h => ?_⟩
  have hu := hN (s : Set ℕ) (fun i hi => h i hi)
  simpa only [Set.mem_Iio,tsum_fintype,Finset.sum_finset_coe] using hu

lemma count_ap {Q A N p : ℕ} (hp : p.Prime) (hc : p.Coprime Q) :
    (#{k ∈ range N | p ∣ A + Q*k} : ℝ) ≤ (N:ℝ)/p + 1 := by
  have inj : #{k ∈ range N | p ∣ A + Q*k} ≤ #(range (N / p + 1)) := by
    apply card_le_card_of_injOn (fun k => k / p)
    · intro k hk
      exact mem_range.mpr (Nat.lt_succ_of_le
        (Nat.div_le_div_right (mem_range.mp (mem_filter.mp hk).1).le))
    intro i hi j hj hij
    have he : A+Q*i ≡ A+Q*j [MOD p] :=
      (Nat.modEq_zero_iff_dvd.mpr (mem_filter.mp hi).2).trans
      (Nat.modEq_zero_iff_dvd.mpr (mem_filter.mp hj).2).symm
    have hm := Nat.ModEq.cancel_left_of_coprime hc.gcd_eq_one
      (Nat.ModEq.add_left_cancel (Nat.ModEq.refl A) he)
    change i%p = j%p at hm
    change i/p = j/p at hij
    have h := Nat.mod_add_div i p
    rw [hm,hij,Nat.mod_add_div] at h
    exact h.symm
  rw [card_range] at inj
  apply (Nat.cast_le.mpr inj : (_:ℝ) ≤ ↑(N/p+1)).trans
  rw [Nat.cast_add,Nat.cast_one]
  gcongr
  rw [le_div_iff₀ (by exact_mod_cast hp.pos : (0:ℝ) < p)]
  exact_mod_cast Nat.div_mul_le_self N p



lemma sparse_count {F : ℕ → Prop} [DecidablePred F]
    (hs : Summable (fun i : ℕ => if F i then (1:ℝ)/i else 0))
    (hfpos : ∀ i, F i → 0 < i) (C : ℕ) (hc : 0 < C) :
    ∃ N : ℕ, 0 < N ∧ ∀ s : Finset ℕ, (∀ i ∈ s, F i ∧ i ≤ C*N) →
      (#s:ℝ) < N/2 := by
  obtain ⟨K,hK⟩ := tiny_tail hs (show 0 < 1/(4*(C:ℝ)) by positivity)
  let N := 4*K+1
  have hn : 0 < N := by unfold N; omega
  refine ⟨N,hn,fun s h => ?_⟩
  let t := s.filter fun i => K ≤ i
  have ht := hK t fun _ hi => (mem_filter.mp hi).2
  have h1 : (#t:ℝ) ≤ (C:ℝ)*N * ∑ i ∈ t, (if F i then (1:ℝ)/i else 0) := by
    rw [mul_sum]
    conv_lhs => rw [← mul_one (#t:ℝ),← nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro i hi
    obtain ⟨hf,hle⟩ := h i (mem_filter.mp hi).1
    rw [if_pos hf,←mul_div_assoc,mul_one]
    have hi0 := hfpos i hf
    rw [le_div_iff₀ (by positivity),one_mul]
    exact_mod_cast hle
  have h2 : #s ≤ K + #t := by
    have hsub : s ⊆ range K ∪ t := by
      intro i hi
      exact mem_union.mpr ((lt_or_ge i K).imp mem_range.mpr (fun hle => mem_filter.mpr ⟨hi,hle⟩))
    simpa using (card_le_card hsub).trans (card_union_le _ _)
  have h3 := h1.trans_lt (mul_lt_mul_of_pos_left ht (by positivity))
  have h4 : (C:ℝ)*N * (1/(4*(C:ℝ))) = (N:ℝ)/4 := by field_simp
  rw [h4] at h3
  have h5 : (#s:ℝ) ≤ K + (#t:ℝ) := by exact_mod_cast h2
  have h6 : (4:ℝ)*K < N := by exact_mod_cast (show 4*K < N by unfold N; omega)
  linarith


/-- Every residue class contains a positive integer avoiding an arbitrary set
of primes of finite reciprocal mass. A second cutoff absorbs the rounding
error for the single progression chosen by CRT. -/
theorem avoids {F : ℕ → Prop} [DecidablePred F]
    (hs : Summable (fun i : ℕ => if F i then (1:ℝ)/i else 0))
    {q a : ℕ} (hq : 1 < q)
    (hf : ∀ p, F p → p.Prime ∧ p.Coprime q) :
    ∃ n : ℕ, 0 < n ∧ n ≡ a [MOD q] ∧ ∀ p, F p → ¬p ∣ n := by
  obtain ⟨K,hK⟩ := tiny_tail hs (show 0 < (1:ℝ)/2 by norm_num)
  let T := (range K).filter F
  let M := ∏ p ∈ T, p
  have hm : 0 < M := prod_pos fun p hp => (hf p (mem_filter.mp hp).2).1.pos
  have hco : q.Coprime M := Nat.coprime_prod_right_iff.mpr fun p hp =>
    (hf p (mem_filter.mp hp).2).2.symm
  obtain ⟨z,hz,hz'⟩ := Nat.chineseRemainder hco a 1
  let Q := q*M
  let A := z+Q
  have hq' : 0 < q := by omega
  have hQ : 0 < Q := Nat.mul_pos hq' hm
  have hA : 0 < A := by unfold A; omega
  have hres (k : ℕ) : A + Q*k ≡ a [MOD q] ∧ A + Q*k ≡ 1 [MOD M] := by
    have h : A+Q*k ≡ z [MOD Q] := by
      change (z+Q+Q*k)%Q = z%Q
      rw [Nat.add_mul_mod_self_left,Nat.add_mod_right]
    exact ⟨(h.of_dvd (dvd_mul_right _ _)).trans hz,(h.of_dvd (dvd_mul_left _ _)).trans hz'⟩
  obtain ⟨N,hn,small⟩ := sparse_count hs (fun i hi => (hf i hi).1.pos) (A+Q) (by omega)
  let s := (range ((A+Q)*N+1)).filter (fun p => F p ∧ K ≤ p ∧ p.Coprime Q)
  let E := fun p : ℕ => (range N).filter fun k => p ∣ A+Q*k
  have hc := small s (by
    intro p hp
    exact ⟨(mem_filter.mp hp).2.1,Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hp).1)⟩)
  have hw := hK s fun p hp => (mem_filter.mp hp).2.2.1
  by_contra no
  have incl : range N ⊆ s.biUnion E := by
    intro k hk
    have hpos : 0 < A+Q*k := by omega
    have hbad : ¬∀ p, F p → ¬p ∣ A+Q*k := fun h => no ⟨_,hpos,(hres k).1,h⟩
    push Not at hbad
    obtain ⟨p,hp,hd⟩ := hbad
    obtain ⟨pr,pc⟩ := hf p hp
    have hnM : ¬p ∣ M := fun d => pr.not_dvd_one (((hres k).2.dvd_iff d).mp hd)
    have hl : K ≤ p := le_of_not_gt fun ht => hnM
      (dvd_prod_of_mem (fun i => i) (show p ∈ T from mem_filter.mpr ⟨mem_range.mpr ht,hp⟩))
    have hb : A+Q*k ≤ (A+Q)*N := by
      rw [add_mul]
      exact Nat.add_le_add (Nat.le_mul_of_pos_right _ hn)
        (Nat.mul_le_mul_left _ (mem_range.mp hk).le)
    apply mem_biUnion.mpr
    exact ⟨p,mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le ((Nat.le_of_dvd hpos hd).trans hb)),
      hp,hl,pc.mul_right (pr.coprime_iff_not_dvd.mpr hnM)⟩,mem_filter.mpr ⟨hk,hd⟩⟩
  have hu := (card_le_card incl).trans card_biUnion_le
  rw [card_range] at hu
  have hle : (N:ℝ) ≤ ∑ p ∈ s, (#(E p):ℝ) := by exact_mod_cast hu
  have he : (∑ p ∈ s, (#(E p):ℝ)) ≤
      ∑ p ∈ s, ((N:ℝ)*(if F p then (1:ℝ)/p else 0) + 1) := by
    apply sum_le_sum
    intro p hp
    obtain ⟨hfp,_,hc'⟩ := (mem_filter.mp hp).2
    rw [if_pos hfp,←mul_div_assoc,mul_one]
    exact count_ap (hf p hfp).1 hc'
  rw [sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul,mul_one] at he
  have hg := mul_lt_mul_of_pos_left hw (by positivity : (0:ℝ) < N)
  linarith


theorem compare_atoms {c : ℕ → ℝ} {m : ℕ → ℕ → ℝ}
    (hc : GoodErrors c) (ht : AtomTests c m)
    {q : ℕ} (hq : 1 < q) {i : ℕ} (hi : i ∈ unitsAt q) {j : ℕ} (hj : j ∈ unitsAt q)
    (hd : ¬Summable (fun p : ℕ => if p.Prime ∧ (p*i)%q = j then (1:ℝ)/p else 0)) :
    m q i ≤ m q j := by
  by_contra! h
  let ε := (m q i - m q j) / 3
  have he : 0 < ε := by unfold ε; linarith
  obtain ⟨N,g,hg,h1,h2⟩ := ht q hq i hi j hj ε he
  obtain ⟨p,hp,hij,_,ha⟩ := simultaneous hc (fun p => (p*i)%q = j) (by
    convert hd using 2
    funext p
    split <;> rfl) 0 N he
  have hu : ∑ k ∈ range N, (g k * c (p*k) - g k * c k) ≤ ε := by
    calc
      _ ≤ ∑ k ∈ range N, |g k| * ε := by
        apply sum_le_sum
        intro k hk
        rw [←mul_sub]
        apply (le_abs_self _).trans
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (ha k (mem_range.mp hk).le) (abs_nonneg _)
      _ ≤ ε := by rw [←sum_mul]; nlinarith
  rw [sum_sub_distrib] at hu
  specialize h2 p hp hij
  unfold ε at *
  linarith


lemma unit_action {q i n : ℕ} (hq : 1 < q) (hi : i ∈ unitsAt q) (hn : n.Coprime q) :
    (n*i)%q ∈ unitsAt q := by
  have he := hn.symm.mul_right (mem_filter.mp hi).2
  apply mem_filter.mpr
  refine ⟨mem_range.mpr (Nat.mod_lt _ (by omega)),?_⟩
  apply Nat.Coprime.symm
  rw [Nat.coprime_iff_gcd_eq_one,←Nat.gcd_rec]
  exact he.gcd_eq_one

def decrease (m : ℕ → ℕ → ℝ) (q p : ℕ) : Prop :=
  p.Prime ∧ p.Coprime q ∧ ∃ i ∈ unitsAt q, m q ((p*i)%q) < m q i

lemma decrease_sparse {c : ℕ → ℝ} {m : ℕ → ℕ → ℝ}
    (hc : GoodErrors c) (ht : AtomTests c m)
    {q : ℕ} (hq : 1 < q) :
    Summable (fun p : ℕ => if decrease m q p then (1:ℝ)/p else 0) := by
  let u := unitsAt q
  let f := fun (x : ℕ × ℕ) (p : ℕ) =>
    if m q x.2 < m q x.1 then
      (if p.Prime ∧ (p*x.1)%q = x.2 then (1:ℝ)/p else 0) else 0
  have sm : Summable (fun p => ∑ x ∈ u ×ˢ u, f x p) := by
    apply summable_sum
    intro x hx
    obtain ⟨hi,hj⟩ := mem_product.mp hx
    by_cases hg : m q x.2 < m q x.1
    · simp only [f,if_pos hg]
      by_contra h
      exact hg.not_ge (compare_atoms hc ht hq hi hj h)
    · simp [f,hg]
  apply Summable.of_nonneg_of_le _ _ sm
  · intro p; split <;> positivity
  intro p
  have hn (x) (_ : x ∈ u ×ˢ u) : 0 ≤ f x p := by unfold f; split_ifs <;> positivity
  split
  · rename_i hp
    obtain ⟨hp,hpq,i,hi,hlt⟩ := hp
    have hj := unit_action hq hi hpq
    have h := single_le_sum hn (show (i,p*i%q) ∈ u ×ˢ u from mem_product.mpr ⟨hi,hj⟩)
    simpa [f,hlt,hp] using h
  · exact sum_nonneg hn

lemma act_product {m : ℕ → ℕ → ℝ} {q : ℕ} (hq : 1 < q) (n : ℕ)
    (hn : 0 < n) (hnq : n.Coprime q) (ha : ∀ p, decrease m q p → ¬p ∣ n) :
    ∀ i ∈ unitsAt q, m q i ≤ m q ((n*i)%q) := by
  induction n using Nat.recOnMul with
  | zero => omega
  | one =>
    intro i hi
    rw [one_mul,Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp hi).1)]
  | prime p hp =>
    intro i hi
    exact le_of_not_gt fun hl => ha p ⟨hp,hnq,i,hi,hl⟩ (dvd_refl p)
  | mul a b ia ib =>
    have ha' := hnq.of_dvd_left (dvd_mul_right a b)
    have hb' := hnq.of_dvd_left (dvd_mul_left b a)
    specialize ia (Nat.pos_of_mul_pos_right hn) ha'
      (fun p hp hd => ha p hp (dvd_mul_of_dvd_left hd b))
    specialize ib (Nat.pos_of_mul_pos_left hn) hb'
      (fun p hp hd => ha p hp (dvd_mul_of_dvd_right hd a))
    intro i hi
    have h := (ib i hi).trans (ia _ (unit_action hq hi hb'))
    rwa [Nat.mul_mod_mod,←mul_assoc] at h

theorem elementary_uniform {c : ℕ → ℝ} {m : ℕ → ℕ → ℝ}
    (hc : GoodErrors c) (ht : AtomTests c m)
    {q : ℕ} (hq : 1 < q) {i : ℕ} (hi : i ∈ unitsAt q) {j : ℕ} (hj : j ∈ unitsAt q) :
    m q i ≤ m q j := by
  obtain ⟨k,_,hk⟩ := Nat.exists_mul_mod_eq_one_of_coprime (mem_filter.mp hi).2.symm hq
  obtain ⟨n,hn,he,ha⟩ := avoids (a:=k*j) (decrease_sparse hc ht hq) hq
    (fun p hp => ⟨hp.1,hp.2.1⟩)
  have hn' : n*i%q = j := by
    calc
      _ = ((k*j)*i)%q := he.mul_right i
      _ = (i*k%q)*j%q := by rw [Nat.mod_mul_mod]; ring_nf
      _ = j := by rw [hk,one_mul,Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp hj).1)]
  have hnq : n.Coprime q := by
    have h : (n*i).Coprime q := by
      rw [Nat.coprime_iff_gcd_eq_one,Nat.gcd_comm,Nat.gcd_rec,hn',Nat.gcd_comm]
      exact (mem_filter.mp hj).2.gcd_eq_one
    exact h.of_dvd_left (dvd_mul_right n i)
  simpa only [hn'] using act_product hq n hn hnq ha i hi



theorem unit_mass {c : ℕ → ℝ} {m : ℕ → ℕ → ℝ}
    (hc : GoodErrors c) (ht : AtomTests c m)
    {q : ℕ} (hq : 1 < q) : weightAt m q / q.totient = m q 1 := by
  have ho : 1 ∈ unitsAt q := mem_filter.mpr ⟨mem_range.mpr hq,Nat.coprime_one_right q⟩
  have eq : weightAt m q = q.totient * m q 1 := by
    unfold weightAt
    calc
      _ = ∑ _i ∈ unitsAt q, m q 1 := sum_congr rfl fun i hi =>
        le_antisymm (elementary_uniform hc ht hq hi ho) (elementary_uniform hc ht hq ho hi)
      _ = _ := by simp [unitsAt,Nat.totient_eq_card_coprime]
  have ht' : 0 < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by omega)
  rw [eq,mul_div_cancel_left₀ _ ht'.ne']




/-- Real rational Fourier contribution at level q, written with a periodic
kernel K (for the paper, cos(2π·/q)). -/
def piece (m K : ℕ → ℕ → ℝ) (q h : ℕ) :=
  ∑ i ∈ unitsAt q, m q i * K q (h*i%q)
lemma piece_perm {c : ℕ → ℝ} {m : ℕ → ℕ → ℝ}
    (hc : GoodErrors c) (ht : AtomTests c m) (K : ℕ → ℕ → ℝ)
    (q h p : ℕ) (hp : p.Prime) (hl : q < p) :
    piece m K q (p*h) = piece m K q h := by
  by_cases hq : 1 < q
  · have hpc := hp.coprime_iff_not_dvd.mpr (show ¬p ∣ q from
      fun hd => (Nat.le_of_dvd (by omega) hd).not_gt hl)
    let g := fun i => p*i%q
    have hm : Set.MapsTo g (unitsAt q) (unitsAt q) := fun i hi => unit_action hq hi hpc
    have inj : Set.InjOn g (unitsAt q) := by
      intro i hi j hj he
      have he' : i%q = j%q := Nat.ModEq.cancel_left_of_coprime hpc.symm.gcd_eq_one he
      rwa [Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp hi).1),
        Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp hj).1)] at he'
    have hEq := eq_of_subset_of_card_le (image_subset_iff.mpr hm) (card_image_of_injOn inj).ge
    unfold piece
    conv_rhs => rw [← hEq,sum_image inj]
    apply sum_congr rfl
    intro i hi
    have hej := le_antisymm (elementary_uniform hc ht hq hi (hm hi))
      (elementary_uniform hc ht hq (hm hi) hi)
    rw [hej]
    unfold g
    rw [Nat.mul_mod_mod,mul_comm p h,mul_assoc]
  · rcases (show q = 0 ∨ q = 1 by omega) with rfl|rfl <;> simp [piece,unitsAt]


theorem stable_rational {c r : ℕ → ℝ} {m K : ℕ → ℕ → ℝ}
    (hc : GoodErrors c) (ht : AtomTests c m)
    (nn : ∀ q i, 0 ≤ m q i) (hs : Summable (fun i => weightAt m (i+1)))
    (hk : ∀ q i, |K q i| ≤ 1) (hr : ∀ h, HasSum (fun i => piece m K (i+1) h) (r h))
    (h : ℕ) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ p : ℕ in atTop, p.Prime → |r (p*h)-r h| ≤ ε := by
  obtain ⟨N,hN⟩ := tiny_tail hs (show 0 < ε/2 by positivity)
  have hb (q y : ℕ) : |piece m K q y| ≤ weightAt m q := by
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro i _
    rw [abs_mul,abs_of_nonneg (nn q i)]
    exact mul_le_of_le_one_right (nn q i) (hk _ _)
  filter_upwards [eventually_ge_atTop (N+1)] with p hp hpr
  apply le_of_tendsto (((hr (p*h)).tendsto_sum_nat.sub (hr h).tendsto_sum_nat).abs)
  filter_upwards [eventually_ge_atTop N] with L hL
  change |(∑ i ∈ range L, piece m K (i+1) (p*h)) - ∑ i ∈ range L, piece m K (i+1) h| ≤ ε
  rw [←sum_range_add_sum_Ico _ hL,←sum_range_add_sum_Ico (fun i => piece m K (i+1) h) hL]
  have eq : ∑ i ∈ range N, piece m K (i+1) (p*h) = ∑ i ∈ range N, piece m K (i+1) h :=
    sum_congr rfl (fun i hi => piece_perm hc ht K _ _ _ hpr (by have := mem_range.mp hi; omega))
  rw [eq,add_sub_add_left_eq_sub,←sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans (b:=∑ i ∈ Ico N L, (weightAt m (i+1) + weightAt m (i+1)))
  · apply sum_le_sum
    intro i _
    exact (abs_sub _ _).trans (add_le_add (hb _ _) (hb _ _))
  rw [sum_add_distrib]
  linarith [hN (Ico N L) (fun i hi => (mem_Ico.mp hi).1)]


/-- Analytic inputs that have yet to be constructed from a common
subsequential limit. Here r is the contribution from rational frequencies.
The atom tests, joint laws and ordinary prime estimate are hypotheses. -/
structure AnalyticData (V : ℕ → ℝ) where
  c : ℕ → ℝ
  r : ℕ → ℝ
  m : ℕ → ℕ → ℝ
  nn : ∀ q i, 0 ≤ m q i
  total : HasSum (fun i => weightAt m (i+1)) (1-(c 0-r 0))
  reveals : ∀ h : ℕ, 0 < h → ∀ δ : ℝ, 0 < δ →
    ∃ a : ℕ → ℝ, Nonempty (Reveals a h) ∧ ∀ n, |c n - a n| ≤ δ
  tests : AtomTests c m
  lift : ∀ q d : ℕ, 1 < q → 0 < d → ∀ i ∈ unitsAt q,
    m q i ≤ d * ∑ j ∈ range d, m (q*d) (i+j*q)
  kernel : ℕ → ℕ → ℝ
  small : ∀ q i, |kernel q i| ≤ 1
  pieces : ∀ h, HasSum (fun i => piece m kernel (i+1) h) (r h)
  bd : ∀ h : ℕ, 0 < h → ∀ p : ℕ, p.Prime → |(c h-r h)-(c (p*h)-r (p*h))| ≤ 2
  mean : ∀ h : ℕ, 0 < h → ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
    |∑ i ∈ range n, piTerm i * (c (i*h) - r (i*h))| ≤ ε * ∑ i ∈ range n, piTerm i
  continuous : ∀ h : ℕ, (c 0-r 0)*h +
    2 * ∑ i ∈ range h, ((h:ℝ)-i-1)*(c (i+1)-r (i+1)) ≤ V h
  atom_zero : ∀ h : ℕ, weightAt m 1 * (h:ℝ)^2 ≤ V h
  contributions : ∀ (h : ℕ) (s : Finset ℕ), (∀ q ∈ s, 1 < q) →
    ∑ q ∈ s, m q 1 * energy q h ≤ V h

def AnalyticData.spectrum {V : ℕ → ℝ} (D : AnalyticData V) : Spectrum V :=
  let hc := good_of_reveals D.c D.reveals
  { w := weightAt D.m
    alpha := D.c 0 - D.r 0
    nonneg := fun q => sum_nonneg fun i _ => D.nn q i
    total := D.total
    uniform := by
      intro h
      have hz (i : ℕ) : D.c (i+1) - D.r (i+1) = 0 :=
        residual_zero hc (Nat.succ_pos i) (by norm_num : (0:ℝ) ≤ 2)
          (D.bd _ (Nat.succ_pos i))
          (stable_rational hc D.tests D.nn D.total.summable D.small D.pieces (i+1))
          (D.mean _ (Nat.succ_pos i))
      simpa only [hz,mul_zero,sum_const_zero,add_zero,sub_zero] using D.continuous h
    zero := D.atom_zero
    powers := by
      intro q hq i
      have hp : 0 < q := by omega
      have hs : ∀ p : ℕ, p.Prime → p ∣ q^i → p ∣ q := fun p pr => pr.dvd_of_dvd_pow
      have hl := lift_level D.m D.nn hp hs (D.lift q (q^i) hq (pow_pos hp i))
      rw [pow_succ',Nat.cast_mul,mul_assoc]
      exact mul_le_mul_of_nonneg_left hl (by positivity)
    atoms := by
      intro h s hs
      apply le_trans _ (D.contributions h s hs)
      exact le_of_eq (sum_congr rfl fun q hq => by rw [unit_mass hc D.tests (hs q hq)]) }

/-- Conditional reduction connecting the finite entropy, additive spectral,
and discrepancy arguments. The analytic input is an explicit premise. -/
theorem discrepancy_from_data {E : Type*} [NormedAddCommGroup E]
    {u : ℕ → E} (hu : ∀ n, 0 < n → ‖u n‖ = 1)
    (analytic : ∀ (V : ℕ → ℝ) (φ : ℕ → ℕ), StrictMono φ →
      (∀ h, Tendsto (fun i => sampled (Nat.nth Nat.Prime) u (φ i) h) atTop (𝓝 (V h))) →
      Nonempty (AnalyticData V))
    (C : ℝ) (hc : 0 ≤ C) :
    ∃ d m : ℕ, 1 ≤ d ∧ 1 ≤ m ∧ C < ‖∑ i ∈ range m, u ((i+1)*d)‖ := by
  apply conditional_discrepancy hu _ C hc
  intro V φ hφ hv
  obtain ⟨D⟩ := analytic V φ hφ hv
  exact ⟨D.spectrum⟩

end E67
#print axioms E67.period
#print axioms E67.spectrum_growth
#print axioms E67.compactness
#print axioms E67.reduction
#print axioms E67.conditional_discrepancy
#print axioms E67.finite_information
#print axioms E67.PairLaw.information
#print axioms E67.entropy_sum
#print axioms E67.exceptional
#print axioms E67.good_of_tables
#print axioms E67.simultaneous
#print axioms E67.PairLaw.gap_from_columns
#print axioms E67.PairLaw.drop_identity
#print axioms E67.Halves.subadd
#print axioms E67.SplitLaw.bound
#print axioms E67.Reveals.budget
#print axioms E67.Reveals.tables
#print axioms E67.good_of_reveals
#print axioms E67.partial_summation
#print axioms E67.prefix_contradiction
#print axioms E67.residual_zero
#print axioms E67.lift_level
#print axioms E67.irrational_zero
#print axioms E67.avoids
#print axioms E67.sparse_count
#print axioms E67.compare_atoms
#print axioms E67.decrease_sparse
#print axioms E67.act_product
#print axioms E67.elementary_uniform
#print axioms E67.unit_mass
#print axioms E67.piece_perm
#print axioms E67.stable_rational
#print axioms E67.AnalyticData.spectrum
#print axioms E67.discrepancy_from_data
end
end

/- Erdos67.Law -/
section
open Finset Filter Topology Real Classical
noncomputable section
namespace E67
set_option maxHeartbeats 1000000

/-- Only the rules for finite observations are used. This interface also works
for finitely additive limits of the sampling averages. -/
structure Law (Ω : Type*) where
  E : (Ω → ℝ) → ℝ
  one : E (fun _ => 1) = 1
  nn : ∀ s : Ω → Prop, 0 ≤ E (fun w => if s w then 1 else 0)
  push : ∀ {α : Type} [Fintype α] (X : Ω → α) (f : α → ℝ),
    E (fun w => f (X w)) = ∑ i, E (fun w => if X w = i then 1 else 0) * f i

namespace Law
variable {Ω : Type*} (P : Law Ω) {α β γ : Type}
def prob (X : Ω → α) (i : α) := P.E fun w => if X w = i then 1 else 0
lemma pos (X : Ω → α) (i) : 0 ≤ P.prob X i := P.nn fun w => X w = i
lemma integral [Fintype α] (X : Ω → α) (f : α → ℝ) :
    P.E (fun w => f (X w)) = ∑ i, P.prob X i * f i := P.push X f
lemma total [Fintype α] (X : Ω → α) : ∑ i, P.prob X i = 1 := by
  simpa only [P.one,mul_one] using (P.integral X (fun _ => 1)).symm

def join (X : Ω → α) (Y : Ω → β) := fun w => (X w, Y w)
lemma column [Fintype α] [Fintype β] (X : Ω → α) (Y : Ω → β) (j : β)
    (f : α → ℝ) :
    ∑ i, P.prob (join X Y) (i,j) * f i =
      P.E (fun w => if Y w = j then f (X w) else 0) := by
  have h := P.integral (join X Y) (fun x => if x.2 = j then f x.1 else 0)
  rw [Fintype.sum_prod_type] at h
  simpa [join,mul_ite] using! h.symm

lemma snd [Fintype α] [Fintype β] (X : Ω → α) (Y : Ω → β) (j : β) :
    ∑ i, P.prob (join X Y) (i,j) = P.prob Y j := by
  simpa only [mul_one,prob] using P.column X Y j (fun _ => 1)

lemma swap (X : Ω → α) (Y : Ω → β) (i j) :
    P.prob (join X Y) (i,j) = P.prob (join Y X) (j,i) := by
  simp only [prob,join,Prod.mk.injEq,and_comm]
lemma fst [Fintype α] [Fintype β] (X : Ω → α) (Y : Ω → β) (i : α) :
    ∑ j, P.prob (join X Y) (i,j) = P.prob X i := by
  simp_rw [P.swap X Y]
  exact P.snd Y X i

def H [Fintype α] (X : Ω → α) : ℝ := -∑ i, P.prob X i * log (P.prob X i)
lemma surprise [Fintype α] (X : Ω → α) :
    P.H X = P.E (fun w => -log (P.prob X (X w))) := by
  rw [P.integral X (fun i => -log (P.prob X i))]
  simp [H]
lemma same [Fintype α] [Fintype β] (X : Ω → α) (Y : Ω → β)
    (h : ∀ v w, X v = X w ↔ Y v = Y w) : P.H X = P.H Y := by
  rw [P.surprise,P.surprise]
  congr 1
  funext w
  have h1 : P.prob X (X w) = P.prob Y (Y w) := by
    unfold prob
    congr 1
    funext v
    simp_rw [h v w]
  rw [h1]

lemma entropy_uniform {q : ℕ} (U : Ω → Fin q)
    (hu : ∀ j, P.prob U j = 1/(q:ℝ)) : P.H U = log q := by
  have e : (∑ i, P.prob U i * log (P.prob U i)) = ∑ i, P.prob U i * -log q := by
    apply sum_congr rfl; intro i _
    rw [hu,one_div,Real.log_inv]
  rw [H,e,←sum_mul,P.total,one_mul,neg_neg]

lemma excess [Fintype α] [Fintype β] (X : Ω → α) (Y : Ω → β) :
    0 ≤ P.H (join X Y) - P.H Y := by
  have h (i : α) (j : β) :
      P.prob (join X Y) (i,j) * log (P.prob (join X Y) (i,j)) ≤
        P.prob (join X Y) (i,j) * log (P.prob Y j) := by
    rcases (P.pos (join X Y) (i,j)).eq_or_lt with he|hp
    · rw [←he]; simp
    apply mul_le_mul_of_nonneg_left _ hp.le
    apply Real.log_le_log hp
    rw [←P.snd X Y]
    exact single_le_sum (f:=fun i => P.prob (join X Y) (i,j))
      (fun _ _ => P.pos _ _) (mem_univ i)
  rw [sub_nonneg,H,H,neg_le_neg_iff,Fintype.sum_prod_type,sum_comm]
  apply sum_le_sum
  intro j _
  have hh := sum_le_sum (s:=univ) fun i _ => h i j
  rwa [←sum_mul,P.snd] at hh
end Law
end E67
end
end

/- Erdos67.Clock -/
section
open Finset Filter Topology Real Classical
noncomputable section
namespace E67
set_option maxHeartbeats 1000000

open Law
/-- R d is the offset to the next multiple of d, i.e. minus the starting
residue. The projection and shift equations are the odometer identities. -/
structure Clock (Ω : Type*) extends Law Ω where
  T : ℕ → Ω → Ω
  Tzero : ∀ w, T 0 w = w
  Tadd : ∀ i j w, T i (T j w) = T (j+i) w
  stationary : ∀ i (f : Ω → ℝ), (∃ B, ∀ w, |f w| ≤ B) →
    E (fun w => f (T i w)) = E f
  R : ∀ d, 0 < d → Ω → Fin d
  tick : ∀ d hd i w, (R d hd w).val = ((R d hd (T i w)).val + i) % d
  project : ∀ d m hd hm, d ∣ m → ∀ w, (R d hd w).val = (R m hm w).val % d

namespace Clock
variable {Ω : Type*} (P : Clock Ω) {d : ℕ}
lemma hit (hd : 0 < d) (i : Fin d) (w : Ω) :
    P.R d hd w = i ↔ (P.R d hd (P.T i w)).val = 0 := by
  rw [Fin.ext_iff,P.tick d hd i.val w]
  constructor
  · intro h
    have hh : (P.R d hd (P.T i w)).val + i.val ≡ 0 + i.val [MOD d] := by
      simpa only [Nat.ModEq,zero_add,Nat.mod_eq_of_lt i.isLt] using h
    have hm := Nat.ModEq.add_right_cancel (Nat.ModEq.refl i.val) hh
    rwa [Nat.ModEq,Nat.mod_eq_of_lt (P.R d hd (P.T i w)).isLt,Nat.zero_mod] at hm
  · intro h
    rw [h,zero_add,Nat.mod_eq_of_lt i.isLt]

lemma uniform (hd : 0 < d) (i : Fin d) : P.prob (P.R d hd) i = 1/(d:ℝ) := by
  let v := P.E (fun w => if (P.R d hd w).val = 0 then 1 else 0)
  have h (j : Fin d) : P.prob (P.R d hd) j = v := by
    unfold Law.prob
    simp_rw [P.hit hd j]
    exact P.stationary j.val (fun w => if (P.R d hd w).val = 0 then 1 else 0)
      ⟨1,fun w => by split <;> norm_num⟩
  have ht := P.total (P.R d hd)
  simp only [h,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at ht
  rw [h,eq_div_iff (by positivity),mul_comm]
  exact ht

lemma relabel (hd : 0 < d) (k : ℕ) (v w : Ω) :
    P.R d hd (P.T k v) = P.R d hd (P.T k w) ↔ P.R d hd v = P.R d hd w := by
  rw [Fin.ext_iff,Fin.ext_iff,P.tick d hd k v,P.tick d hd k w]
  refine ⟨fun h => by rw [h],fun h => ?_⟩
  have he := Nat.ModEq.add_right_cancel (Nat.ModEq.refl k)
    (show (P.R d hd (P.T k v)).val + k ≡ (P.R d hd (P.T k w)).val + k [MOD d] from h)
  rwa [Nat.ModEq,Nat.mod_eq_of_lt (P.R d hd (P.T k v)).isLt,
    Nat.mod_eq_of_lt (P.R d hd (P.T k w)).isLt] at he

lemma H_shift {α : Type} [Fintype α] (X : Ω → α) (k : ℕ) :
    P.H (fun w => X (P.T k w)) = P.H X := by
  have h (i : α) : P.prob (fun w => X (P.T k w)) i = P.prob X i := by
    exact P.stationary k (fun w => if X w = i then 1 else 0)
      ⟨1,fun w => by split <;> norm_num⟩
  simp only [H,h]

lemma joined_shift {α : Type} [Fintype α] (X : Ω → α) (k : ℕ) (hd : 0 < d) :
    P.H (join X (P.R d hd)) = P.H (join (fun w => X (P.T k w)) (P.R d hd)) := by
  rw [←P.H_shift (join X (P.R d hd)) k]
  apply Law.same
  intro v w
  simp only [Law.join,Prod.mk.injEq,P.relabel hd k]

def wheel (t : ℕ) := ∏ p ∈ range t, if p.Prime then p else 1
lemma wpos (t : ℕ) : 0 < wheel t := by
  apply prod_pos
  intro i _
  split
  · exact Nat.Prime.pos (by assumption)
  · exact one_pos
lemma wstep {p : ℕ} (hp : p.Prime) : wheel (p+1) = wheel p * p := by
  unfold wheel
  rw [prod_range_succ,if_pos hp]
lemma wcop {p : ℕ} (hp : p.Prime) : (wheel p).Coprime p := by
  apply Nat.coprime_prod_left_iff.mpr
  intro i hi
  split
  · rename_i hip
    exact Nat.coprime_primes hip hp |>.mpr (mem_range.mp hi).ne
  · exact Nat.coprime_one_left _
def U (t : ℕ) := P.R (wheel t) (wpos t)
lemma Ustep {p : ℕ} (hp : p.Prime) (x y : Ω) :
    P.U (p+1) x = P.U (p+1) y ↔ P.U p x = P.U p y ∧ P.R p hp.pos x = P.R p hp.pos y := by
  have ha : wheel p ∣ wheel (p+1) := by rw [wstep hp]; exact dvd_mul_right _ _
  have hb : p ∣ wheel (p+1) := by rw [wstep hp]; exact dvd_mul_left _ _
  unfold U
  simp only [Fin.ext_iff]
  rw [P.project _ _ _ (wpos (p+1)) ha x,P.project _ _ _ (wpos (p+1)) ha y,
    P.project _ _ _ (wpos (p+1)) hb x,P.project _ _ _ (wpos (p+1)) hb y]
  constructor
  · intro h; rw [h]; simp
  rintro ⟨h1,h2⟩
  have he := (Nat.modEq_and_modEq_iff_modEq_mul (wcop hp)).mp ⟨h1,h2⟩
  rw [←wstep hp] at he
  rwa [Nat.ModEq,Nat.mod_eq_of_lt (P.R (wheel (p+1)) (wpos (p+1)) x).isLt,
    Nat.mod_eq_of_lt (P.R (wheel (p+1)) (wpos (p+1)) y).isLt] at he
end Clock
end E67
end
end

/- Erdos67.Split -/
section
open Finset Filter Topology Real Classical
noncomputable section
namespace E67
set_option maxHeartbeats 1000000

namespace Law
variable {Ω : Type*} (P : Law Ω) {α : Type} [Fintype α] {q n : ℕ}
def cond (X : Ω → α) (U : Ω → Fin q) (u : Fin q) (x : α) :=
  P.prob (join X U) (x,u) * q

lemma cond_total (X : Ω → α) {U : Ω → Fin q}
    (hu : ∀ u, P.prob U u = 1/(q:ℝ)) (u : Fin q) :
    ∑ x, P.cond X U u x = 1 := by
  have hq : (q:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (Nat.zero_lt_of_lt u.isLt))
  simp only [cond,←sum_mul,P.snd,hu,div_mul_cancel₀ _ hq]

lemma cond_H (X : Ω → α) (U : Ω → Fin q) :
    ∑ u, (1/(q:ℝ)) * (-(∑ x, P.cond X U u x * log (P.cond X U u x))) =
      P.H (join X U) - log q := by
  have hl (u : Fin q) (x : α) :
      1/(q:ℝ) * (P.cond X U u x * log (P.cond X U u x)) =
        P.prob (join X U) (x,u) * log (P.prob (join X U) (x,u)) +
          P.prob (join X U) (x,u) * log q := by
    have hq : (q:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (Nat.zero_lt_of_lt u.isLt))
    unfold cond
    by_cases h : P.prob (join X U) (x,u) = 0
    · simp [h]
    rw [Real.log_mul h hq]
    field_simp
  have h1 := P.total (join X U)
  rw [Fintype.sum_prod_type] at h1
  simp only [mul_neg,mul_sum,hl,sum_neg_distrib,sum_add_distrib,←sum_mul]
  unfold H
  rw [sum_comm, sum_comm (f:=fun u x => P.prob (join X U) (x,u)),h1,Fintype.sum_prod_type]
  ring

variable (X Y : Ω → Fin n) {U : Ω → Fin q} (hu : ∀ u, P.prob U u = 1/(q:ℝ))

def halves (U : Ω → Fin q) (hu : ∀ u, P.prob U u = 1/(q:ℝ)) (u : Fin q) : Halves where
  n := n
  J := P.cond (join X Y) U u
  nn := fun _ => mul_nonneg (P.pos _ _) (by positivity)
  prob := P.cond_total (join X Y) hu u

lemma halves_left (u : Fin q) (i : Fin n) :
    (P.halves X Y U hu u).left i = P.cond X U u i := by
  change ∑ j, P.cond (join X Y) U u (i,j) = _
  unfold cond
  rw [←sum_mul,←P.fst (join X U) Y (i,u)]
  congr 1
  apply sum_congr rfl
  intro j _
  simp [prob,join,and_assoc,and_comm]

lemma halves_right (u : Fin q) (j : Fin n) :
    (P.halves X Y U hu u).right j = P.cond Y U u j := by
  change ∑ i, P.cond (join X Y) U u (i,j) = _
  unfold cond
  rw [←sum_mul,←P.snd X (join Y U) (j,u)]
  congr 1
  apply sum_congr rfl
  intro i _
  simp [prob,join,and_assoc]

def split (U : Ω → Fin q) (hu : ∀ u, P.prob U u = 1/(q:ℝ))
    (hs : P.H (join X U) = P.H (join Y U)) :
    SplitLaw (P.H (join X U)-log q) (P.H (join (join X Y) U)-log q) where
  states := q
  mass := fun _ => 1/q
  nn := fun _ => by positivity
  D := P.halves X Y U hu
  left := by
    simp only [Halves.first]
    conv_lhs => enter [2,u,2,1,2,i]; rw [P.halves_left X Y hu u i]
    exact P.cond_H X U
  right := by
    simp only [Halves.second]
    conv_lhs => enter [2,u,2,1,2,i]; rw [P.halves_right X Y hu u i]
    rw [hs]
    exact P.cond_H Y U
  joint := P.cond_H (join X Y) U
end Law
end E67
end
end

/- Erdos67.Words -/
section
open Finset Filter Topology Real Classical
noncomputable section
namespace E67
set_option maxHeartbeats 1000000

open Law Clock
variable {Ω : Type*} {P : Clock Ω}
/-- A finite alphabet observation with the conditional two-point scaling law. -/
structure Letters {Ω : Type*} (P : Clock Ω) where
  α : Type
  finite : Fintype α
  X : ℕ → Ω → α
  shift : ∀ i j w, X i (P.T j w) = X (j+i) w
  v : α → ℝ
  B : ℝ
  bd : ∀ a, |v a| ≤ B
  scale : ∀ (p : ℕ) (hp : p.Prime) h, P.E (fun w =>
    if (P.R p hp.pos w).val = 0 then v (X 0 w) * v (X (p*h) w) else 0) =
    P.E (fun w => v (X 0 w)*v (X h w)) / p

attribute [instance] Letters.finite
namespace Letters
variable (Z : Letters P)
def a (h : ℕ) := P.E fun w => Z.v (Z.X 0 w) * Z.v (Z.X h w)
abbrev size (L : ℕ) := Fintype.card (Fin L → Z.α)
def word (L : ℕ) (w : Ω) : Fin (Z.size L) :=
  Fintype.equivFin _ (fun i : Fin L => Z.X i.val w)
lemma word_eq (L : ℕ) (x y : Ω) :
    Z.word L x = Z.word L y ↔ ∀ i < L, Z.X i x = Z.X i y := by
  rw [word,word,EmbeddingLike.apply_eq_iff_eq]
  constructor
  · intro he i hi
    exact congrFun he (⟨i,hi⟩ : Fin L)
  · intro he; exact funext fun i => he _ i.isLt

def entropy (L t : ℕ) := P.H (join (Z.word L) (P.U t)) - log (wheel t)
lemma entropy_pos (L t : ℕ) : 0 ≤ Z.entropy L t := by
  have h := P.excess (Z.word L) (P.U t)
  rw [P.entropy_uniform (P.U t) (P.uniform (wpos t))] at h
  exact h

lemma idle (L t : ℕ) (h : ¬t.Prime) : Z.entropy L t = Z.entropy L (t+1) := by
  have he : wheel (t+1) = wheel t := by unfold wheel; simp [prod_range_succ,h]
  let f (q : {d : ℕ // 0 < d}) := P.H (Law.join (Z.word L) (P.R q.val q.property)) - log q.val
  exact congrArg f (show (⟨wheel t,wpos t⟩ : {d : ℕ // 0 < d}) = ⟨wheel (t+1),wpos (t+1)⟩ from Subtype.ext he.symm)

lemma split_eq (L t : ℕ) :
    Z.entropy (L+L) t =
      P.H (join (join (Z.word L) (fun w => Z.word L (P.T L w))) (P.U t)) - log (wheel t) := by
  unfold entropy
  congr 1
  apply Law.same
  intro x y
  simp only [Law.join,Prod.mk.injEq,Z.word_eq,Z.shift]
  apply and_congr_left'
  constructor
  · intro h
    exact ⟨fun i hi => h i (by omega),fun i hi => h (L+i) (by omega)⟩
  · rintro ⟨h1,h2⟩ i hi
    by_cases he : i < L
    · exact h1 i he
    simpa only [Nat.add_sub_of_le (le_of_not_gt he)] using h2 (i-L) (by omega)

def length (h k : ℕ) := (h+1)*2^(k+1)
def split (h k t : ℕ) :
    SplitLaw (Z.entropy (length h k) t) (Z.entropy (length h (k+1)) t) := by
  have he : length h (k+1) = length h k + length h k := by
    unfold length; rw [pow_succ 2 (k+1),←mul_assoc,mul_two]
  rw [he,Z.split_eq]
  exact P.toLaw.split (Z.word (length h k))
    (fun w => Z.word (length h k) (P.T (length h k) w)) (P.U t) (P.uniform (wpos t))
      (P.joined_shift _ _ _)

abbrev rowCount (L p : ℕ) := Fintype.card (Fin (Z.size L) × Fin (wheel p))
def rows (L p : ℕ) (w : Ω) : Fin (Z.rowCount L p) :=
  Fintype.equivFin _ (Z.word L w,P.U p w)

lemma before (L p : ℕ) :
    P.H (join (Z.word L) (P.U p)) = P.H (Z.rows L p) := by
  apply Law.same
  intro x y
  simp only [rows,Law.join,EmbeddingLike.apply_eq_iff_eq]

lemma after (L p : ℕ) (hp : p.Prime) :
    P.H (join (Z.word L) (P.U (p+1))) =
      P.H (join (Z.rows L p) (P.R p hp.pos)) := by
  apply Law.same
  intro x y
  simp only [rows,Law.join,EmbeddingLike.apply_eq_iff_eq,Prod.mk.injEq,P.Ustep hp,and_assoc]

lemma fits {p k : ℕ} (hp : p ∈ band k) (h : ℕ) (j : Fin p) :
    j.val+p*h < length h k := by
  have h1 := (mem_Ico.mp (mem_filter.mp hp).1).2
  have h2 := Nat.mul_lt_mul_of_pos_left h1 (Nat.succ_pos h)
  rw [Nat.succ_mul,Nat.mul_comm h p] at h2
  exact lt_trans (show j.val+p*h < p*h+p by omega) h2

def decode {L p : ℕ} (x : Fin (Z.rowCount L p)) :=
  (Fintype.equivFin (Fin L → Z.α)).symm
    (((Fintype.equivFin (Fin (Z.size L) × Fin (wheel p))).symm x).1)

lemma decode_rows (L p : ℕ) (w : Ω) (i : Fin L) :
    Z.decode (L:=L) (p:=p) (Z.rows L p w) i = Z.X i.val w := by
  simp [decode,rows,word]

def stat {p k : ℕ} (hp : p ∈ band k) (h : ℕ)
    (x : Fin (Z.rowCount (length h k) p)) (j : Fin p) :=
  let f := Z.decode (L:=length h k) (p:=p) x
  Z.v (f ⟨j.val,by have := fits hp h j; omega⟩) * Z.v (f ⟨j.val+p*h,fits hp h j⟩)
lemma stat_rows {p k : ℕ} (hp : p ∈ band k) (h : ℕ) (w : Ω) (j : Fin p) :
    Z.stat hp h (Z.rows (length h k) p w) j =
      Z.v (Z.X j.val w) * Z.v (Z.X (j.val+p*h) w) := by
  simp only [stat,Z.decode_rows]
lemma mul_bd (i j : Z.α) : |Z.v i * Z.v j| ≤ Z.B^2 := by
  rw [abs_mul,pow_two]
  exact mul_le_mul (Z.bd i) (Z.bd j) (abs_nonneg _) ((abs_nonneg _).trans (Z.bd i))
end Letters
end E67
end
end

/- Erdos67.Finite -/
section
open Finset Filter Topology Real Classical
noncomputable section
namespace E67
set_option maxHeartbeats 1000000

open Law Clock
namespace Letters
variable {Ω : Type*} {P : Clock Ω} (Z : Letters P)
def pair (h k p : ℕ) (hp : p ∈ band k) : PairLaw p Z.B where
  rows := Z.rowCount (length h k) p
  P := P.prob (join (Z.rows (length h k) p) (P.R p (mem_filter.mp hp).2.pos))
  F := fun x => Z.stat hp h x.1 x.2
  nn := fun x => P.pos _ x
  prob := P.total _
  bounded := fun _ => Z.mul_bd _ _

lemma row_mass (h k p : ℕ) (hp : p ∈ band k)
    (x : Fin (Z.rowCount (length h k) p)) :
    (Z.pair h k p hp).row x = P.prob (Z.rows (length h k) p) x :=
  P.fst (Z.rows (length h k) p) (P.R p (mem_filter.mp hp).2.pos) x

lemma selected (h k p : ℕ) (hp : p ∈ band k) (j : Fin p) :
    (∑ i, (Z.pair h k p hp).P (i,j)*(Z.pair h k p hp).F (i,j)) = Z.a h / p := by
  have pr := (mem_filter.mp hp).2
  have h1 := P.column (Z.rows (length h k) p) (P.R p pr.pos) j
    (fun x => Z.stat hp h x j)
  refine h1.trans ?_
  let f := fun w => if (P.R p pr.pos w).val = 0 then Z.v (Z.X 0 w)*Z.v (Z.X (p*h) w) else 0
  have hb : ∃ B, ∀ w, |f w| ≤ B := by
    refine ⟨Z.B^2,fun w => ?_⟩
    unfold f
    split
    · exact Z.mul_bd _ _
    · rw [abs_zero];exact sq_nonneg _
  apply Eq.trans _ ((P.stationary j f hb).trans (Z.scale p pr h))
  congr 1
  funext w
  simp only [f,P.hit pr.pos j,Z.stat_rows,Z.shift,add_zero]

lemma ordinary (h k p : ℕ) (hp : p ∈ band k) (j : Fin p) :
    (∑ i, (Z.pair h k p hp).row i*(Z.pair h k p hp).F (i,j)) = Z.a (p*h) := by
  change ∑ i : Fin (Z.rowCount (length h k) p), (Z.pair h k p hp).row i * Z.stat hp h i j = _
  simp_rw [Z.row_mass h k p hp]
  rw [←P.integral (Z.rows (length h k) p) (fun x => Z.stat hp h x j)]
  apply Eq.trans _ (P.stationary j (fun w => Z.v (Z.X 0 w) * Z.v (Z.X (p*h) w))
    ⟨Z.B^2,fun _ => Z.mul_bd _ _⟩)
  simp only [Z.stat_rows,Z.shift,add_zero]

def reveals (h : ℕ) : Reveals Z.a h where
  B := Z.B
  H := fun k => Z.entropy (length h k)
  nn := fun _ => Z.entropy_pos _ _
  idle := fun _ _ _ hn => Z.idle _ _ hn
  split := fun k => Z.split h k (2^(k+1))
  law := Z.pair h
  selected := Z.selected h
  ordinary := Z.ordinary h
  entropies := by
    intro k p hp
    have pr := (mem_filter.mp hp).2
    refine ⟨log (wheel p),?_,?_⟩
    · rw [entropy,Z.before]
      change _ = -(∑ x : Fin (Z.rowCount (length h k) p),
        (Z.pair h k p hp).row x * log ((Z.pair h k p hp).row x)) - _
      simp only [Z.row_mass,H]
    · rw [entropy,Z.after _ _ pr,wstep pr,Nat.cast_mul,Real.log_mul]
      · rfl
      · exact_mod_cast (wpos p).ne'
      · exact_mod_cast pr.ne_zero

theorem good : GoodErrors Z.a := by
  apply good_of_reveals
  intro h _ δ hd
  exact ⟨Z.a, ⟨Z.reveals h⟩,fun _ => by simpa using hd.le⟩
end Letters
end E67
end
end

/- Erdos67.Quantize -/
section
open Finset Filter Topology Real Classical
noncomputable section
namespace E67
set_option maxHeartbeats 1000000

structure Grid where
  α : Type
  finite : Fintype α
  code : ℝ → α
  val : α → ℝ
  B : ℝ
  bd : ∀ i, |val i| ≤ B
attribute [instance] Grid.finite
def Grid.read (D : Grid) (x : ℝ) := D.val (D.code x)

lemma product_tail {ε x y : ℝ} (he : 0 < ε)
    (h : 1 + 1/ε < |x| ∨ 1 + 1/ε < |y|) :
    |x*y| ≤ ε*(1+x^4+y^4) := by
  have aux {u v : ℝ} (hl : 1+1/ε < |u|) (hv : |v| ≤ |u|) :
      |u| * |v| ≤ ε * u^4 := by
    have h1 : 1 < |u| := by linarith [show 0 < 1/ε by positivity]
    have h2 : 1 ≤ ε*|u| := by
      rw [mul_comm,←div_le_iff₀ he];linarith
    have h3 : 1 ≤ ε*u^2 := by
      have hl' : |u| ≤ u^2 := by nlinarith [sq_abs u]
      exact h2.trans (mul_le_mul_of_nonneg_left hl' he.le)
    calc
      _ ≤ |u| * |u| := mul_le_mul_of_nonneg_left hv (abs_nonneg _)
      _ = u^2 := by rw [←sq,sq_abs]
      _ ≤ u^2*(ε*u^2) := le_mul_of_one_le_right (sq_nonneg _) h3
      _ = _ := by ring
  rw [abs_mul]
  rcases le_total |x| |y| with hh|hh
  · rw [mul_comm]
    exact (aux (h.elim (fun h => h.trans_le hh) id) hh).trans
      (mul_le_mul_of_nonneg_left (by linarith [show 0 ≤ x^4 by positivity]) he.le)
  · exact (aux (h.elim id (fun h => h.trans_le hh)) hh).trans
      (mul_le_mul_of_nonneg_left (by linarith [show 0 ≤ y^4 by positivity]) he.le)

theorem grid_exists (ε : ℝ) (he : 0 < ε) :
    ∃ D : Grid, ∀ x y, |x*y - D.read x * D.read y| ≤ ε*(1+x^4+y^4) := by
  let B := 1+1/ε
  have hb : 0 < B := by unfold B; positivity
  let δ := ε/(2*B)
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨s,hs,hf,hcover⟩ := (isCompact_Icc (a:=-B) (b:=B)).finite_cover_balls hd
  have near (x : ℝ) (hx : |x| ≤ B) : ∃ z : s, |x-z.val| ≤ δ := by
    have ht := hcover (show x ∈ Set.Icc (-B) B from abs_le.mp hx)
    obtain ⟨z,hz⟩ := Set.mem_iUnion.mp ht
    obtain ⟨h,hz⟩ := Set.mem_iUnion.mp hz
    exact ⟨⟨z,h⟩, (show |x-z| < δ by simpa only [Metric.mem_ball,Real.dist_eq] using hz).le⟩
  letI : Fintype s := hf.fintype
  let code := fun x : ℝ => if h : |x| ≤ B then some (near x h).choose else none
  let v : Option s → ℝ := fun o => o.elim 0 Subtype.val
  have hv (i : Option s) : |v i| ≤ B := by
    cases i with
    | none => exact (abs_zero.trans_le hb.le)
    | some z => exact abs_le.mpr (hs z.property)
  let D : Grid := ⟨Option s,inferInstance,code,v,B,hv⟩
  have ha (x : ℝ) (hx : |x| ≤ B) : |x-D.read x| ≤ δ := by
    change |x - v (code x)| ≤ δ
    rw [show code x = some (near x hx).choose from dif_pos hx]
    exact (near x hx).choose_spec
  have hz (x : ℝ) (hx : ¬|x| ≤ B) : D.read x = 0 := by
    change v (code x) = 0
    rw [show code x = none from dif_neg hx]; rfl
  refine ⟨D,fun x y => ?_⟩
  by_cases hx : |x| ≤ B
  · by_cases hy : |y| ≤ B
    · calc
        _ = |(x-D.read x)*y + D.read x*(y-D.read y)| := by ring_nf
        _ ≤ |(x-D.read x)*y| + |D.read x*(y-D.read y)| := abs_add_le _ _
        _ ≤ δ*B + B*δ := by
          rw [abs_mul,abs_mul]
          exact add_le_add (mul_le_mul (ha x hx) hy (abs_nonneg _) hd.le)
            (mul_le_mul (D.bd (D.code x)) (ha y hy) (abs_nonneg _) hb.le)
        _ = ε := by unfold δ;field_simp;ring
        _ ≤ _ := le_mul_of_one_le_right he.le (by linarith [show 0 ≤ x^4 by positivity, show 0 ≤ y^4 by positivity])
    · rw [hz y hy,mul_zero,sub_zero];exact product_tail he (Or.inr (lt_of_not_ge hy))
  · rw [hz x hx,zero_mul,sub_zero];exact product_tail he (Or.inl (lt_of_not_ge hx))
end E67
end
end

/- Erdos67.Lemma3 -/
section
open Finset Filter Topology Real Classical
noncomputable section
namespace E67
set_option maxHeartbeats 1000000

variable {Ω ι : Type*}
/-- A finite sampling average, represented by its positive normalized
linear functional. No summability or measurability conditions are needed
when taking a finite average. -/
structure Average (Ω : Type*) where
  A : (Ω → ℝ) →ₗ[ℝ] ℝ
  norm : A (fun _ => 1) = 1
  mono : ∀ {f g : Ω → ℝ}, (∀ w, f w ≤ g w) → A f ≤ A g

def Bdd (f : Ω → ℝ) := ∃ C, ∀ w, |f w| ≤ C
def pairFn (X : ℕ → Ω → ℝ) (h : ℕ) := fun w => X 0 w * X h w

theorem Average.error (M : Average Ω) {X Y : Ω → ℝ}
    (hx : M.A (fun w => X w ^ 4) ≤ 3) (hy : M.A (fun w => Y w ^ 4) ≤ 3)
    {ε : ℝ} (he : 0 ≤ ε) (D : Grid)
    (hd : ∀ x y, |x*y - D.read x * D.read y| ≤ ε*(1+x^4+y^4)) :
    |M.A (fun w => X w * Y w) - M.A (fun w => D.read (X w)*D.read (Y w))| ≤ 7*ε := by
  let u := fun w => X w * Y w
  let v := fun w => D.read (X w)*D.read (Y w)
  let g := ε • ((fun _ : Ω => (1:ℝ)) + (fun w => X w ^ 4) + (fun w => Y w ^ 4))
  have hg : M.A g ≤ 7*ε := by
    unfold g
    rw [map_smul,map_add,map_add,M.norm,smul_eq_mul]
    nlinarith
  have hh : M.A (u - v) ≤ M.A g := M.mono (fun w => (abs_le.mp (hd (X w) (Y w))).2)
  have hl : M.A (-g) ≤ M.A (u - v) := M.mono (fun w => (abs_le.mp (hd (X w) (Y w))).1)
  rw [map_sub] at hh hl
  rw [map_neg] at hl
  exact abs_le.mpr ⟨(neg_le_neg hg).trans hl,hh.trans hg⟩

/-- Data from the sampling limit. The scaling identity is required only for
bounded transformations. The moment assumptions concern the unquantized
observations. -/
structure LimitProcess (P : Clock Ω) (F : Filter ι) (c : ℕ → ℝ) where
  X : ℕ → Ω → ℝ
  shift : ∀ i j w, X i (P.T j w) = X (j+i) w
  scale : ∀ (p : ℕ) (hp : p.Prime) (h : ℕ) (f : ℝ → ℝ), Bdd f →
    P.E (fun w => if (P.R p hp.pos w).val = 0 then f (X 0 w)*f (X (p*h) w) else 0) =
      P.E (fun w => f (X 0 w)*f (X h w)) / p
  avg : ι → Average Ω
  limit : ∀ g : Ω → ℝ, Bdd g → Tendsto (fun i => (avg i).A g) F (𝓝 (P.E g))
  fourth : ∀ h, ∀ᶠ i in F, (avg i).A (fun w => (X h w)^4) ≤ 3
  corr : ∀ h, Tendsto (fun i => (avg i).A (pairFn X h)) F (𝓝 (c h))

namespace LimitProcess
variable {P : Clock Ω} {F : Filter ι} {c : ℕ → ℝ} (L : LimitProcess P F c)
def coded (D : Grid) : Letters P where
  α := D.α
  finite := D.finite
  X := fun i w => D.code (L.X i w)
  shift := fun i j w => congrArg D.code (L.shift i j w)
  v := D.val
  B := D.B
  bd := D.bd
  scale := fun p hp h => L.scale p hp h D.read ⟨D.B,fun x => D.bd (D.code x)⟩

include L in
theorem approx [F.NeBot] (δ : ℝ) (hd : 0 < δ) :
    ∃ Z : Letters P, ∀ h, |c h - Z.a h| ≤ δ := by
  obtain ⟨D,hD⟩ := grid_exists (δ/7) (by positivity)
  let Z := L.coded D
  refine ⟨Z,fun h => ?_⟩
  let g := fun w => D.read (L.X 0 w)*D.read (L.X h w)
  have bg : Bdd g := ⟨Z.B^2,fun w => Z.mul_bd (Z.X 0 w) (Z.X h w)⟩
  change |c h - P.E g| ≤ δ
  apply le_of_tendsto (((L.corr h).sub (L.limit g bg)).abs)
  filter_upwards [L.fourth 0,L.fourth h] with i hi hj
  exact ((L.avg i).error (X:=L.X 0) (Y:=L.X h) hi hj (by positivity : 0 ≤ δ/7) D hD).trans
    (le_of_eq (by ring))

theorem arrays [F.NeBot] (L : LimitProcess P F c) :
    ∀ h : ℕ, 0 < h → ∀ δ : ℝ, 0 < δ →
      ∃ a : ℕ → ℝ, Nonempty (Reveals a h) ∧ ∀ n, |c n-a n| ≤ δ := by
  intro h _ δ hd
  obtain ⟨Z,hZ⟩ := L.approx δ hd
  exact ⟨Z.a,⟨Z.reveals h⟩,hZ⟩
end LimitProcess

/-- Lemma 3 in the sampling-limit formulation. -/
theorem lemma3 {P : Clock Ω} {F : Filter ι} [F.NeBot] {c : ℕ → ℝ}
    (L : LimitProcess P F c) (h : ℕ) (hh : 0 < h) (ε : ℝ) (he : 0 < ε) :
    Summable (fun p : ℕ => if p.Prime ∧ ε < |c (p*h)-c h| then (1:ℝ)/p else 0) :=
  good_of_reveals c L.arrays h hh ε he
#print axioms E67.lemma3
end E67
end
end

/- Erdos67.Limits -/
section
open Finset Filter Topology Real Classical
noncomputable section
namespace E67
set_option maxHeartbeats 1000000

variable {Ω ι : Type*}
namespace Average
variable (M : Average Ω)
lemma const (c : ℝ) : M.A (fun _ => c) = c := by
  have e : (fun _ : Ω => c) = c • (fun _ : Ω => (1:ℝ)) := by ext; simp
  rw [e,map_smul,M.norm,smul_eq_mul,mul_one]

lemma abs_le_of {f : Ω → ℝ} {C : ℝ} (hf : ∀ w, |f w| ≤ C) : |M.A f| ≤ C := by
  have l : M.A (fun _ => -C) ≤ M.A f := M.mono fun w => (abs_le.mp (hf w)).1
  have r : M.A f ≤ M.A (fun _ => C) := M.mono fun w => (abs_le.mp (hf w)).2
  rw [M.const] at l r
  exact abs_le.mpr ⟨l,r⟩

lemma push {α : Type} [Fintype α] (X : Ω → α) (f : α → ℝ) :
    M.A (fun w => f (X w)) =
      ∑ i, M.A (fun w => if X w = i then 1 else 0) * f i := by
  have eq : (fun w => f (X w)) =
      ∑ i, (f i) • (fun w => if X w = i then (1:ℝ) else 0) := by
    ext w
    simp [sum_apply,mul_ite]
  rw [eq,map_sum]
  apply sum_congr rfl
  intro i _
  rw [map_smul,smul_eq_mul,mul_comm]
end Average

lemma ulconverges (U : Ultrafilter ι) {f : ι → ℝ} {C : ℝ}
    (hf : ∀ᶠ i in (U : Filter ι), |f i| ≤ C) :
    Tendsto f (U : Filter ι) (𝓝 (limUnder (U : Filter ι) f)) := by
  obtain ⟨x,_,hx⟩ := (isCompact_Icc (a := -C) (b := C)).ultrafilter_le_nhds
    (U.map f) (le_principal_iff.mpr (hf.mono fun _ h => abs_le.mp h))
  have hh : Tendsto f (U : Filter ι) (𝓝 x) := hx
  rwa [hh.limUnder_eq]

namespace Sampling
variable (U : Ultrafilter ι) (M : ι → Average Ω)
def expect (f : Ω → ℝ) := limUnder (U : Filter ι) (fun i => (M i).A f)
theorem converge (f : Ω → ℝ) (hf : Bdd f) :
    Tendsto (fun i => (M i).A f) (U : Filter ι) (𝓝 (expect U M f)) := by
  obtain ⟨C,hC⟩ := hf
  exact ulconverges U (C:=C) (Eventually.of_forall fun i => (M i).abs_le_of hC)

def law : Law Ω where
  E := expect U M
  one := by
    unfold expect
    simp_rw [Average.norm]
    exact tendsto_const_nhds.limUnder_eq
  nn := by
    intro s
    apply ge_of_tendsto (converge U M _ ⟨1,fun w => by split <;> norm_num⟩)
    apply Eventually.of_forall
    intro i
    conv_lhs => rw [← (M i).const 0]
    exact (M i).mono (fun w => by split <;> norm_num)
  push := by
    intro α inst X f
    obtain ⟨B,hB⟩ := (Set.finite_range (fun a => |f a|)).bddAbove
    have h := converge U M (fun w => f (X w)) ⟨B,fun w => hB ⟨X w,rfl⟩⟩
    simp_rw [Average.push _ X f] at h
    apply tendsto_nhds_unique h
    apply tendsto_finsetSum
    intro a _
    exact (converge U M _ ⟨1,fun w => by split <;> norm_num⟩).mul_const _
end Sampling
end E67
end
end

/- Erdos67.Exponent -/
section
open Finset Filter Topology Real Classical
noncomputable section
namespace E67
set_option maxHeartbeats 1000000

namespace Average
variable {α Ω : Type*}
def blend [Fintype α] (a : α → ℝ) (ha : ∀ i, 0 ≤ a i)
    (hs : ∑ i, a i = 1) (M : α → Average Ω) : Average Ω where
  A := {
    toFun := fun f => ∑ i, a i * (M i).A f
    map_add' := by intros; simp [mul_add,sum_add_distrib]
    map_smul' := by
      intros
      simp only [map_smul,RingHom.id_apply,smul_eq_mul,mul_sum]
      apply sum_congr rfl
      intros
      ring }
  norm := by simpa [Average.norm] using hs
  mono := by
    intro f g h
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ((M i).mono h) (ha i)

def point (w : Ω) : Average Ω where
  A := LinearMap.proj w
  norm := rfl
  mono := fun h => h w

def uniform (α : Type*) [Fintype α] [Nonempty α] : Average α :=
  blend (fun _ => 1 / (Fintype.card α : ℝ)) (by intros; positivity)
    (by simp [Fintype.card_ne_zero]) point

lemma uniform_apply [Fintype α] [Nonempty α] (f : α → ℝ) :
    (uniform α).A f = (∑ a, f a) / (Fintype.card α : ℝ) := by
  change (∑ a, 1 / (Fintype.card α : ℝ) * f a) = _
  rw [← mul_sum]
  ring

lemma diff (M : Average Ω) {f g : Ω → ℝ} {C : ℝ}
    (h : ∀ w, |f w - g w| ≤ C) : |M.A f - M.A g| ≤ C := by
  rw [← map_sub]
  exact M.abs_le_of h
end Average

abbrev Cube (m : ℕ) := Fin (m+1) → Fin (m+1)
def prime := Nat.nth Nat.Prime
lemma prime_pos (i : ℕ) : (prime i).Prime := Nat.nth_mem_of_infinite Nat.infinite_setOf_prime _
def dilation {m : ℕ} (e : Cube m) := ∏ j : Fin (m+1), (prime j) ^ (e j).val
lemma dil_pos {m : ℕ} (e : Cube m) : 0 < dilation e :=
  prod_pos fun i _ => pow_pos (prime_pos i).pos _
namespace Cube
variable {m : ℕ}
def spin (j k : Fin (m+1)) : Equiv.Perm (Cube m) :=
  Equiv.addRight (fun i => if i = j then k else 0)

lemma spin_j (j k : Fin (m+1)) (e : Cube m) : spin j k e j = e j + k := by
  simp [spin]
lemma preserve (j k : Fin (m+1)) (f : Cube m → ℝ) :
    (Average.uniform (Cube m)).A (fun e => f (spin j k e)) = (Average.uniform (Cube m)).A f := by
  rw [Average.uniform_apply,Average.uniform_apply,Equiv.sum_comp (spin j k) f]
lemma marginal (j r : Fin (m+1)) :
    (Average.uniform (Cube m)).A (fun e => if e j = r then 1 else 0) = 1 / (m+1:ℝ) := by
  let M := Average.uniform (Cube m)
  let a := fun t => M.A (fun e => if e j = t then 1 else 0)
  have he (t : Fin (m+1)) : a t = a r := by
    unfold a M
    rw [← preserve j (r-t) (fun e => if e j = r then 1 else 0)]
    simp_rw [spin_j]
    have hn (e : Cube m) : e j + (r-t) = r ↔ e j = t := by
      rw [← add_sub_assoc,sub_eq_iff_eq_add,add_comm r t,add_left_inj]
    simp_rw [hn]
  have hs : 1 = ∑ t : Fin (m+1), a t := by
    unfold a
    rw [← map_sum]
    have h : (∑ t : Fin (m+1), (fun e : Cube m => if e j = t then (1:ℝ) else 0)) = (fun _ => 1) := by
      ext e
      simp [sum_apply]
    rw [h,M.norm]
  simp only [he,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] at hs
  rw [eq_div_iff (by positivity),mul_comm]
  exact hs.symm

lemma dil_spin (j : Fin (m+1)) (e : Cube m) (he : e j ≠ Fin.last m) :
    dilation (spin j 1 e) = dilation e * prime j := by
  have hx : (∏ i : Fin (m+1), if i = j then prime i else 1) = prime j := by simp
  unfold dilation
  conv_rhs => rhs; rw [← hx]
  rw [← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  by_cases hi : i = j
  · subst i
    simp [spin_j,Fin.val_add_one,he,pow_succ]
  · simp [spin,hi]


lemma translate (j : Fin (m+1)) (f : ℕ → ℝ) {B : ℝ} (hb : ∀ d, |f d| ≤ B) :
    |(Average.uniform (Cube m)).A (fun e => f (dilation e * prime j)) -
      (Average.uniform (Cube m)).A (fun e => f (dilation e))| ≤ 2*B / (m+1:ℝ) := by
  let M := Average.uniform (Cube m)
  let I := fun e : Cube m => if e j = Fin.last m then (1:ℝ) else 0
  let u := fun e : Cube m => f (dilation e * prime j)
  let v := fun e : Cube m => f (dilation (spin j 1 e))
  have hv : M.A v = M.A (fun e => f (dilation e)) :=
    preserve j 1 (fun e => f (dilation e))
  have hi (e : Cube m) : |(u - v) e| ≤ ((2*B) • I) e := by
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,u,v,I]
    split
    · rw [mul_one,two_mul]
      exact (abs_sub _ _).trans (add_le_add (hb _) (hb _))
    · rename_i he
      rw [dil_spin j e he,sub_self,abs_zero,mul_zero]
  have h₁ := M.mono (f:= -((2*B) • I)) (g:=u-v) (fun e => (abs_le.mp (hi e)).1)
  have h₂ := M.mono (f:=u-v) (g:=(2*B) • I) (fun e => (abs_le.mp (hi e)).2)
  rw [map_neg] at h₁
  have hh : M.A ((2*B) • I) = 2*B / (m+1:ℝ) := by
    rw [map_smul,smul_eq_mul,show M.A I = _ from marginal j (Fin.last m)]
    ring
  rw [map_sub,hv,hh] at h₁ h₂
  exact abs_le.mpr ⟨h₁,h₂⟩
end Cube
end E67
end
end

/- Erdos67.Signs -/
section
open Finset Filter Topology Real Classical
noncomputable section
namespace E67
set_option maxHeartbeats 1000000

abbrev Path := ℕ → ℝ
namespace Signs

/-- Add a new independent symmetric sign times a deterministic coordinate. -/
def toss (M : Average Path) (a : Path) : Average Path where
  A := {
    toFun := fun f => M.A (fun t => (f (t+a) + f (t-a))/2)
    map_add' := by
      intro f g
      rw [← map_add]
      apply congrArg M.A
      ext
      simp only [Pi.add_apply]
      ring
    map_smul' := by
      intro r f
      rw [RingHom.id_apply,← map_smul]
      apply congrArg M.A
      ext
      simp only [Pi.smul_apply,smul_eq_mul]
      ring }
  norm := by norm_num [M.const]
  mono := by
    intro f g h
    exact M.mono fun t => div_le_div_of_nonneg_right (add_le_add (h _) (h _)) (by norm_num)

lemma toss_cross (M : Average Path) (a : Path) (x y : ℕ) :
    (toss M a).A (fun t => t x * t y) = M.A (fun t => t x * t y) + a x * a y := by
  have e : (fun t : Path => ((t+a) x * (t+a) y + (t-a) x * (t-a) y)/2) =
      (fun t : Path => t x * t y) + (fun _ => a x * a y) := by
    ext
    simp only [Pi.add_apply,Pi.sub_apply]
    ring
  exact (congrArg M.A e).trans (by rw [map_add,M.const])

lemma toss_four (M : Average Path) (a : Path) (x : ℕ) :
    (toss M a).A (fun t => t x ^ 4) =
      M.A (fun t => t x ^ 4) + (6*a x^2) * M.A (fun t => t x * t x) + a x^4 := by
  have e : (fun t : Path => ((t+a) x ^ 4 + (t-a) x ^ 4)/2) =
      (fun t : Path => t x ^ 4) + (6*a x^2) • (fun t : Path => t x*t x) + (fun _ => a x^4) := by
    ext
    simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    ring
  exact (congrArg M.A e).trans (by rw [map_add,map_add,map_smul,smul_eq_mul,M.const])

lemma finite {ι : Type*} (r : ι → Path) (s : Finset ι) :
    ∃ M : Average Path,
      (∀ x y, M.A (fun t => t x * t y) = ∑ i ∈ s, r i x * r i y) ∧
      (∀ x, M.A (fun t => t x ^ 4) ≤ 3 * (∑ i ∈ s, r i x * r i x)^2) := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨Average.point 0, fun x y => ?_, fun x => ?_⟩
    · change (0:ℝ)*0 = _
      simp
    · change (0:ℝ)^4 ≤ _
      simp
  | @insert i s hi ih =>
    obtain ⟨M,hM,h4⟩ := ih
    refine ⟨toss M (r i),fun x y => ?_,fun x => ?_⟩
    · rw [toss_cross,hM,sum_insert hi,add_comm]
    · rw [toss_four,hM,sum_insert hi]
      linarith [h4 x,show 0 ≤ r i x ^ 4 from by positivity]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
lemma project (u : ℕ → E) (s : Finset ℕ) :
    ∃ M : Average Path,
      (∀ x ∈ s, ∀ y ∈ s, M.A (fun t => t x * t y) = inner ℝ (u x) (u y)) ∧
      (∀ x ∈ s, M.A (fun t => t x ^ 4) ≤ 3 * (‖u x‖ ^ 2)^2) := by
  let V := Submodule.span ℝ (u '' (s : Set ℕ))
  letI : FiniteDimensional ℝ V := FiniteDimensional.span_of_finite ℝ (s.finite_toSet.image u)
  let v : ℕ → V := fun x => if h : x ∈ s then
    ⟨u x, Submodule.subset_span ⟨x,h,rfl⟩⟩ else 0
  have hv (x) (hx : x ∈ s) : (v x : E) = u x := by simp [v,hx]
  let b := stdOrthonormalBasis ℝ V
  let r := fun i x => inner ℝ (b i) (v x)
  obtain ⟨M,hM,h4⟩ := finite r univ
  have cov (x) (hx : x ∈ s) (y) (hy : y ∈ s) :
      ∑ i, r i x * r i y = inner ℝ (u x) (u y) := by
    unfold r
    calc
      _ = ∑ i, inner ℝ (v x) (b i) * inner ℝ (b i) (v y) := by
        apply sum_congr rfl
        intro i _
        rw [real_inner_comm (v x)]
      _ = _ := by rw [b.sum_inner_mul_inner, V.coe_inner,hv x hx,hv y hy]
  refine ⟨M,fun x hx y hy => (hM x y).trans (cov x hx y hy),fun x hx => ?_⟩
  have h := h4 x
  rwa [cov x hx x hx,real_inner_self_eq_norm_sq] at h
end Signs
end E67
end
end

/- Erdos67.Harmonic -/
section
open Finset Filter Topology Real Classical
noncomputable section
namespace E67
set_option maxHeartbeats 1000000

namespace Harm
/-- Unnormalized harmonic sum, with actual start n = k+1. -/
def S (N : ℕ) (f : ℕ → ℝ) : ℝ := ∑ k ∈ range N, f (k+1)/((k:ℝ)+1)
def J (N : ℕ) := S N (fun _ => 1)
theorem diverges : Tendsto J atTop atTop :=
  Real.tendsto_sum_range_one_div_nat_succ_atTop

lemma pos (m : ℕ) : 0 < J (m+1) :=
  sum_pos (fun i _ => by positivity) (nonempty_range_iff.mpr (by omega))

lemma shift (N : ℕ) (f : ℕ → ℝ) {B : ℝ} (hb : ∀ k, |f k| ≤ B) :
    |S N (fun n => f (n+1)) - S N f| ≤ 2 * B := by
  let D := fun n => S n (fun i => f (i+1)) - S n f
  have aux (n : ℕ) : |D n - f (n+1) / (n+1:ℝ)| ≤ B * (2 - 1/(n+1:ℝ)) := by
    induction n with
    | zero => norm_num [D,S];exact hb 1
    | succ n ih =>
      let r := 1/(n+1:ℝ) - 1/(↑(n+1:ℕ)+1:ℝ)
      have hr : 0 ≤ r := by
        apply sub_nonneg.mpr
        apply one_div_le_one_div_of_le (by positivity)
        push_cast
        linarith
      have eq : D (n+1) - f (n+1+1) / (↑(n+1:ℕ)+1:ℝ) =
          D n - f (n+1) / (n+1:ℝ) + f (n+1+1)*r := by
        simp only [D,S,sum_range_succ,r]
        ring
      rw [eq]
      apply (abs_add_le _ _).trans
      rw [abs_mul,abs_of_nonneg hr]
      apply (add_le_add ih (mul_le_mul_of_nonneg_right (hb _) hr)).trans
      unfold r
      exact le_of_eq (by ring)
  have h := abs_add_le (D N - f (N+1) / (N+1:ℝ)) (f (N+1) / (N+1:ℝ))
  rw [sub_add_cancel,abs_div,abs_of_pos (by positivity : 0 < (N+1:ℝ))] at h
  apply h.trans
  apply (add_le_add (aux N) (div_le_div_of_nonneg_right (hb _) (by positivity))).trans
  exact le_of_eq (by ring)

lemma tail (N q : ℕ) (hq : 0 < q) (f : ℕ → ℝ) {B : ℝ} (hb : ∀ k, |f k| ≤ B) :
    |S N f - S (N/q) f| ≤ q * B := by
  let k := N/q
  have hk : k ≤ N := Nat.div_le_self _ _
  have hqk : N < (k+1)*q := (Nat.div_lt_iff_lt_mul hq).mp (lt_add_one k)
  have hB := (abs_nonneg _).trans (hb 0)
  have hsum : S N f = S k f + ∑ i ∈ range (N-k), f (k+i+1)/(↑(k+i:ℕ)+1:ℝ) := by
    unfold S
    exact (congrArg (fun n => ∑ i ∈ range n, f (i+1)/(i+1:ℝ))
      (Nat.add_sub_of_le hk).symm).trans (sum_range_add _ k (N-k))
  rw [hsum, add_sub_cancel_left]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _i ∈ range (N-k), B/(k+1:ℝ) := by
      apply sum_le_sum
      intro i _
      rw [abs_div,abs_of_pos (by positivity : 0 < (↑(k+i:ℕ)+1:ℝ))]
      apply (div_le_div_of_nonneg_right (hb _) (by positivity)).trans
      exact div_le_div_of_nonneg_left hB (by positivity) (by push_cast; linarith)
    _ ≤ (N:ℝ)*(B/(k+1:ℝ)) := by
      rw [sum_const,card_range,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le N k) (by positivity)
    _ ≤ _ := by
      have h : (N:ℝ) ≤ (k+1:ℝ)*q := by exact_mod_cast hqk.le
      apply (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ B/(k+1:ℝ))).trans
      exact le_of_eq (by field_simp)


lemma restricted (N q : ℕ) (hq : 0 < q) (f : ℕ → ℝ) :
    S N (fun n => if q ∣ n then f (n/q) else 0) = S (N/q) f / q := by
  unfold S
  simp only [ite_div,zero_div,← sum_filter,sum_div]
  symm
  have plus (k : ℕ) : (k+1)*q - 1 + 1 = (k+1)*q :=
    Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos _) hq)
  apply sum_bij' (fun k _ => (k+1)*q-1) (fun i _ => (i+1)/q-1)
  · intro k hk
    have hn : (k+1)*q ≤ N := (Nat.le_div_iff_mul_le hq).mp (mem_range.mp hk : k+1 ≤ N/q)
    exact mem_filter.mpr ⟨mem_range.mpr (by have := plus k; omega),by rw [plus]; simp⟩
  · intro i hi
    obtain ⟨hi,hd⟩ := mem_filter.mp hi
    have h : 0 < (i+1)/q := Nat.div_pos (Nat.le_of_dvd (by omega) hd) hq
    have e := Nat.div_le_div_right (show i+1 ≤ N from mem_range.mp hi) (c := q)
    exact mem_range.mpr (by omega)
  · intro k _
    rw [plus,Nat.mul_div_cancel _ hq,Nat.add_sub_cancel]
  · intro i hi
    have hd := (mem_filter.mp hi).2
    have h : 0 < (i+1)/q := Nat.div_pos (Nat.le_of_dvd (by omega) hd) hq
    rw [Nat.sub_add_cancel h, Nat.div_mul_cancel hd,Nat.add_sub_cancel]
  · intro k _
    rw [plus,Nat.mul_div_cancel _ hq,← Nat.cast_add_one ((k+1)*q-1),plus,Nat.cast_mul,Nat.cast_add_one]
    field_simp

lemma res_error (N q : ℕ) (hq : 0 < q) (f : ℕ → ℝ) {B : ℝ} (hb : ∀ k, |f k| ≤ B) :
    |S N (fun n => if q ∣ n then f (n/q) else 0) - S N f / q| ≤ B := by
  rw [restricted _ _ hq,← sub_div,abs_div,abs_sub_comm,
    abs_of_pos (by positivity : 0 < (q:ℝ)),div_le_iff₀ (by positivity),mul_comm]
  exact tail N q hq f hb
end Harm
end E67
end
end

/- Erdos67.Trials -/
section
open Finset Filter Topology Real Classical
noncomputable section
namespace E67
set_option maxHeartbeats 1000000

variable {τ Ω β : Type*}
namespace Average
def bind (M : Average Ω) (N : Ω → Average β) : Average β where
  A := {
    toFun := fun f => M.A (fun x => (N x).A f)
    map_add' := by intros; simp only [map_add];exact map_add M.A _ _
    map_smul' := by intros; simp only [map_smul,RingHom.id_apply];exact map_smul M.A _ _ }
  norm := by simp [Average.norm]
  mono := fun h => M.mono (fun x => (N x).mono h)
def image (M : Average Ω) (i : Ω → β) := M.bind fun w => point (i w)
lemma image_apply (M : Average Ω) (i : Ω → β) (f : β → ℝ) :
    (M.image i).A f = M.A (fun w => f (i w)) := rfl
end Average

structure Trial (τ : Type*) where
  d : ℕ
  n : ℕ
  t : τ
namespace Trial
def add (i : ℕ) (w : Trial τ) : Trial τ := ⟨w.d,w.n+i,w.t⟩
def mul (q : ℕ) (w : Trial τ) : Trial τ := ⟨w.d*q,w.n,w.t⟩
def select (q : ℕ) (f : Trial τ → ℝ) (w : Trial τ) :=
  if q ∣ w.n then f ⟨w.d,w.n/q,w.t⟩ else 0

def start (m : ℕ) : Average (Fin (m+1)) :=
  Average.blend (fun i => (1 / ((i.val:ℝ)+1))/Harm.J (m+1))
    (fun i => div_nonneg (by positivity) (Harm.pos _).le)
    (by
      rw [← sum_div,Fin.sum_univ_eq_sum_range (fun i => (1:ℝ)/((i:ℝ)+1))]
      exact div_self (Harm.pos _).ne') Average.point

lemma start_sum (m : ℕ) (f : ℕ → ℝ) :
    (start m).A (fun i => f (i.val+1)) = Harm.S (m+1) f / Harm.J (m+1) := by
  change (∑ i : Fin (m+1), 1 / ((i.val:ℝ)+1) / Harm.J (m+1) * f (i.val+1)) = _
  rw [Fin.sum_univ_eq_sum_range (fun i => 1 / ((i:ℝ)+1) / Harm.J (m+1) * f (i+1))]
  unfold Harm.S
  rw [sum_div]
  apply sum_congr rfl
  intros
  ring

def inner (m : ℕ) (W : Average τ) (d : ℕ) : Average (Trial τ) :=
  (start m).bind fun i => W.image (fun t => ⟨d,i.val+1,t⟩)
def sample (m : ℕ) (W : Average τ) : Average (Trial τ) :=
  (Average.uniform (Cube m)).bind fun e => inner m W (dilation e)

lemma eval (m : ℕ) (W : Average τ) (f : Trial τ → ℝ) :
    (sample m W).A f =
      (Average.uniform (Cube m)).A (fun e => (inner m W (dilation e)).A f) := rfl
lemma inside (m : ℕ) (W : Average τ) (d : ℕ) (f : Trial τ → ℝ) :
    (inner m W d).A f =
      Harm.S (m+1) (fun n => W.A (fun t => f ⟨d,n,t⟩)) / Harm.J (m+1) :=
  start_sum m (fun n => W.A (fun t => f ⟨d,n,t⟩))

lemma shift_error (m : ℕ) (W : Average τ) (f : Trial τ → ℝ) {B : ℝ} (hb : ∀ w, |f w| ≤ B) :
    |(sample m W).A (f ∘ add 1) - (sample m W).A f| ≤ 2 * B / Harm.J (m+1) := by
  rw [eval,eval]
  apply Average.diff
  intro e
  rw [inside,inside,← sub_div,abs_div,abs_of_pos (Harm.pos _)]
  apply div_le_div_of_nonneg_right _ (Harm.pos _).le
  exact Harm.shift _ (fun n => W.A (fun t => f ⟨dilation e,n,t⟩)) (fun _ => W.abs_le_of fun _ => hb _)

lemma sel_error (m : ℕ) (W : Average τ) (f : Trial τ → ℝ) {B : ℝ} (hb : ∀ w, |f w| ≤ B)
    (q : ℕ) (hq : 0 < q) :
    |(sample m W).A (select q f) - (sample m W).A f / q| ≤ B / Harm.J (m+1) := by
  have aux (d n : ℕ) :
      W.A (fun t => select q f ⟨d,n,t⟩) = if q ∣ n then W.A (fun t => f ⟨d,n/q,t⟩) else 0 := by
    by_cases hn : q ∣ n
    · simp [select,hn]
    · simp [select,hn,W.const]
  rw [eval,eval,div_eq_inv_mul _ (q:ℝ),← smul_eq_mul,← map_smul]
  apply Average.diff
  intro e
  simp only [Pi.smul_apply,smul_eq_mul,← div_eq_inv_mul,inside,aux]
  rw [div_right_comm _ (Harm.J _),← sub_div,abs_div,abs_of_pos (Harm.pos _)]
  apply div_le_div_of_nonneg_right _ (Harm.pos _).le
  exact Harm.res_error _ _ hq (fun n => W.A (fun t => f ⟨dilation e,n,t⟩))
    (fun _ => W.abs_le_of fun _ => hb _)

lemma mul_error (m : ℕ) (W : Average τ) (f : Trial τ → ℝ) {B : ℝ} (hb : ∀ w, |f w| ≤ B)
    (j : Fin (m+1)) :
    |(sample m W).A (f ∘ mul (prime j)) - (sample m W).A f| ≤ 2 * B / (m+1:ℝ) :=
  Cube.translate j (fun d => (inner m W d).A f) (fun _ => Average.abs_le_of _ hb)


lemma box_mass (m : ℕ) :
    ∑ y, wt m y = (Fintype.card (Cube m) : ℝ) * Harm.J (m+1) := by
  rw [Fintype.sum_prod_type]
  simp only [wt,Fin.sum_univ_eq_sum_range (fun i => (1:ℝ)/((i:ℝ)+1)) (m+1),sum_const,
    card_univ,nsmul_eq_mul]
  rfl

lemma to_box (m : ℕ) (W : Average τ) (f : Trial τ → ℝ) :
    (sample m W).A f = ∑ x : Box m, mass m x *
      W.A (fun t => f ⟨step prime m x,x.2.val+1,t⟩) := by
  rw [eval, Average.uniform_apply,sum_div,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro e _
  change (∑ i : Fin (m+1), 1 / ((i.val:ℝ)+1) / Harm.J (m+1) *
    W.A (fun t => f ⟨dilation e,i.val+1,t⟩)) / _ = _
  rw [sum_div]
  apply sum_congr rfl
  intro i _
  rw [mass,box_mass]
  unfold wt step dilation
  dsimp only
  have h := Harm.pos m
  field_simp
end Trial
end E67
end
end

/- Erdos67.Experiment -/
section
open Finset Filter Topology Real Classical
noncomputable section
namespace E67
set_option maxHeartbeats 1000000

variable {τ : Type*}

structure Experiment (τ : Type*) where
  U : Ultrafilter ℕ
  large : (U : Filter ℕ) ≤ atTop
  W : ℕ → Average τ

namespace Experiment
open Trial
variable (A : Experiment τ)
def M (m : ℕ) := sample m (A.W m)
def E := Sampling.expect A.U A.M

lemma conv (f : Trial τ → ℝ) (hf : Bdd f) :
    Tendsto (fun m => (A.M m).A f) (A.U : Filter ℕ) (𝓝 (A.E f)) :=
  Sampling.converge _ _ _ hf

lemma align {ι : Type*} {F : Filter ι} [F.NeBot] {x y z : ι → ℝ} {a b : ℝ}
    (hx : Tendsto x F (𝓝 a)) (hy : Tendsto y F (𝓝 b)) (hz : Tendsto z F (𝓝 0))
    (he : ∀ᶠ m in F, |x m - y m| ≤ z m) : a = b :=
  sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm (le_of_tendsto_of_tendsto ((hx.sub hy).abs) hz he)
    (abs_nonneg _)))

lemma shift_one (f : Trial τ → ℝ) (hf : Bdd f) : A.E (f ∘ add 1) = A.E f := by
  obtain ⟨B,hB⟩ := hf
  have hJ : Tendsto (fun m : ℕ => Harm.J (m+1)) (A.U : Filter ℕ) atTop :=
    (Harm.diverges.comp (tendsto_add_atTop_nat 1)).mono_left A.large
  exact align (A.conv _ ⟨B,fun _ => hB _⟩) (A.conv _ ⟨B,hB⟩) (hJ.const_div_atTop (2*B))
    (Eventually.of_forall fun m => shift_error m (A.W m) f hB)

lemma shifts (i : ℕ) (f : Trial τ → ℝ) (hf : Bdd f) : A.E (f ∘ add i) = A.E f := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have e : f ∘ add (i+1) = (f ∘ add i) ∘ add 1 := by
      ext w
      simp [Function.comp,add,Nat.add_assoc,add_comm i]
    obtain ⟨B,hB⟩ := hf
    rw [e,A.shift_one (f ∘ add i) ⟨B,fun _ => hB _⟩,ih]

lemma scale_prime (p : ℕ) (hp : p.Prime) (f : Trial τ → ℝ) (hf : Bdd f) :
    A.E (f ∘ mul p) = A.E f := by
  obtain ⟨B,hB⟩ := hf
  have hT : Tendsto (fun m : ℕ => (m:ℝ)+1) (A.U : Filter ℕ) atTop := by
    simpa only [Function.comp_def,Nat.cast_add,Nat.cast_one] using
      ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp (tendsto_add_atTop_nat 1)).mono_left A.large
  apply align (A.conv _ ⟨B,fun _ => hB _⟩) (A.conv _ ⟨B,hB⟩) (hT.const_div_atTop (2*B))
  apply A.large
  filter_upwards [eventually_ge_atTop (Nat.count Nat.Prime p)] with m hm
  let j : Fin (m+1) := ⟨Nat.count Nat.Prime p,by omega⟩
  have hj : prime j = p := Nat.nth_count hp
  exact hj ▸ mul_error m (A.W m) f hB j

lemma scale (q : ℕ) (hq : 0 < q) (f : Trial τ → ℝ) (hf : Bdd f) :
    A.E (f ∘ mul q) = A.E f := by
  induction q using Nat.recOnMul generalizing f with
  | zero => omega
  | one =>
    have e : f ∘ mul 1 = f := by ext w; simp [Function.comp,mul]
    rw [e]
  | prime q hp => exact A.scale_prime q hp f hf
  | mul q d ih id =>
    have e : f ∘ mul (q*d) = (f ∘ mul d) ∘ mul q := by
      ext w
      simp [Function.comp,mul,mul_assoc]
    obtain ⟨B,hB⟩ := hf
    have hd : 0 < d := Nat.pos_of_ne_zero (by intro h; simp [h] at hq)
    have hq : 0 < q := Nat.pos_of_ne_zero (by intro h; simp [h] at hq)
    rw [e,ih hq (f ∘ mul d) ⟨B,fun _ => hB _⟩,id hd f ⟨B,hB⟩]

lemma selected (q : ℕ) (hq : 0 < q) (f : Trial τ → ℝ) (hf : Bdd f) :
    A.E (select q f) = A.E f / q := by
  obtain ⟨B,hB⟩ := hf
  have hJ : Tendsto (fun m : ℕ => Harm.J (m+1)) (A.U : Filter ℕ) atTop :=
    (Harm.diverges.comp (tendsto_add_atTop_nat 1)).mono_left A.large
  have h : Bdd (select q f) := by
    refine ⟨max 0 B,fun w => ?_⟩
    unfold select
    split
    · exact (hB _).trans (le_max_right _ _)
    · rw [abs_zero]; exact le_max_left _ _
  exact align (A.conv _ h) ((A.conv _ ⟨B,hB⟩).div_const q) (hJ.const_div_atTop B)
    (Eventually.of_forall fun m => sel_error m (A.W m) f hB q hq)

/-- Exact conditional scaling for every bounded test and every fixed divisor. -/
theorem conditional (q : ℕ) (hq : 0 < q) (f : Trial τ → ℝ) (hf : Bdd f) :
    A.E (fun w => if q ∣ w.n then f ⟨w.d*q,w.n/q,w.t⟩ else 0) = A.E f / q := by
  obtain ⟨B,hB⟩ := hf
  exact (A.selected q hq (f ∘ mul q) ⟨B,fun _ => hB _⟩).trans
    (congrArg (fun x : ℝ => x / q) (A.scale q hq f ⟨B,hB⟩))
end Experiment
end E67
end
end

/- Erdos67.Odometer -/
section
open Finset Filter Topology Real Classical
noncomputable section
namespace E67
set_option maxHeartbeats 1000000

def offset (d : ℕ) (hd : 0 < d) (n : ℕ) : Fin d := ⟨(d - n%d)%d, Nat.mod_lt _ hd⟩
lemma hits_zero (d : ℕ) (hd : 0 < d) (n : ℕ) :
    n + (offset d hd n).val ≡ 0 [MOD d] := by
  have h := ((Nat.mod_modEq n d).symm.add (Nat.mod_modEq (d - n%d) d))
  rw [Nat.add_sub_of_le (Nat.mod_lt n hd).le] at h
  exact h.trans (Nat.modEq_zero_iff_dvd.mpr dvd_rfl)
lemma unique_offset (d : ℕ) (hd : 0 < d) (n i : ℕ) (hi : n + i ≡ 0 [MOD d]) :
    (offset d hd n).val = i%d := by
  have h := Nat.ModEq.add_left_cancel (Nat.ModEq.refl n) ((hits_zero d hd n).trans hi.symm)
  exact (h.trans (Nat.mod_modEq i d).symm).eq_of_lt_of_lt (offset d hd n).isLt (Nat.mod_lt i hd)
lemma offset_dvd (d : ℕ) (hd : 0 < d) (n : ℕ) :
    (offset d hd n).val = 0 ↔ d ∣ n := by
  constructor
  · intro he
    have h := hits_zero d hd n
    rw [he,add_zero] at h
    exact Nat.modEq_zero_iff_dvd.mp h
  · intro h
    have e := Nat.modEq_zero_iff_dvd.mpr h
    simpa using unique_offset d hd n 0 (by simpa using e)

namespace Experiment
variable {τ : Type*} (A : Experiment τ)
def clock : Clock (Trial τ) where
  toLaw := Sampling.law A.U A.M
  T := Trial.add
  Tzero := fun _ => rfl
  Tadd := by intros; simp [Trial.add,add_assoc]
  stationary := A.shifts
  R := fun d hd w => offset d hd w.n
  tick := by
    intro d hd i w
    apply unique_offset
    rw [add_comm _ i,← add_assoc]
    exact hits_zero d hd (w.n+i)
  project := by
    intro d m hd hm h w
    exact unique_offset d hd w.n _ ((hits_zero m hm w.n).of_dvd h)

def site (h : ℕ) (w : Trial τ) := (w.n+h)*w.d
def observe (Y : τ → ℕ → ℝ) (h : ℕ) (w : Trial τ) := Y w.t (site h w)
lemma scale_site (q : ℕ) (w : Trial τ) (hw : q ∣ w.n) (h : ℕ) :
    site h (⟨w.d*q,w.n/q,w.t⟩ : Trial τ) = site (q*h) w := by
  simp only [site]
  calc
    _ = (w.n/q*q + q*h)*w.d := by ring
    _ = _ := by rw [Nat.div_mul_cancel hw]

lemma scale_obs (Y : τ → ℕ → ℝ) (q : ℕ) (hq : 0 < q) (h : ℕ)
    (f : ℝ → ℝ) (hf : Bdd f) :
    A.clock.E (fun w => if (A.clock.R q hq w).val = 0 then
        f (observe Y 0 w) * f (observe Y (q*h) w) else 0) =
      A.clock.E (fun w => f (observe Y 0 w) * f (observe Y h w)) / q := by
  let g := fun w : Trial τ => f (observe Y 0 w) * f (observe Y h w)
  obtain ⟨B,hB⟩ := hf
  have bg : Bdd g := by
    refine ⟨B*B,fun w => ?_⟩
    unfold g
    rw [abs_mul]
    exact mul_le_mul (hB _) (hB _) (abs_nonneg _) ((abs_nonneg _).trans (hB 0))
  change A.E (fun w => if (offset q hq w.n).val = 0 then _ else _) = A.E g / q
  rw [← A.conditional q hq g bg]
  apply congrArg A.E
  funext w
  simp only [offset_dvd]
  split
  · rename_i hw
    simp only [g,observe,scale_site q w hw,mul_zero]
  · rfl

def process (Y : τ → ℕ → ℝ) (c : ℕ → ℝ)
    (four : ∀ h, ∀ᶠ m in (A.U : Filter ℕ), (A.M m).A (fun w => observe Y h w ^ 4) ≤ 3)
    (cov : ∀ h, Tendsto (fun m => (A.M m).A (pairFn (observe Y) h)) (A.U : Filter ℕ) (𝓝 (c h))) :
    LimitProcess A.clock (A.U : Filter ℕ) c where
  X := observe Y
  shift := by intros; simp [observe,site,clock,Trial.add,add_assoc]
  scale := fun p hp => A.scale_obs Y p hp.pos
  avg := A.M
  limit := A.conv
  fourth := four
  corr := cov
end Experiment
end E67
end
end

/- Erdos67.Vectors -/
section
open Finset Filter Topology Real Classical
noncomputable section
namespace E67
set_option maxHeartbeats 1000000

open Experiment

def index (m : ℕ) (x : Box m) (h : ℕ) := (x.2.val+1+h)*step prime m x
lemma ipos (m : ℕ) (x : Box m) (h : ℕ) : 0 < index m x h :=
  Nat.mul_pos (by omega) (step_pos prime_pos _ _)
def seen (m : ℕ) := (univ : Finset (Box m × Fin (m+1))).image fun z => index m z.1 z.2.val
lemma mem_seen {m h : ℕ} (x : Box m) (hh : h ≤ m) : index m x h ∈ seen m :=
  mem_image.mpr ⟨(x,⟨h,by omega⟩),mem_univ _,rfl⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (u : ℕ → E)
def moment (m i j : ℕ) := ∑ x : Box m, mass m x *
  inner ℝ (u (index m x i)) (u (index m x j))
def correlations (U : Ultrafilter ℕ) (h : ℕ) :=
  limUnder (U : Filter ℕ) (fun m => moment u m 0 h)
def signs (m : ℕ) := (Signs.project u (seen m)).choose
def trials (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop) : Experiment Path :=
  ⟨U,hU,signs u⟩

variable {u} (hu : ∀ n, 0 < n → ‖u n‖ = 1)
include hu in
lemma moment_bound (m i j : ℕ) : |moment u m i j| ≤ 1 := by
  unfold moment
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (mass_sum m).le
  apply sum_le_sum
  intro x _
  rw [abs_mul,abs_of_nonneg (mass_nonneg m x)]
  apply le_trans _ (mul_one (mass m x)).le
  apply mul_le_mul_of_nonneg_left _ (mass_nonneg _ _)
  apply (abs_real_inner_le_norm _ _).trans
  rw [hu _ (ipos _ _ _),hu _ (ipos _ _ _),one_mul]

include hu in
lemma moment_limit (U : Ultrafilter ℕ) (h : ℕ) :
    Tendsto (fun m => moment u m 0 h) (U : Filter ℕ) (𝓝 (correlations u U h)) :=
  ulconverges U (C:=1) (Eventually.of_forall fun m => moment_bound hu m _ _)

lemma sign_pair (u : ℕ → E) {m h : ℕ} (hh : h ≤ m) :
    (Trial.sample m (signs u m)).A (pairFn (observe id) h) = moment u m 0 h := by
  rw [Trial.to_box]
  apply sum_congr rfl
  intro x _
  exact congrArg (mass m x * ·) ((Signs.project u (seen m)).choose_spec.1
    _ (mem_seen x (Nat.zero_le _)) _ (mem_seen x hh))

include hu in
lemma sign_fourth {m h : ℕ} (hh : h ≤ m) :
    (Trial.sample m (signs u m)).A (fun w => observe id h w ^ 4) ≤ 3 := by
  rw [Trial.to_box]
  calc
    _ ≤ ∑ x : Box m, mass m x * 3 := by
      apply sum_le_sum
      intro x _
      apply mul_le_mul_of_nonneg_left _ (mass_nonneg _ _)
      have hh' := (Signs.project u (seen m)).choose_spec.2 _ (mem_seen x hh)
      rw [hu _ (ipos _ _ _),one_pow,one_pow,mul_one] at hh'
      exact hh'
    _ = _ := by rw [← sum_mul,mass_sum,one_mul]

def vectorProcess (hu : ∀ n, 0 < n → ‖u n‖ = 1) (U : Ultrafilter ℕ)
    (hU : (U : Filter ℕ) ≤ atTop) :
    LimitProcess (trials u U hU).clock (U : Filter ℕ) (correlations u U) :=
  (trials u U hU).process id _ (fun h =>
    (eventually_ge_atTop h).filter_mono hU |>.mono fun _ hm => sign_fourth hu hm)
    (fun h => (moment_limit hu U h).congr'
      (((eventually_ge_atTop h).filter_mono hU).mono fun _ hm => (sign_pair u hm).symm))

/-- Lemma 3 for the actual sampled correlations of a unit-vector sequence.
The only inputs are unit norms and a choice of limiting filter at infinity. -/
theorem lemma3_vectors (hu : ∀ n, 0 < n → ‖u n‖ = 1) (U : Ultrafilter ℕ)
    (hU : (U : Filter ℕ) ≤ atTop) :
    ∀ h : ℕ, 0 < h → ∀ ε : ℝ, 0 < ε →
      Summable (fun p : ℕ => if p.Prime ∧ ε < |correlations u U (p*h)-correlations u U h|
        then (1:ℝ)/p else 0) :=
  lemma3 (vectorProcess hu U hU)

/-- The same conclusion for any ordinary common subsequential limit. -/
theorem lemma3_subsequence (hu : ∀ n, 0 < n → ‖u n‖ = 1)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {c : ℕ → ℝ}
    (hc : ∀ h, Tendsto (fun i => moment u (φ i) 0 h) atTop (𝓝 (c h))) :
    GoodErrors c := by
  let U := (Ultrafilter.of (atTop : Filter ℕ)).map φ
  have hU : (U : Filter ℕ) ≤ atTop := hφ.tendsto_atTop.mono_left (Ultrafilter.of_le _)
  have e : c = correlations u U := by
    ext h
    have ht : Tendsto (fun m => moment u m 0 h) (U : Filter ℕ) (𝓝 (c h)) := by
      change Tendsto _ (Filter.map φ (Ultrafilter.of (atTop : Filter ℕ) : Filter ℕ)) _
      rw [tendsto_map'_iff]
      exact (hc h).mono_left (Ultrafilter.of_le _)
    exact ht.limUnder_eq.symm
  rw [e]
  exact lemma3_vectors hu U hU

#print axioms E67.lemma3_vectors
#print axioms E67.lemma3_subsequence
end E67
end
end

/- Erdos67.Gram -/
section
open Finset Filter Topology Real Classical
noncomputable section
namespace E67
set_option maxHeartbeats 1000000

def lag (i j : ℕ) := i-j + (j-i)
lemma lag_comm (i j : ℕ) : lag i j = lag j i := by unfold lag; omega
lemma lag_mul (d i j : ℕ) : lag (d*i) (d*j) = d * lag i j := by
  rw [lag,lag,mul_add,Nat.mul_sub,Nat.mul_sub]
lemma lag_left (i k : ℕ) : lag i (i+k) = k := by unfold lag;omega

def quad (c : ℕ → ℝ) (s : Finset ℕ) (a : ℕ → ℝ) (d : ℕ) :=
  ∑ i ∈ s, ∑ j ∈ s, a i * a j * c (d * lag i j)
def blockForm (c : ℕ → ℝ) (h : ℕ) := quad c (range h) (fun _ => 1) 1

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma gram_sq (v : ℕ → E) (s : Finset ℕ) (a : ℕ → ℝ) :
    ‖∑ i ∈ s, a i • v i‖^2 =
      ∑ i ∈ s, ∑ j ∈ s, a i * a j * inner ℝ (v i) (v j) := by
  rw [← real_inner_self_eq_norm_sq,sum_inner]
  apply sum_congr rfl
  intro i _
  rw [inner_sum]
  apply sum_congr rfl
  intro j _
  rw [real_inner_smul_left,real_inner_smul_right,mul_assoc]

open Experiment
def dotAt (u : ℕ → E) (i j : ℕ) (w : Trial Unit) :=
  inner ℝ (u (site i w)) (u (site j w))
def magAt (u : ℕ → E) (s : Finset ℕ) (a : ℕ → ℝ) (d : ℕ) (w : Trial Unit) :=
  ‖∑ i ∈ s, a i • u (site (d*i) w)‖^2

variable {u : ℕ → E} (hu : ∀ n, 0 < n → ‖u n‖ = 1)
include hu
omit [InnerProductSpace ℝ E] in
lemma global_bound (n : ℕ) : ‖u n‖ ≤ 1 + ‖u 0‖ := by
  cases n with
  | zero => linarith
  | succ n => rw [hu _ (Nat.succ_pos _)]; simp

lemma dotBound (i j : ℕ) : Bdd (dotAt u i j) := by
  refine ⟨(1 + ‖u 0‖)^2,fun w => ?_⟩
  rw [sq]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul (global_bound hu _)
    (global_bound hu _) (norm_nonneg _) (by positivity))

lemma magBound (s : Finset ℕ) (a : ℕ → ℝ) (d : ℕ) : Bdd (magAt u s a d) := by
  refine ⟨(∑ i ∈ s, ‖a i‖*(1 + ‖u 0‖))^2,fun w => ?_⟩
  unfold magAt
  rw [abs_of_nonneg (sq_nonneg _)]
  apply pow_le_pow_left₀ (norm_nonneg _)
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro i _
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (global_bound hu _) (norm_nonneg _)

omit hu in
def direct (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop) : Experiment Unit :=
  ⟨U,hU,fun _ => Average.point ()⟩

variable {U : Ultrafilter ℕ} (hU : (U : Filter ℕ) ≤ atTop)
omit hu in
lemma at_moment (u : ℕ → E) (m i j : ℕ) :
    ((direct U hU).M m).A (dotAt u i j) = moment u m i j := by
  rw [Experiment.M,Trial.to_box]
  rfl

lemma at_corr (i j : ℕ) :
    (direct U hU).E (dotAt u i j) = correlations u U (lag i j) := by
  have hs (k l : ℕ) : (direct U hU).E (dotAt u k (k+l)) = correlations u U l := by
    have e : dotAt u k (k+l) = (dotAt u 0 l) ∘ Trial.add k := by
      ext w
      simp [dotAt,site,Trial.add,add_assoc]
    rw [e,(direct U hU).shifts k _ (dotBound hu 0 l)]
    unfold Experiment.E Sampling.expect
    simp_rw [at_moment]
    rfl
  rcases le_total i j with h|h
  · obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [lag_left]
    exact hs i l
  · have e : dotAt u i j = dotAt u j i := by ext; exact real_inner_comm _ _
    rw [e,lag_comm]
    obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [lag_left]
    exact hs j l

include hU in
lemma all_moments (i j : ℕ) :
    Tendsto (fun m => moment u m i j) (U : Filter ℕ) (𝓝 (correlations u U (lag i j))) := by
  have ht := (direct U hU).conv _ (dotBound hu i j)
  simp_rw [at_moment,at_corr hu hU] at ht
  exact ht


omit hu in
lemma at_quad (u : ℕ → E) (m : ℕ) (s : Finset ℕ) (a : ℕ → ℝ) (d : ℕ) :
    ((direct U hU).M m).A (magAt u s a d) =
      ∑ i ∈ s, ∑ j ∈ s, a i * a j * moment u m (d*i) (d*j) := by
  have e : magAt u s a d =
      ∑ i ∈ s, ∑ j ∈ s, (a i*a j) • dotAt u (d*i) (d*j) := by
    funext w
    rw [Finset.sum_apply]
    simp_rw [Finset.sum_apply]
    exact gram_sq (fun i => u (site (d*i) w)) s a
  rw [e]
  simp only [map_sum,map_smul,smul_eq_mul,at_moment]

lemma limit_quad (s : Finset ℕ) (a : ℕ → ℝ) (d : ℕ) :
    (direct U hU).E (magAt u s a d) = quad (correlations u U) s a d := by
  apply tendsto_nhds_unique ((direct U hU).conv _ (magBound hu s a d))
  simp_rw [at_quad]
  apply tendsto_finsetSum
  intro i _
  apply tendsto_finsetSum
  intro j _
  rw [← lag_mul]
  exact (all_moments hu hU _ _).const_mul _

omit hu in
lemma at_block (u : ℕ → E) (m h : ℕ) :
    ((direct U hU).M m).A (magAt u (range h) (fun _ => 1) 1) = sampled prime u m h := by
  rw [Experiment.M,Trial.to_box]
  apply sum_congr rfl
  intro x _
  change mass m x * magAt u _ _ _ ⟨step prime m x,x.2.val+1,()⟩ = _
  simp [magAt,site,block,add_right_comm x.2.val (1:ℕ)]

include hU in
lemma energy_limit (h : ℕ) :
    Tendsto (fun m => sampled prime u m h) (U : Filter ℕ)
      (𝓝 (blockForm (correlations u U) h)) := by
  have ht := (direct U hU).conv _ (magBound hu (range h) (fun _ => 1) 1)
  rw [limit_quad hu hU] at ht
  simp_rw [at_block] at ht
  exact ht

lemma c_zero (U : Ultrafilter ℕ) : correlations u U 0 = 1 := by
  apply tendsto_nhds_unique (moment_limit hu U 0)
  have e (m : ℕ) : moment u m 0 0 = 1 := by
    simp only [moment,real_inner_self_eq_norm_sq,hu _ (ipos _ _ _),one_pow,mul_one,mass_sum]
  simp_rw [e]
  exact tendsto_const_nhds

lemma c_bound (U : Ultrafilter ℕ) (h : ℕ) : |correlations u U h| ≤ 1 :=
  le_of_tendsto (moment_limit hu U h).abs (Eventually.of_forall fun m => moment_bound hu m _ _)
end E67
end
end

/- Erdos67.Positive -/
section
open Finset Filter Topology Real Classical
noncomputable section
namespace E67
set_option maxHeartbeats 1000000

namespace Experiment
variable {τ : Type*} (A : Experiment τ) {f g : Trial τ → ℝ}
lemma monotone (hf : Bdd f) (hg : Bdd g) (h : ∀ w, f w ≤ g w) : A.E f ≤ A.E g :=
  le_of_tendsto_of_tendsto (A.conv f hf) (A.conv g hg)
    (Eventually.of_forall fun m => (A.M m).mono h)

lemma nonneg (hf : Bdd f) (h : ∀ w, 0 ≤ f w) : 0 ≤ A.E f := by
  apply ge_of_tendsto (A.conv f hf)
  apply Eventually.of_forall
  intro m
  rw [← (A.M m).const 0]
  exact (A.M m).mono h

lemma addE (hf : Bdd f) (hg : Bdd g) : A.E (f+g) = A.E f + A.E g := by
  have h := (A.conv f hf).add (A.conv g hg)
  simp_rw [← map_add] at h
  exact h.limUnder_eq

lemma smulE (r : ℝ) (hf : Bdd f) : A.E (r • f) = r * A.E f := by
  have h := (A.conv f hf).const_mul r
  have e (m : ℕ) : r * (A.M m).A f = (A.M m).A (r • f) := by rw [map_smul,smul_eq_mul]
  simp_rw [e] at h
  exact h.limUnder_eq
end Experiment
namespace Bdd
variable {Ω : Type*} {f g : Ω → ℝ}
lemma plus (hf : Bdd f) (hg : Bdd g) : Bdd (f+g) := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  exact ⟨a+b,fun w => (abs_add_le _ _).trans (add_le_add (ha w) (hb w))⟩
lemma times (r : ℝ) (hf : Bdd f) : Bdd (r • f) := by
  obtain ⟨a,ha⟩ := hf
  refine ⟨|r| * a,fun w => ?_⟩
  rw [Pi.smul_apply,smul_eq_mul,abs_mul]
  exact mul_le_mul_of_nonneg_left (ha w) (abs_nonneg _)
lemma restrict (hf : Bdd f) (P : Ω → Prop) [DecidablePred P] :
    Bdd (fun w => if P w then f w else 0) := by
  obtain ⟨a,ha⟩ := hf
  refine ⟨max 0 a,fun w => ?_⟩
  dsimp only
  split
  · exact (ha w).trans (le_max_right _ _)
  · rw [abs_zero];exact le_max_left _ _
end Bdd

open Experiment
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {u : ℕ → E} (hu : ∀ n, 0 < n → ‖u n‖ = 1)
  {U : Ultrafilter ℕ} (hU : (U : Filter ℕ) ≤ atTop)
include hu hU

lemma quad_nonneg (s : Finset ℕ) (a : ℕ → ℝ) (d : ℕ) :
    0 ≤ quad (correlations u U) s a d := by
  rw [← limit_quad hu hU]
  exact (direct U hU).nonneg (magBound hu _ _ _) (fun _ => sq_nonneg _)

lemma quad_on_multiples (s : Finset ℕ) (a : ℕ → ℝ) (d : ℕ) (hd : 0 < d) :
    (direct U hU).E (fun w => if d ∣ w.n then magAt u s a d w else 0) =
      quad (correlations u U) s a 1 / d := by
  rw [← limit_quad hu hU,← (direct U hU).conditional d hd _ (magBound hu _ _ _)]
  apply congrArg (direct U hU).E
  ext w
  split
  · rename_i hw
    simp only [magAt,one_mul,scale_site d w hw]
  · rfl

/-- The positive quadratic form inequality underlying denominator lifting. -/
theorem power_domination (s : Finset ℕ) (a : ℕ → ℝ) (d : ℕ) (hd : 0 < d) :
    quad (correlations u U) s a 1 / d ≤ quad (correlations u U) s a d := by
  rw [← quad_on_multiples hu hU s a d hd,← limit_quad hu hU s a d]
  have h := magBound hu s a d
  apply (direct U hU).monotone (h.restrict (fun w => d ∣ w.n)) h
  intro w
  split
  · exact le_rfl
  · exact sq_nonneg _
end E67
end
end

/- Erdos67.Parity -/
section
open Finset Filter Topology Real Classical
noncomputable section
namespace E67
set_option maxHeartbeats 1000000

open Experiment
variable {E : Type*} [NormedAddCommGroup E]
lemma split_two (v : ℕ → E) (n : ℕ) :
    ∑ i ∈ range (2*n), v i =
      (∑ i ∈ range n, v (2*i)) + (∑ i ∈ range n, v (2*i+1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ,show 2*n+2 = 2*n+1+1 by omega,sum_range_succ,sum_range_succ,ih,
      sum_range_succ,sum_range_succ]
    abel

lemma pair_sq (x y : E) : ‖y‖^2 ≤ 2*‖x+y‖^2 + 2*‖x‖^2 := by
  have h : ‖y‖ ≤ ‖x+y‖ + ‖x‖ := by simpa using norm_sub_le (x+y) x
  have ht := pow_le_pow_left₀ (norm_nonneg _) h 2
  nlinarith [sq_nonneg (‖x+y‖ - ‖x‖)]

variable [InnerProductSpace ℝ E] (u : ℕ → E)

lemma odd_sq (n : ℕ) (w : Trial Unit) :
    magAt u (range n) (fun _ => 1) 2 (Trial.add 1 w) ≤
      2 * magAt u (range (2*n)) (fun _ => 1) 1 w +
      2 * magAt u (range n) (fun _ => 1) 2 w := by
  let v := fun i => u (site i w)
  have h := pair_sq (∑ i ∈ range n, v (2*i)) (∑ i ∈ range n, v (2*i+1))
  rw [← split_two] at h
  simpa only [v,magAt,one_smul,one_mul,site,Trial.add,Nat.add_assoc,Nat.add_comm 1] using! h

variable {u} (hu : ∀ n, 0 < n → ‖u n‖ = 1) {U : Ultrafilter ℕ} (hU : (U : Filter ℕ) ≤ atTop)
include hu hU
/-- A finite-length inequality. Dividing by n² and taking limits rules
out an atom at 1/2 if there is no atom at 0. -/
theorem parity_bound (n : ℕ) :
    quad (correlations u U) (range n) (fun _ => 1) 2 ≤
      2 * blockForm (correlations u U) (2*n) + 3/2 * blockForm (correlations u U) n := by
  let A := direct U hU
  let ev := magAt u (range n) (fun _ => 1) 2
  let full := magAt u (range (2*n)) (fun _ => 1) 1
  let cut := fun w : Trial Unit => if 2 ∣ w.n then ev w else 0
  let rest := fun w : Trial Unit => if 2 ∣ w.n then 0 else ev w
  have he : Bdd ev := magBound hu _ _ _
  have hf : Bdd full := magBound hu _ _ _
  have hc : Bdd cut := he.restrict (fun w => 2 ∣ w.n)
  have hr : Bdd rest := by
    have hh := he.restrict (fun w => ¬ 2 ∣ w.n)
    simpa only [ite_not] using hh
  have hs : Bdd (rest ∘ Trial.add 1) := by
    obtain ⟨C,hC⟩ := hr
    exact ⟨C,fun w => hC _⟩
  have hi : A.E (rest ∘ Trial.add 1) ≤ A.E ((2:ℝ) • full + (2:ℝ) • cut) := by
    apply A.monotone hs ((hf.times 2).plus (hc.times 2))
    intro w
    simp only [Function.comp_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,rest,cut]
    by_cases hw : 2 ∣ w.n
    · rw [if_neg (show ¬ 2 ∣ (Trial.add 1 w).n by change ¬ 2 ∣ w.n + 1;omega),if_pos hw]
      exact odd_sq u n w
    · rw [if_pos (show 2 ∣ (Trial.add 1 w).n by change 2 ∣ w.n + 1;omega),if_neg hw]
      have hp : 0 ≤ full w := sq_nonneg _
      positivity
  rw [A.shifts 1 rest hr,A.addE (hf.times 2) (hc.times 2),A.smulE 2 hf,A.smulE 2 hc] at hi
  have eq : A.E ev = A.E cut + A.E rest := by
    rw [← A.addE hc hr]
    apply congrArg A.E
    ext w
    simp only [cut,rest,Pi.add_apply]
    split <;> simp
  have hcut : A.E cut = blockForm (correlations u U) n / 2 := by
    simpa only [Nat.cast_ofNat] using! quad_on_multiples hu hU (range n) (fun _ => 1) 2 (by decide)
  have hfull : A.E full = blockForm (correlations u U) (2*n) := limit_quad hu hU _ _ _
  rw [← limit_quad hu hU]
  change A.E ev ≤ _
  linarith
#print axioms E67.parity_bound
end E67
end
end

