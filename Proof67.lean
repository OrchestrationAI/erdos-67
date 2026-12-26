module
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

public import Proof67Part1

@[expose] public section

/- Erdos67.Input -/
section
open Finset Filter Topology Real Classical
noncomputable section
namespace E67
set_option maxHeartbeats 1000000

/-- All hypotheses here are *proved* for each subsequential block limit
in the next theorem. They form the input for spectral analysis. -/
structure CorrelationData (V c : ℕ → ℝ) : Prop where
  unit : c 0 = 1
  bounded : ∀ i, |c i| ≤ 1
  positive : ∀ s a d, 0 ≤ quad c s a d
  scaling : ∀ s a d, 0 < d → quad c s a 1 / d ≤ quad c s a d
  blocks : ∀ n, V n = blockForm c n
  parity : ∀ n, quad c (range n) (fun _ => 1) 2 ≤ 2 * V (2*n) + 3/2 * V n
  entropy : GoodErrors c
  finite_approx : ∀ h : ℕ, 0 < h → ∀ δ : ℝ, 0 < δ →
      ∃ a : ℕ → ℝ, Nonempty (Reveals a h) ∧ ∀ n, |c n - a n| ≤ δ

theorem correlation_data {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u : ℕ → E} (hu : ∀ n, 0 < n → ‖u n‖ = 1) {V : ℕ → ℝ} {φ : ℕ → ℕ}
    (hφ : StrictMono φ)
    (hv : ∀ h, Tendsto (fun m => sampled (Nat.nth Nat.Prime) u (φ m) h) atTop (𝓝 (V h))) :
    ∃ c : ℕ → ℝ, CorrelationData V c := by
  let U := (Ultrafilter.of (atTop : Filter ℕ)).map φ
  have hU : (U : Filter ℕ) ≤ atTop := hφ.tendsto_atTop.mono_left (Ultrafilter.of_le _)
  have e (h : ℕ) : V h = blockForm (correlations u U) h := by
    apply tendsto_nhds_unique _ (energy_limit hu hU h)
    change Tendsto _ (Filter.map φ (Ultrafilter.of (atTop : Filter ℕ) : Filter ℕ)) _
    rw [tendsto_map'_iff]
    exact (hv h).mono_left (Ultrafilter.of_le _)
  refine ⟨correlations u U, c_zero hu U, c_bound hu U, quad_nonneg hu hU,
    power_domination hu hU, e, fun n => ?_, lemma3_vectors hu U hU,
    (vectorProcess hu U hU).arrays⟩
  rw [e,e]
  exact parity_bound hu hU n

theorem correlation_data_complex {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {u : ℕ → E} (hu : ∀ n, 0 < n → ‖u n‖ = 1) {V : ℕ → ℝ} {φ : ℕ → ℕ}
    (hφ : StrictMono φ)
    (hv : ∀ h, Tendsto (fun m => sampled (Nat.nth Nat.Prime) u (φ m) h) atTop (𝓝 (V h))) :
    ∃ c : ℕ → ℝ, CorrelationData V c := by
  letI := InnerProductSpace.complexToReal (G := E)
  exact correlation_data hu hφ hv

#print axioms E67.correlation_data
#print axioms E67.correlation_data_complex
end E67
end
end

/- Erdos67.CircleLaw -/
section
open Finset Filter Topology Real Classical
noncomputable section
namespace E67
set_option maxHeartbeats 1000000

open MeasureTheory ComplexConjugate

scoped instance circleMeas : MeasurableSpace Circle := borel Circle
scoped instance circleBorel : BorelSpace Circle := ⟨rfl⟩

def allCircle : TopologicalSpace.PositiveCompacts Circle :=
  ⟨⟨Set.univ,isCompact_univ⟩, by change (interior (Set.univ : Set Circle)).Nonempty; simp⟩
abbrev uniformCircle : Measure Circle := Measure.haarMeasure allCircle

instance uniformProb : IsProbabilityMeasure uniformCircle := ⟨Measure.haarMeasure_self (K₀:=allCircle)⟩
lemma circ_cont : Continuous (fun z : Circle => (z:ℂ)) := continuous_subtype_val
lemma circleInt {μ : Measure Circle} [IsFiniteMeasure μ] {F : Type*} [NormedAddCommGroup F]
    {f : Circle → F} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

def freq (a b : ℕ) (z : Circle) := (z:ℂ)^a * conj ((z:ℂ)^b)
lemma freq_self (a : ℕ) (z : Circle) : freq a a z = 1 := by
  rw [freq,Complex.mul_conj,Complex.normSq_eq_norm_sq,norm_pow,Circle.norm_coe,one_pow,one_pow,Complex.ofReal_one]
lemma freq_cont (a b : ℕ) : Continuous (freq a b) :=
  (circ_cont.pow a).mul (circ_cont.pow b).star
lemma freq_mul (a b : ℕ) (z w : Circle) : freq a b (z*w) = freq a b z * freq a b w := by
  simp only [freq,Circle.coe_mul,mul_pow,map_mul]
  ring
lemma omegaRoot {n : ℕ} (hn : 0 < n) : IsPrimitiveRoot (root n) n :=
  Complex.isPrimitiveRoot_exp _ hn.ne'
def pointRoot (n : ℕ) (hn : 0 < n) : Circle :=
  ⟨root n,mem_sphere_zero_iff_norm.mpr ((omegaRoot hn).norm'_eq_one hn.ne')⟩

lemma orthogonal (a b : ℕ) :
    ∫ z : Circle, freq a b z ∂uniformCircle = if a = b then 1 else 0 := by
  split
  · rename_i he
    subst b
    simp [freq_self]
  · rename_i hne
    let n := a+b+1
    have hn : 0 < n := by unfold n;omega
    let w := pointRoot n hn
    have hw : freq a b w ≠ 1 := by
      intro h
      have h' : (w:ℂ)^a = (w:ℂ)^b := by
        apply mul_right_cancel₀ (show conj ((w:ℂ)^b) ≠ 0 by simp)
        exact h.trans (freq_self b w).symm
      exact hne ((omegaRoot hn).pow_inj (by unfold n;omega : a < n)
        (by unfold n;omega : b < n) h')
    have e := integral_mul_left_eq_self (μ:=uniformCircle) (freq a b) w
    simp_rw [freq_mul] at e
    have ee := (integral_const_mul (μ:=uniformCircle) (freq a b w) (freq a b)).symm.trans e
    by_contra h
    exact hw ((mul_eq_right₀ h).mp ee)
end E67
end
end

/- Erdos67.Fejer -/
section
open Finset Filter Topology Real Classical
noncomputable section
namespace E67
set_option maxHeartbeats 1000000

open MeasureTheory ComplexConjugate

def poly (c : ℕ → ℝ) (L : ℕ) (z : Circle) : ℂ :=
  ∑ i ∈ range L, ∑ j ∈ range L, (c (lag i j) : ℂ) * freq i j z

lemma poly_cont (c : ℕ → ℝ) (L : ℕ) : Continuous (poly c L) := by
  unfold poly
  apply continuous_finsetSum
  intro i _
  apply continuous_finsetSum
  intro j _
  exact continuous_const.mul (freq_cont i j)

lemma poly_real (c : ℕ → ℝ) (L : ℕ) (z : Circle) :
    ((poly c L z).re:ℂ) = poly c L z := by
  apply Complex.conj_eq_iff_re.mp
  unfold poly
  simp only [map_sum,map_mul,Complex.conj_ofReal]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [lag_comm j i]
  unfold freq
  rw [map_mul,starRingEnd_self_apply,mul_comm (conj _)]

lemma poly_pos {V c : ℕ → ℝ} (D : CorrelationData V c) (L : ℕ) (z : Circle) :
    0 ≤ (poly c L z).re := by
  let a := fun i : ℕ => ((z:ℂ)^i).re
  let b := fun i : ℕ => ((z:ℂ)^i).im
  have h : (poly c L z).re = quad c (range L) a 1 + quad c (range L) b 1 := by
    simp only [poly,Complex.re_sum,quad,one_mul,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    simp only [freq,a,b,Complex.ofReal_re,Complex.ofReal_im,Complex.mul_re,Complex.conj_re,Complex.conj_im]
    ring
  rw [h]
  exact add_nonneg (D.positive _ _ _) (D.positive _ _ _)

lemma freq_diag (i h L : ℕ) (c : ℕ → ℝ) :
    ∑ j ∈ range L, (c (lag i j):ℂ) * (if i+h=j then 1 else 0) =
      if i < L-h then (c h:ℂ) else 0 := by
  simp only [mul_ite,mul_one,mul_zero,sum_ite_eq,mem_range,lag_left]
  simp only [show i+h < L ↔ i < L-h by omega]

lemma poly_integral (c : ℕ → ℝ) (L h : ℕ) :
    ∫ z : Circle, poly c L z * (z:ℂ)^h ∂uniformCircle = ((L-h : ℕ):ℂ) * (c h:ℂ) := by
  have eq (z : Circle) : poly c L z * (z:ℂ)^h =
      ∑ i ∈ range L, ∑ j ∈ range L, (c (lag i j):ℂ) * freq (i+h) j z := by
    simp only [poly,sum_mul]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    rw [freq,freq,pow_add]
    ring
  have integr (i j : ℕ) : Integrable (fun z => (c (lag i j):ℂ)*freq (i+h) j z) uniformCircle :=
    circleInt (continuous_const.mul (freq_cont _ _))
  simp_rw [eq]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => integr i j))]
  calc
    _ = ∑ i ∈ range L, if i < L-h then (c h:ℂ) else 0 := by
      apply sum_congr rfl
      intro i _
      rw [integral_finsetSum _ (fun j _ => integr i j),← freq_diag i h L c]
      apply sum_congr rfl
      intro j _
      exact (integral_const_mul _ _).trans (congrArg ((c (lag i j):ℂ) * ·) (orthogonal (i+h) j))
    _ = _ := by
      rw [← sum_filter,show (range L).filter (fun i => i < L-h) = range (L-h) by
        ext i; simp only [mem_filter,mem_range];omega]
      rw [sum_const,card_range,nsmul_eq_mul]
end E67
end
end

/- Erdos67.Herglotz -/
section
open Finset Filter Topology Real Classical
noncomputable section
namespace E67
set_option maxHeartbeats 1000000

open MeasureTheory ComplexConjugate

open scoped E67

def fejer (c : ℕ → ℝ) (n : ℕ) : Measure Circle :=
  uniformCircle.withDensity (fun z => ENNReal.ofReal ((poly c (n+1) z).re / (n+1:ℝ)))
def Represents (μ : Measure Circle) (c : ℕ → ℝ) : Prop :=
  ∀ h : ℕ, ∫ z : Circle, (z:ℂ)^h ∂μ = (c h:ℂ)

variable {V c : ℕ → ℝ} (D : CorrelationData V c)
include D
lemma fejer_coeff (n h : ℕ) :
    ∫ z : Circle, (z:ℂ)^h ∂fejer c n =
      (((n+1-h : ℕ):ℂ) / ((n:ℂ)+1)) * (c h:ℂ) := by
  have hm : Measurable (fun z => ENNReal.ofReal ((poly c (n+1) z).re / (n+1:ℝ))) :=
    ((Complex.continuous_re.comp (poly_cont _ _)).div_const _).measurable.ennreal_ofReal
  unfold fejer
  rw [integral_withDensity_eq_integral_toReal_smul hm (Eventually.of_forall
    fun _ => ENNReal.ofReal_lt_top)]
  have eq (z : Circle) : (ENNReal.ofReal ((poly c (n+1) z).re / (n+1:ℝ))).toReal • (z:ℂ)^h =
      (poly c (n+1) z * (z:ℂ)^h) * ((n:ℂ)+1)⁻¹ := by
    rw [ENNReal.toReal_ofReal (div_nonneg (poly_pos D _ _) (by positivity)),Complex.real_smul,
      Complex.ofReal_div,Complex.ofReal_add,Complex.ofReal_natCast,Complex.ofReal_one,poly_real]
    ring
  refine (integral_congr_ae (Eventually.of_forall eq)).trans ?_
  apply (integral_mul_const _ _).trans
  apply (congrArg (fun x : ℂ => x * ((n:ℂ)+1)⁻¹) (poly_integral c (n+1) h)).trans
  ring

lemma fejer_prob (n : ℕ) : IsProbabilityMeasure (fejer c n) := by
  have h := fejer_coeff D n 0
  have hn : (n:ℂ)+1 ≠ 0 := by exact_mod_cast (show n+1 ≠ 0 by omega)
  simp only [pow_zero,integral_const,mul_one,Nat.sub_zero,Nat.cast_add,
    Nat.cast_one,div_self hn,D.unit,Complex.ofReal_one] at h
  constructor
  apply (ENNReal.toReal_eq_one_iff _).mp
  have e : ((fejer c n).real Set.univ:ℂ) * 1 = 1 := (Complex.real_smul).symm.trans h
  rw [mul_one] at e
  exact_mod_cast e

omit D in
lemma ratio_limit (h : ℕ) :
    Tendsto (fun n : ℕ => ((n+1-h : ℕ):ℂ)/((n:ℂ)+1)) atTop (𝓝 1) := by
  have ht := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℂ)).const_mul (h:ℂ)
  have ht' := tendsto_const_nhds (x:=(1:ℂ)) |>.sub ht
  rw [mul_zero,sub_zero] at ht'
  apply ht'.congr'
  filter_upwards [eventually_ge_atTop h] with n hn
  have h₁ : (n:ℂ)+1 ≠ 0 := by exact_mod_cast (show n+1 ≠ 0 by omega)
  rw [Nat.cast_sub (by omega : h ≤ n+1),Nat.cast_add,Nat.cast_one]
  field_simp

/-- Existence of the spectral probability measure, obtained as a weak
limit of the nonnegative trigonometric polynomials above. -/
theorem herglotz : ∃ μ : ProbabilityMeasure Circle, Represents (μ : Measure Circle) c := by
  let F : ℕ → ProbabilityMeasure Circle := fun n => ⟨fejer c n,fejer_prob D n⟩
  let U := Ultrafilter.of (atTop : Filter ℕ)
  obtain ⟨μ,_,hμ⟩ := isCompact_univ.ultrafilter_le_nhds (U.map F) (by simp)
  have hlim : Tendsto F (U : Filter ℕ) (𝓝 μ) := hμ
  refine ⟨μ,fun h => ?_⟩
  let g : BoundedContinuousFunction Circle ℂ :=
    BoundedContinuousFunction.mkOfCompact ⟨(fun z : Circle => (z:ℂ)^h),circ_cont.pow h⟩
  have ht := (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp hlim g
  apply tendsto_nhds_unique ht
  change Tendsto (fun n => ∫ z : Circle, (z:ℂ)^h ∂fejer c n) _ _
  simp_rw [fejer_coeff D]
  simpa only [one_mul] using ((ratio_limit h).mul_const (c h:ℂ)).mono_left (Ultrafilter.of_le _)
#print axioms E67.herglotz
end E67
end
end

/- Erdos67.Spectral -/
section
open Finset Filter Topology Real Classical
noncomputable section
namespace E67
set_option maxHeartbeats 1000000

open MeasureTheory ComplexConjugate

open scoped E67

lemma freq_lag {i j : ℕ} (hi : j ≤ i) (z : Circle) : freq i j z = (z:ℂ)^(lag i j) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hi
  rw [lag_comm,lag_left,freq,pow_add,mul_comm _ ((z:ℂ)^n),mul_assoc]
  exact (congrArg ((z:ℂ)^n * ·) (freq_self j z)).trans (mul_one _)
lemma freq_swap (i j : ℕ) (z : Circle) : freq j i z = conj (freq i j z) := by
  rw [freq,freq,map_mul,starRingEnd_self_apply,mul_comm]

variable {μ : Measure Circle} {c V : ℕ → ℝ}
lemma Represents.integral_freq (R : Represents μ c) (i j : ℕ) :
    ∫ z : Circle, freq i j z ∂μ = (c (lag i j):ℂ) := by
  rcases le_total j i with h|h
  · simp_rw [freq_lag h]; exact R _
  · have e : (fun z => freq i j z) = (fun z : Circle => conj ((z:ℂ)^(lag i j))) := by
      ext z : 1
      rw [freq_swap j i,freq_lag h,lag_comm]
    rw [e]
    exact integral_conj.trans ((congrArg conj (R _)).trans (Complex.conj_ofReal _))

def wave (s : Finset ℕ) (a : ℕ → ℂ) (d : ℕ) (z : Circle) : ℂ :=
  ∑ i ∈ s, a i * (z:ℂ)^(d*i)
lemma wave_cont (s : Finset ℕ) (a : ℕ → ℂ) (d : ℕ) : Continuous (wave s a d) :=
  continuous_finsetSum s (fun _ _ => continuous_const.mul (circ_cont.pow _))

lemma wave_sq (s : Finset ℕ) (a : ℕ → ℂ) (d : ℕ) (z : Circle) :
    (‖wave s a d z‖^2 : ℝ) =
      (∑ i ∈ s, ∑ j ∈ s, (a i * conj (a j)) * freq (d*i) (d*j) z).re := by
  have e : wave s a d z * conj (wave s a d z) =
      ∑ i ∈ s, ∑ j ∈ s, (a i * conj (a j)) * freq (d*i) (d*j) z := by
    unfold wave
    rw [map_sum,sum_mul]
    apply sum_congr rfl
    intro i _
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    rw [freq,map_mul]
    ring
  rw [← e,Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]

variable [IsFiniteMeasure μ]
lemma Represents.wave_formula (R : Represents μ c) (s : Finset ℕ) (a : ℕ → ℂ) (d : ℕ) :
    ∫ z, ‖wave s a d z‖^2 ∂μ =
      quad c s (fun i => (a i).re) d + quad c s (fun i => (a i).im) d := by
  let f := fun (i j : ℕ) (z : Circle) => (a i * conj (a j)) * freq (d*i) (d*j) z
  have ht (i j) : Integrable (f i j) μ := circleInt (continuous_const.mul (freq_cont _ _))
  have hi (i j) : ∫ z, f i j z ∂μ = (a i*conj (a j)) * (c (d*lag i j):ℂ) := by
    rw [← lag_mul]
    exact (integral_const_mul _ _).trans (congrArg ((a i * conj (a j)) * ·) (R.integral_freq _ _))
  have hc : Integrable (fun z => ∑ i ∈ s, ∑ j ∈ s, f i j z) μ :=
    integrable_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => ht i j))
  have e : (∫ z, ‖wave s a d z‖^2 ∂μ) = (∫ z, ∑ i ∈ s, ∑ j ∈ s, f i j z ∂μ).re := by
    simp_rw [wave_sq]
    exact integral_re hc
  rw [e,integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => ht i j))]
  simp only [Complex.re_sum,quad,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun j _ => ht i j),Complex.re_sum]
  apply sum_congr rfl
  intro j _
  rw [hi]
  simp only [Complex.mul_re,Complex.conj_re,Complex.conj_im,Complex.ofReal_re,Complex.ofReal_im]
  ring

lemma Represents.blocks (R : Represents μ c) (D : CorrelationData V c) (h : ℕ) :
    ∫ z : Circle, ‖∑ j ∈ range h, (z:ℂ)^j‖^2 ∂μ = V h := by
  rw [D.blocks]
  have e := R.wave_formula (range h) (fun _ => 1) 1
  simpa [wave,quad,blockForm] using e

lemma Represents.dilate (R : Represents μ c) (D : CorrelationData V c) (s : Finset ℕ)
    (a : ℕ → ℂ) (d : ℕ) (hd : 0 < d) :
    (∫ z, ‖wave s a 1 z‖^2 ∂μ) / d ≤ ∫ z, ‖wave s a d z‖^2 ∂μ := by
  rw [R.wave_formula,R.wave_formula,add_div]
  exact add_le_add (D.scaling _ _ _ hd) (D.scaling _ _ _ hd)
end E67
end
end

/- Erdos67.Peaks -/
section
open Finset Filter Topology Real Classical
noncomputable section
namespace E67
set_option maxHeartbeats 1000000

open MeasureTheory ComplexConjugate

open scoped E67

def tone (x : Circle) (i : ℕ) := ((x:ℂ)^i)⁻¹
def peak (n d : ℕ) (x z : Circle) :=
  ‖wave (range n) (tone x) d z‖^2 / (n:ℝ)^2
def fibre (d : ℕ) (x : Circle) := {z : Circle | z^d = x}
lemma fibre_meas (d : ℕ) (x : Circle) : MeasurableSet (fibre d x) :=
  (isClosed_eq (continuous_id.pow d) continuous_const).measurableSet
lemma fibre_one (x : Circle) : fibre 1 x = {x} := by ext; simp [fibre]
lemma wave_tone (n d : ℕ) (x z : Circle) :
    wave (range n) (tone x) d z = ∑ j ∈ range n, ((↑(z^d/x) : ℂ))^j := by
  apply sum_congr rfl
  intro i _
  rw [Circle.coe_div,Circle.coe_pow,div_pow,← pow_mul,tone,div_eq_mul_inv,mul_comm]
lemma wave_at (n d : ℕ) (x z : Circle) (hz : z ∈ fibre d x) :
    wave (range n) (tone x) d z = (n:ℂ) := by
  change z^d = x at hz
  simp [wave_tone,hz]
lemma peak_at {n : ℕ} (hn : 0 < n) (d : ℕ) (x z : Circle) (hz : z ∈ fibre d x) :
    peak n d x z = 1 := by
  rw [peak,wave_at _ _ _ _ hz,Complex.norm_natCast,div_self (by positivity)]
lemma peak_cont (n d : ℕ) (x : Circle) : Continuous (peak n d x) :=
  (((wave_cont _ _ _).norm).pow 2).div_const _
lemma peak_nonneg (n d : ℕ) (x z : Circle) : 0 ≤ peak n d x z := by unfold peak; positivity
lemma peak_le (n d : ℕ) (x z : Circle) : peak n d x z ≤ 1 := by
  by_cases h : n = 0
  · simp [peak,h]
  have hn : 0 < n := Nat.pos_of_ne_zero h
  rw [peak,wave_tone,div_le_iff₀ (by positivity),one_mul]
  apply pow_le_pow_left₀ (norm_nonneg _)
  apply (norm_sum_le _ _).trans
  simp [norm_pow]

lemma peak_limit (d : ℕ) (x z : Circle) :
    Tendsto (fun n => peak n d x z) atTop (𝓝 ((fibre d x).indicator 1 z)) := by
  by_cases hz : z ∈ fibre d x
  · rw [Set.indicator_of_mem hz]
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact (peak_at hn d x z hz).symm
  rw [Set.indicator_of_notMem hz]
  let t := z^d / x
  have ht : (t:ℂ) ≠ 1 := by
    rw [Ne,Circle.coe_eq_one,div_eq_one]
    exact hz
  have bound (n : ℕ) : ‖wave (range n) (tone x) d z‖ ≤ 2 / ‖(t:ℂ)-1‖ := by
    rw [wave_tone,geom_sum_eq ht,norm_div]
    apply div_le_div_of_nonneg_right _ (norm_nonneg _)
    apply (norm_sub_le _ _).trans
    rw [norm_pow,Circle.norm_coe,one_pow,norm_one]
    norm_num
  apply squeeze_zero (fun n => peak_nonneg n d x z)
    (fun n => div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (bound n) 2)
      (sq_nonneg (n:ℝ)))
  exact tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop)

variable (μ : Measure Circle) [IsFiniteMeasure μ]
lemma fibre_limit (d : ℕ) (x : Circle) :
    Tendsto (fun n => ∫ z, peak n d x z ∂μ) atTop (𝓝 (μ.real (fibre d x))) := by
  rw [← integral_indicator_one (μ:=μ) (fibre_meas d x)]
  apply tendsto_integral_of_dominated_convergence (fun _ => 1)
  · exact fun n => (peak_cont n d x).aestronglyMeasurable
  · exact integrable_const _
  · intro n
    exact Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs,abs_of_nonneg (peak_nonneg _ _ _ _)]
      exact peak_le _ _ _ _
  · exact Eventually.of_forall (peak_limit d x)

lemma fibre_lower {n : ℕ} (hn : 0 < n) (d : ℕ) (x : Circle) :
    μ.real (fibre d x) ≤ ∫ z, peak n d x z ∂μ := by
  rw [← integral_indicator_one (μ:=μ) (fibre_meas d x)]
  apply integral_mono ((integrable_const _).indicator (fibre_meas d x)) (circleInt (peak_cont _ _ _))
  intro z
  by_cases hz : z ∈ fibre d x
  · rw [Set.indicator_of_mem hz,peak_at hn d x z hz];exact le_rfl
  · rw [Set.indicator_of_notMem hz];exact peak_nonneg _ _ _ _

variable {μ} {c V : ℕ → ℝ}
theorem Represents.lift_atom (R : Represents μ c) (D : CorrelationData V c) (d : ℕ) (hd : 0 < d)
    (x : Circle) : μ.real {x} / d ≤ μ.real (fibre d x) := by
  rw [← fibre_one x]
  apply le_of_tendsto_of_tendsto ((fibre_limit μ 1 x).div_const d) (fibre_limit μ d x)
  apply Eventually.of_forall
  intro n
  dsimp only [peak]
  rw [integral_div,integral_div,div_right_comm]
  exact div_le_div_of_nonneg_right (R.dilate D _ _ _ hd) (sq_nonneg _)
#print axioms E67.Represents.lift_atom
end E67
end
end

/- Erdos67.Atoms -/
section
open Finset Filter Topology Real Classical
noncomputable section
namespace E67
set_option maxHeartbeats 1000000

open MeasureTheory ComplexConjugate

open scoped E67

lemma fibre_disjoint {x : Circle} (hx : ¬ IsOfFinOrder x) {i j : ℕ} (hne : i ≠ j) :
    Disjoint (fibre i x) (fibre j x) := by
  suffices aux : ∀ i j, i < j → Disjoint (fibre i x) (fibre j x) by
    rcases lt_or_gt_of_ne hne with h|h
    · exact aux i j h
    · exact (aux j i h).symm
  intro a b hab
  apply Set.disjoint_left.mpr
  intro z (ha : z^a = x) (hb : z^b = x)
  have h : x^b = x^a := by
    calc
      _ = (z^a)^b := by rw [ha]
      _ = (z^b)^a := by rw [← pow_mul,← pow_mul,mul_comm]
      _ = _ := by rw [hb]
  apply hx
  apply isOfFinOrder_iff_pow_eq_one.mpr
  refine ⟨b-a,by omega,?_⟩
  apply mul_right_cancel (b := x^a)
  rw [← pow_add,Nat.sub_add_cancel hab.le,one_mul,h]

variable {μ : Measure Circle} [IsFiniteMeasure μ] {c V : ℕ → ℝ}
theorem Represents.no_irrational_atom (R : Represents μ c) (D : CorrelationData V c)
    {x : Circle} (hx : ¬ IsOfFinOrder x) : μ.real {x} = 0 := by
  apply irrational_zero measureReal_nonneg (fun d => μ.real (fibre d x)) _
    (fun _ => measureReal_nonneg)
  · intro d hd
    rw [mul_comm]
    exact (div_le_iff₀ (by positivity : 0 < (d:ℝ))).mp (R.lift_atom D d hd x)
  · apply summable_of_sum_le (c:=μ.real Set.univ) (fun _ => measureReal_nonneg)
    intro s
    have h : (s : Set ℕ).PairwiseDisjoint (fun d => fibre d x) :=
      fun _ _ _ _ hne => fibre_disjoint hx hne
    rw [← measureReal_biUnion_finset h (fun d _ => fibre_meas d x)]
    exact measureReal_mono (Set.subset_univ _)

lemma Represents.peak_one (R : Represents μ c) (n d : ℕ) :
    ∫ z, peak n d 1 z ∂μ = quad c (range n) (fun _ => 1) d / (n:ℝ)^2 := by
  unfold peak
  rw [integral_div,R.wave_formula]
  simp [tone,quad]

lemma Represents.block_zero (R : Represents μ c) (D : CorrelationData V c) :
    Tendsto (fun n : ℕ => V n / (n:ℝ)^2) atTop (𝓝 (μ.real {1})) := by
  have h := fibre_limit μ 1 1
  simp_rw [fibre_one,R.peak_one] at h
  simp_rw [D.blocks]
  exact h

theorem Represents.parity (R : Represents μ c) (D : CorrelationData V c)
    (h0 : μ.real {1} = 0) : μ.real (fibre 2 1) = 0 := by
  have hv := R.block_zero D
  rw [h0] at hv
  have ht : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
    tendsto_atTop_mono (f:=id) (fun n => by dsimp;omega) tendsto_id
  have hb := ((hv.comp ht).const_mul (8:ℝ)).add (hv.const_mul (3/2))
  rw [mul_zero,mul_zero,add_zero] at hb
  apply le_antisymm _ measureReal_nonneg
  apply le_of_tendsto_of_tendsto (fibre_limit μ 2 1) hb
  apply Eventually.of_forall
  intro n
  dsimp only [Function.comp_apply]
  rw [R.peak_one]
  apply (div_le_div_of_nonneg_right (D.parity n) (sq_nonneg (n:ℝ))).trans
  rw [Nat.cast_mul,Nat.cast_ofNat,mul_pow]
  exact le_of_eq (by ring)
#print axioms E67.Represents.no_irrational_atom
#print axioms E67.Represents.parity
end E67
end
end

/- Erdos67.TestCoeffs -/
section
open Finset Filter Topology Real Classical
noncomputable section
namespace E67
set_option maxHeartbeats 1000000

open MeasureTheory ComplexConjugate

open scoped E67

namespace Tests
def pairs (n : ℕ) := range n ×ˢ range n
def gap (p : ℕ × ℕ) := lag p.1 p.2
lemma maps (n : ℕ) : ∀ i ∈ pairs n, gap i ∈ range n := by
  rintro ⟨i,j⟩ hij
  obtain ⟨hi,hj⟩ := mem_product.mp hij
  simp only [mem_range] at hi hj
  simp only [gap,lag,mem_range]
  omega

def coeff (x : Circle) (p : ℕ × ℕ) := (tone x p.1 * conj (tone x p.2)).re
def g (n : ℕ) (x : Circle) (k : ℕ) :=
  (∑ p ∈ (pairs n).filter (fun p => gap p = k), coeff x p) / (n:ℝ)^2

lemma small (n : ℕ) (x : Circle) : ∑ k ∈ range n, |g n x k| ≤ 1 := by
  have h (p : ℕ × ℕ) : |coeff x p| ≤ 1 := by
    apply (Complex.abs_re_le_norm _).trans
    simp [tone,norm_inv,norm_pow]
  calc
    _ ≤ ∑ k ∈ range n, ∑ p ∈ (pairs n).filter (fun p => gap p = k), |coeff x p| / (n:ℝ)^2 := by
      apply sum_le_sum
      intro k _
      rw [g,abs_div,abs_of_nonneg (sq_nonneg (n:ℝ)),← sum_div]
      exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) (sq_nonneg _)
    _ = ∑ p ∈ pairs n, |coeff x p| / (n:ℝ)^2 :=
      sum_fiberwise_of_maps_to (maps n) (fun p => |coeff x p| / (n:ℝ)^2)
    _ ≤ ∑ _p ∈ pairs n, 1 / (n:ℝ)^2 :=
      sum_le_sum fun p _ => div_le_div_of_nonneg_right (h p) (sq_nonneg _)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,pairs,card_product,card_range,Nat.cast_mul,← sq,← mul_div_assoc,mul_one]
      exact div_self_le_one _

lemma identity {μ : Measure Circle} [IsFiniteMeasure μ] {c : ℕ → ℝ} (R : Represents μ c)
    (n : ℕ) (x : Circle) (d : ℕ) :
    ∑ k ∈ range n, g n x k * c (d*k) = ∫ z, peak n d x z ∂μ := by
  unfold peak
  rw [integral_div,R.wave_formula]
  calc
    _ = ∑ k ∈ range n, ∑ p ∈ (pairs n).filter (fun p => gap p = k),
          coeff x p * c (d * gap p) / (n:ℝ)^2 := by
      apply sum_congr rfl
      intro k _
      rw [g,div_mul_eq_mul_div,sum_mul,sum_div]
      apply sum_congr rfl
      intro p hp
      rw [(mem_filter.mp hp).2]
    _ = ∑ p ∈ pairs n, coeff x p * c (d*gap p) / (n:ℝ)^2 :=
      sum_fiberwise_of_maps_to (maps n) (fun p => coeff x p * c (d*gap p) / (n:ℝ)^2)
    _ = _ := by
      rw [← sum_div,pairs,sum_product]
      apply congrArg (fun r => r / (n:ℝ)^2)
      simp only [quad,← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      simp only [gap,coeff,Complex.mul_re,Complex.conj_re,Complex.conj_im]
      ring
end Tests
end E67
end
end

/- Erdos67.Uniformity -/
section
open Finset Filter Topology Real Classical
noncomputable section
namespace E67
set_option maxHeartbeats 1000000

open MeasureTheory ComplexConjugate

open scoped E67

def basePoint (q : ℕ) : Circle := if h : 0 < q then pointRoot q h else 1
def ratPoint (q i : ℕ) := basePoint q ^ i
def atom (μ : Measure Circle) (q i : ℕ) := μ.real {ratPoint q i}
lemma atom_nn (μ : Measure Circle) (q i : ℕ) : 0 ≤ atom μ q i := measureReal_nonneg
lemma coe_base {q : ℕ} (hq : 0 < q) : (basePoint q:ℂ) = root q := by
  rw [basePoint,dif_pos hq]; rfl
lemma primitive_base {q : ℕ} (hq : 0 < q) : IsPrimitiveRoot (basePoint q) q := by
  apply IsPrimitiveRoot.of_map_of_injective (f:=Circle.coeHom) _ Circle.coe_injective
  change IsPrimitiveRoot (basePoint q:ℂ) q
  rw [coe_base hq];exact omegaRoot hq
lemma rat_order {q i : ℕ} (hi : i ∈ unitsAt q) : orderOf (ratPoint q i) = q :=
  ((primitive_base (show 0 < q from Nat.zero_lt_of_lt (mem_range.mp (mem_filter.mp hi).1))).pow_of_coprime
    i (mem_filter.mp hi).2.symm).eq_orderOf.symm
lemma rat_pow {q : ℕ} (hq : 0 < q) (i p : ℕ) :
    ratPoint q i ^ p = ratPoint q ((p*i)%q) := by
  rw [ratPoint,ratPoint,← pow_mul,mul_comm i p]
  have h := pow_mod_orderOf (basePoint q) (p*i)
  rw [← (primitive_base hq).eq_orderOf] at h
  exact h.symm
lemma rat_index {q : ℕ} (hq : 0 < q) {z : Circle} (hz : z^q = 1) :
    ∃ i < q, ratPoint q i = z := by
  letI : NeZero q := ⟨hq.ne'⟩
  have he : (z:ℂ)^q = 1 := by rw [← Circle.coe_pow,hz,Circle.coe_one]
  obtain ⟨i,hi,e⟩ := (omegaRoot hq).eq_pow_of_pow_eq_one he
  refine ⟨i,hi,Circle.coe_injective ?_⟩
  rw [ratPoint,Circle.coe_pow,coe_base hq,e]
lemma rat_unit {z : Circle} (hz : IsOfFinOrder z) :
    ∃ q : ℕ, 0 < q ∧ ∃ i ∈ unitsAt q, ratPoint q i = z := by
  let q := orderOf z
  have hq : 0 < q := hz.orderOf_pos
  obtain ⟨i,hi,e⟩ := rat_index hq (pow_orderOf_eq_one z)
  refine ⟨q,hq,i,mem_filter.mpr ⟨mem_range.mpr hi,?_⟩,e⟩
  apply Nat.Coprime.symm
  apply ((primitive_base hq).pow_iff_coprime hq i).mp
  rw [← ratPoint,e]
  exact IsPrimitiveRoot.orderOf z

variable {μ : Measure Circle} [IsFiniteMeasure μ] {V c : ℕ → ℝ}
theorem Represents.tests (R : Represents μ c) : AtomTests c (atom μ) := by
  intro q hq i _ j _ ε he
  let x := ratPoint q j
  have hl := fibre_limit μ 1 x
  rw [fibre_one] at hl
  obtain ⟨n,hn,h⟩ := ((eventually_gt_atTop 0).and (hl.eventually_lt_const
    (lt_add_of_pos_right _ he))).exists
  refine ⟨n, Tests.g n x,Tests.small n x,?_,?_⟩
  · have e := Tests.identity R n x 1
    simp only [one_mul] at e
    exact e.le.trans h.le
  · intro p _ hp
    rw [Tests.identity R]
    have sub : {ratPoint q i} ⊆ fibre p x := by
      rw [Set.singleton_subset_iff]
      change ratPoint q i ^ p = ratPoint q j
      rw [rat_pow (by omega),hp]
    exact (measureReal_mono sub).trans (fibre_lower μ hn p x)

theorem Represents.equal_atoms (R : Represents μ c) (D : CorrelationData V c)
    {q : ℕ} (hq : 1 < q) {i j : ℕ} (hi : i ∈ unitsAt q) (hj : j ∈ unitsAt q) :
    μ.real {ratPoint q i} = μ.real {ratPoint q j} :=
  le_antisymm (elementary_uniform D.entropy R.tests hq hi hj)
    (elementary_uniform D.entropy R.tests hq hj hi)
#print axioms E67.Represents.equal_atoms
end E67
end
end

/- Erdos67.Denominators -/
section
open Finset Filter Topology Real Classical
noncomputable section
namespace E67
set_option maxHeartbeats 1000000

open MeasureTheory ComplexConjugate

open scoped E67

lemma base_mul {q d : ℕ} (hq : 0 < q) (hd : 0 < d) :
    basePoint (q*d) ^ d = basePoint q := by
  apply Circle.coe_injective
  rw [Circle.coe_pow,coe_base (Nat.mul_pos hq hd),coe_base hq,root,root,← Complex.exp_nat_mul]
  have h₀ : (d:ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have h₁ : (q:ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  rw [Nat.cast_mul]
  apply congrArg Complex.exp
  field_simp

lemma fibre_cover {q d : ℕ} (hq : 0 < q) (hd : 0 < d) {i : ℕ} (hi : i < q) :
    fibre d (ratPoint q i) ⊆ ⋃ j ∈ range d, {ratPoint (q*d) (i+j*q)} := by
  intro z hz
  change z^d = ratPoint q i at hz
  have h : z^(q*d) = 1 := by
    rw [mul_comm,pow_mul,hz,ratPoint,← pow_mul,mul_comm,pow_mul,(primitive_base hq).pow_eq_one,
      one_pow]
  obtain ⟨k,hk,rfl⟩ := rat_index (Nat.mul_pos hq hd) h
  have e : basePoint q ^ (k%q) = basePoint q ^ i := by
    have h₁ := pow_mod_orderOf (basePoint q) k
    rw [← (primitive_base hq).eq_orderOf] at h₁
    rw [ratPoint,ratPoint,← pow_mul,mul_comm k,pow_mul,base_mul hq hd] at hz
    exact h₁.trans hz
  have he := (primitive_base hq).pow_inj (Nat.mod_lt k hq) hi e
  apply Set.mem_iUnion.mpr
  refine ⟨k/q,Set.mem_iUnion.mpr ⟨mem_range.mpr ((Nat.div_lt_iff_lt_mul hq).mpr
    (by rw [mul_comm];exact hk)),?_⟩⟩
  rw [Set.mem_singleton_iff,← he,Nat.mul_comm (k/q),Nat.mod_add_div]

variable {μ : Measure Circle} [IsFiniteMeasure μ] {V c : ℕ → ℝ}
lemma Represents.lift_index (R : Represents μ c) (D : CorrelationData V c)
    (q d : ℕ) (hq : 0 < q) (hd : 0 < d) (i : ℕ) (hi : i ∈ unitsAt q) :
    atom μ q i ≤ d * ∑ j ∈ range d, atom μ (q*d) (i+j*q) := by
  rw [mul_comm,← div_le_iff₀ (by positivity : 0 < (d:ℝ))]
  apply (R.lift_atom D d hd (ratPoint q i)).trans
  apply (measureReal_mono (fibre_cover hq hd (mem_range.mp (mem_filter.mp hi).1)) (measure_ne_top μ _)).trans
  exact measureReal_biUnion_finset_le _ _

def atomWeight (μ : Measure Circle) (q : ℕ) := weightAt (atom μ) q
theorem Represents.levels (R : Represents μ c) (D : CorrelationData V c)
    {q d : ℕ} (hq : 0 < q) (hd : 0 < d)
    (hs : ∀ p : ℕ, p.Prime → p ∣ d → p ∣ q) :
    atomWeight μ q / d ≤ atomWeight μ (q*d) := by
  rw [div_le_iff₀ (by positivity),mul_comm]
  exact lift_level _ (atom_nn μ) hq hs (R.lift_index D q d hq hd)

lemma level_nonneg (μ : Measure Circle) (q : ℕ) : 0 ≤ atomWeight μ q :=
  sum_nonneg (s:=unitsAt q) fun i _ => atom_nn μ q i

def stratum (q : ℕ) := ⋃ i ∈ unitsAt q, {ratPoint q i}
lemma stratum_meas (q : ℕ) : MeasurableSet (stratum q) :=
  (unitsAt q).finite_toSet.measurableSet_biUnion (fun _ _ => measurableSet_singleton _)
lemma mem_stratum {z : Circle} {q : ℕ} (hz : z ∈ stratum q) : orderOf z = q := by
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hz
  obtain ⟨hi,hz⟩ := Set.mem_iUnion.mp hi
  rw [Set.mem_singleton_iff] at hz
  rw [hz]
  exact rat_order hi
lemma stratum_disjoint {q d : ℕ} (hne : q ≠ d) : Disjoint (stratum q) (stratum d) :=
  Set.disjoint_left.mpr (fun _ hq hd => hne ((mem_stratum hq).symm.trans (mem_stratum hd)))
lemma rat_disjoint (q : ℕ) :
    (unitsAt q : Set ℕ).PairwiseDisjoint (fun i => ({ratPoint q i} : Set Circle)) := by
  intro i hi j hj hn
  have hi' := mem_range.mp (mem_filter.mp hi).1
  have hj' := mem_range.mp (mem_filter.mp hj).1
  apply Set.disjoint_left.mpr
  intro z h₁ h₂
  exact hn ((primitive_base (Nat.zero_lt_of_lt hi')).pow_inj hi' hj'
    ((Set.mem_singleton_iff.mp h₁).symm.trans (Set.mem_singleton_iff.mp h₂)))

lemma level_mass (μ : Measure Circle) [IsFiniteMeasure μ] (q : ℕ) :
    μ.real (stratum q) = atomWeight μ q :=
  measureReal_biUnion_finset (rat_disjoint q) (fun _ _ => measurableSet_singleton _) (fun _ _ => measure_ne_top μ _)

lemma level_sum (μ : Measure Circle) [IsFiniteMeasure μ] : Summable (fun n => atomWeight μ (n+1)) := by
  apply summable_of_sum_le (c:=μ.real Set.univ) (fun _ => level_nonneg μ _)
  intro s
  have h : (s : Set ℕ).PairwiseDisjoint (fun n => stratum (n+1)) :=
    fun _ _ _ _ he => stratum_disjoint (by omega)
  simp_rw [← level_mass μ]
  rw [← measureReal_biUnion_finset h (fun _ _ => stratum_meas _) (fun _ _ => measure_ne_top μ _)]
  exact measureReal_mono (Set.subset_univ _)
#print axioms E67.Represents.levels
end E67
end
end

/- Erdos67.Decompose -/
section
open Finset Filter Topology Real Classical
noncomputable section
namespace E67
set_option maxHeartbeats 1000000

open MeasureTheory ComplexConjugate

open scoped E67

def periodicPoints := ⋃ n : ℕ, stratum (n+1)
lemma periodic_meas : MeasurableSet periodicPoints := MeasurableSet.iUnion fun _ => stratum_meas _
lemma mem_periodic (z : Circle) : z ∈ periodicPoints ↔ IsOfFinOrder z := by
  constructor
  · intro h
    obtain ⟨n,hn⟩ := Set.mem_iUnion.mp h
    have ht := mem_stratum hn
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n+1,by omega,ht ▸ pow_orderOf_eq_one z⟩
  · intro h
    obtain ⟨q,hq,i,hi,e⟩ := rat_unit h
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
    exact Set.mem_iUnion.mpr ⟨n,Set.mem_iUnion.mpr
      ⟨i,Set.mem_iUnion.mpr ⟨hi,Set.mem_singleton_iff.mpr e.symm⟩⟩⟩

abbrev remainder (μ : Measure Circle) := μ.restrict periodicPointsᶜ
variable {μ : Measure Circle} [IsFiniteMeasure μ] {c V : ℕ → ℝ}
theorem Represents.diffuse (R : Represents μ c) (D : CorrelationData V c) :
    NullSingletonClass (remainder μ) := by
  constructor
  intro z
  rw [remainder,Measure.restrict_apply (measurableSet_singleton z)]
  by_cases h : z ∈ periodicPoints
  · have hd : {z} ∩ periodicPointsᶜ = ∅ := by
      ext y
      simp only [Set.mem_inter_iff,Set.mem_singleton_iff,Set.mem_compl_iff,Set.notMem_empty,
        iff_false]
      rintro ⟨rfl,hz⟩
      exact hz h
    rw [hd,measure_empty]
  · have hz := R.no_irrational_atom D (mt (mem_periodic z).mpr h)
    exact measure_mono_null Set.inter_subset_left ((measureReal_eq_zero_iff (measure_ne_top _ _)).mp hz)

def sectionSum (μ : Measure Circle) (f : Circle → ℝ) (q : ℕ) :=
  ∑ i ∈ unitsAt q, atom μ q i * f (ratPoint q i)

omit [IsFiniteMeasure μ] in
lemma section_integral {f : Circle → ℝ} (hf : Integrable f μ) (q : ℕ) :
    ∫ z in stratum q, f z ∂μ = sectionSum μ f q := by
  unfold stratum
  rw [integral_biUnion_finset _ (fun i _ => measurableSet_singleton _) (rat_disjoint q)
    (fun _ _ => hf.integrableOn)]
  simp only [integral_singleton,smul_eq_mul,sectionSum,atom]

omit [IsFiniteMeasure μ] in
lemma decompose {f : Circle → ℝ} (hf : Integrable f μ) :
    HasSum (fun n => sectionSum μ f (n+1)) ((∫ z, f z ∂μ) - (∫ z, f z ∂remainder μ)) := by
  have hd : Pairwise (Function.onFun Disjoint (fun n => stratum (n+1))) :=
    fun _ _ h => stratum_disjoint (by omega)
  have h := hasSum_integral_iUnion (fun n => stratum_meas (n+1)) hd hf.integrableOn
  simp_rw [section_integral hf] at h
  rw [← integral_add_compl periodic_meas hf,remainder,add_sub_cancel_right]
  exact h

def cosine (h : ℕ) (z : Circle) : ℝ := ((z:ℂ)^h).re
def coef (μ : Measure Circle) (h : ℕ) := ∫ z, cosine h z ∂μ
def rational (μ : Measure Circle) (c : ℕ → ℝ) (h : ℕ) := c h - coef (remainder μ) h
def kernel (q i : ℕ) := (ratPoint q i : ℂ).re
lemma kernel_small (q i : ℕ) : |kernel q i| ≤ 1 :=
  (Complex.abs_re_le_norm _).trans (Circle.norm_coe _).le
lemma cos_cont (h : ℕ) : Continuous (cosine h) := Complex.continuous_re.comp (circ_cont.pow h)
lemma coef_zero (μ : Measure Circle) : coef μ 0 = μ.real Set.univ := by
  simp [coef,cosine,integral_const]
lemma coef_bound (μ : Measure Circle) [IsFiniteMeasure μ] (h : ℕ) :
    |coef μ h| ≤ μ.real Set.univ := by
  rw [← Real.norm_eq_abs]
  apply le_trans (norm_integral_le_of_norm_le (μ:=μ) (integrable_const (1:ℝ)) _)
  · simp [integral_const]
  · refine Eventually.of_forall fun z => ?_
    rw [Real.norm_eq_abs]
    apply (Complex.abs_re_le_norm _).trans
    rw [norm_pow,Circle.norm_coe,one_pow]
lemma Represents.coeff (R : Represents μ c) (h : ℕ) : coef μ h = c h := by
  have hh := integral_re (circleInt (μ:=μ) (circ_cont.pow h))
  exact hh.trans ((congrArg Complex.re (R h)).trans (Complex.ofReal_re _))

lemma Represents.series (R : Represents μ c) (h : ℕ) :
    HasSum (fun n => piece (atom μ) kernel (n+1) h) (rational μ c h) := by
  have hs := decompose (μ:=μ) (circleInt (cos_cont h))
  change HasSum _ (coef μ h - coef (remainder μ) h) at hs
  rw [R.coeff] at hs
  apply hs.congr_fun
  intro n
  unfold piece sectionSum
  apply sum_congr rfl
  intro i _
  rw [kernel,cosine,← Circle.coe_pow,rat_pow (by omega)]
lemma Represents.total_mass [IsProbabilityMeasure μ] (R : Represents μ c) :
    HasSum (fun n => atomWeight μ (n+1)) (1-(c 0 - rational μ c 0)) := by
  have hs := R.series 0
  have h : c 0 = 1 := by rw [← R.coeff,coef_zero,probReal_univ]
  rw [h,sub_sub_cancel]
  apply hs.congr_fun
  intro n
  simp [atomWeight,weightAt,piece,kernel,ratPoint]
end E67
end
end

/- Erdos67.Energy -/
section
open Finset Filter Topology Real Classical
noncomputable section
namespace E67
set_option maxHeartbeats 1000000

open MeasureTheory ComplexConjugate

open scoped E67

def square (h : ℕ) (z : Circle) := ‖∑ i ∈ range h, (z:ℂ)^i‖^2
lemma square_nn (h : ℕ) (z : Circle) : 0 ≤ square h z := sq_nonneg _
lemma square_cont (h : ℕ) : Continuous (square h) :=
  (continuous_finsetSum (range h) (fun i _ => circ_cont.pow i)).norm.pow _
lemma square_at_one (h : ℕ) : square h 1 = (h:ℝ)^2 := by
  simp [square]
lemma square_at_root {q : ℕ} (hq : 0 < q) (h : ℕ) :
    square h (ratPoint q 1) = energy q h := by
  simp only [square,energy,ratPoint,pow_one,coe_base hq]

lemma freq_re (i j : ℕ) (z : Circle) : (freq i j z).re = cosine (lag i j) z := by
  rcases le_total j i with h|h
  · rw [freq_lag h];rfl
  · rw [freq_swap j i,Complex.conj_re,freq_lag h,lag_comm];rfl

lemma square_expansion (h : ℕ) (z : Circle) :
    square h z = ∑ i ∈ range h, ∑ j ∈ range h, cosine (lag i j) z := by
  have ht := wave_sq (range h) (fun _ => 1) 1 z
  simpa only [square,wave,one_mul,map_one,Complex.re_sum,freq_re] using ht

variable {μ : Measure Circle} [IsFiniteMeasure μ] {c V : ℕ → ℝ}
lemma integrate_square (h : ℕ) :
    ∫ z, square h z ∂μ = ∑ i ∈ range h, ∑ j ∈ range h, coef μ (lag i j) := by
  have hf (i j : ℕ) : Integrable (cosine (lag i j)) μ := circleInt (cos_cont _)
  simp_rw [square_expansion]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hf i j))]
  apply sum_congr rfl
  intro i _
  exact integral_finsetSum _ (fun j _ => hf i j)

lemma white_square (hz : ∀ h, 0 < h → coef μ h = 0) (n : ℕ) :
    ∫ z, square n z ∂μ = μ.real Set.univ * n := by
  rw [integrate_square]
  have e (i j : ℕ) : coef μ (lag i j) = if i = j then μ.real Set.univ else 0 := by
    split
    · rename_i h
      subst j
      simp [lag,coef_zero]
    · apply hz
      unfold lag
      omega
  simp only [e,sum_ite_eq]
  rw [sum_congr rfl (g:=fun _ => μ.real Set.univ) (fun _ hi => if_pos hi)]
  rw [sum_const,card_range,nsmul_eq_mul,mul_comm]

def levelEnergy (μ : Measure Circle) (q h : ℕ) := sectionSum μ (square h) q

lemma levelEnergy_pos (μ : Measure Circle) (q h : ℕ) : 0 ≤ levelEnergy μ q h := by
  unfold levelEnergy sectionSum
  exact sum_nonneg fun i _ => mul_nonneg (atom_nn _ _ _) (square_nn _ _)

lemma units_one : unitsAt 1 = {0} := by ext; simp [unitsAt]
lemma mass_one (μ : Measure Circle) : atomWeight μ 1 = μ.real {1} := by
  simp [atomWeight,weightAt,units_one,atom,ratPoint]
lemma levelEnergy_one (μ : Measure Circle) (h : ℕ) :
    levelEnergy μ 1 h = atomWeight μ 1 * (h:ℝ)^2 := by
  simp [levelEnergy,sectionSum,units_one,atomWeight,weightAt,ratPoint,square_at_one]

lemma levelEnergy_single (μ : Measure Circle) {q : ℕ} (hq : 1 < q) (h : ℕ) :
    atom μ q 1 * energy q h ≤ levelEnergy μ q h := by
  rw [← square_at_root (show 0 < q by omega)]
  have h1 : 1 ∈ unitsAt q := mem_filter.mpr ⟨mem_range.mpr hq, Nat.coprime_one_right q⟩
  exact single_le_sum (f:=fun i => atom μ q i * square h (ratPoint q i))
    (fun i _ => mul_nonneg (atom_nn _ _ _) (square_nn _ _)) h1

lemma Represents.block_series (R : Represents μ c) (D : CorrelationData V c) (h : ℕ) :
    HasSum (fun n => levelEnergy μ (n+1) h)
      (V h - ∫ z, square h z ∂remainder μ) := by
  have e : (∫ z, square h z ∂μ) = V h := R.blocks D h
  rw [← e]
  exact decompose (circleInt (square_cont h))

lemma Represents.energy_le (R : Represents μ c) (D : CorrelationData V c) (h : ℕ)
    (s : Finset ℕ) (hs : ∀ q ∈ s, 0 < q) :
    (∑ q ∈ s, levelEnergy μ q h) ≤ V h := by
  have H := R.block_series D h
  have he : ∑ q ∈ s, levelEnergy μ q h =
      ∑ k ∈ s.image Nat.pred, levelEnergy μ (k+1) h := by
    have hi : Set.InjOn Nat.pred ↑s := by
      intro i hi j hj h
      have hi₀ := hs i hi
      have hpos := hs j hj
      simp only [Nat.pred_eq_sub_one] at h
      omega
    rw [sum_image hi]
    exact sum_congr rfl fun q hq => by rw [show q.pred+1 = q from Nat.succ_pred_eq_of_pos (hs q hq)]
  rw [he]
  have hh := H.summable.sum_le_tsum (s.image Nat.pred) (fun i _ => levelEnergy_pos μ _ _)
  rw [H.tsum_eq] at hh
  apply hh.trans
  exact sub_le_self _ (integral_nonneg (square_nn _))
end E67
end
end

/- Erdos67.Bridge -/
section
open Finset Filter Topology Real Classical
noncomputable section
namespace E67
set_option maxHeartbeats 1000000

open MeasureTheory ComplexConjugate

open scoped E67

/-- Ordinary prime averages for the real Fourier coefficients of an
atomless measure. The subsequent reduction explicitly takes this as a premise. -/
def PrimeMean (ν : Measure Circle) : Prop :=
  ∀ h : ℕ, 0 < h → ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
    |∑ i ∈ range n, piTerm i * coef ν (i*h)| ≤ ε * ∑ i ∈ range n, piTerm i

def PrimeMeanClaim : Prop :=
  ∀ ν : Measure Circle, IsFiniteMeasure ν → NullSingletonClass ν → PrimeMean ν

variable {μ : Measure Circle} [IsProbabilityMeasure μ] {V c : ℕ → ℝ}

lemma Represents.white (R : Represents μ c) (D : CorrelationData V c)
    (hm : PrimeMean (remainder μ)) (h : ℕ) (hh : 0 < h) : coef (remainder μ) h = 0 := by
  have e (j : ℕ) : c j - rational μ c j = coef (remainder μ) j := sub_sub_cancel _ _
  rw [← e h]
  apply residual_zero D.entropy hh (by norm_num : (0:ℝ) ≤ 2) _
    (stable_rational D.entropy R.tests (atom_nn μ) (level_sum μ) kernel_small R.series h)
  · simp_rw [e]
    exact hm h hh
  · intro p _
    have h1 : (remainder μ).real Set.univ ≤ 1 := by
      rw [remainder,measureReal_restrict_apply MeasurableSet.univ]
      exact measureReal_le_one
    rw [e,e]
    exact (abs_sub _ _).trans ((add_le_add ((coef_bound _ _).trans h1)
      ((coef_bound _ _).trans h1)).trans (by norm_num))

lemma Represents.exact_energy (R : Represents μ c) (D : CorrelationData V c)
    (hm : PrimeMean (remainder μ)) (h : ℕ) :
    HasSum (fun i => levelEnergy μ (i+1) h)
      (V h - (remainder μ).real Set.univ * h) := by
  rw [← white_square (R.white D hm) h]
  exact R.block_series D h

def Represents.toSpectrum (R : Represents μ c) (D : CorrelationData V c)
    (hm : PrimeMean (remainder μ)) : Spectrum V where
  w := atomWeight μ
  alpha := (remainder μ).real Set.univ
  nonneg := level_nonneg μ
  total := by
    have h := R.total_mass
    rw [rational,sub_sub_cancel,coef_zero] at h
    exact h
  uniform := by
    intro h
    apply sub_nonneg.mp
    have e := R.exact_energy D hm h
    rw [← e.tsum_eq]
    exact tsum_nonneg fun _ => levelEnergy_pos _ _ _
  zero := by
    intro h
    have e := R.energy_le D h {1} (by simp)
    rwa [sum_singleton,levelEnergy_one] at e
  powers := by
    intro q hq i
    have hp : 0 < q := by omega
    have hl := R.levels D hp (pow_pos hp i) (fun p pr => pr.dvd_of_dvd_pow)
    rw [div_le_iff₀ (by positivity),mul_comm] at hl
    rw [pow_succ',Nat.cast_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left hl (by positivity)
  atoms := by
    intro h s hs
    apply le_trans _ (R.energy_le D h s (fun q hq => Nat.zero_lt_of_lt (hs q hq)))
    apply sum_le_sum
    intro q hq
    rw [atomWeight,unit_mass D.entropy R.tests (hs q hq)]
    exact levelEnergy_single μ (hs q hq) h

/-- The remaining external input to this qualitative reduction is confined
to an ordinary prime mean for arbitrary atomless measures on the circle. -/
theorem discrepancy_of_prime_mean (prime_mean : PrimeMeanClaim)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {u : ℕ → E}
    (hu : ∀ n, 0 < n → ‖u n‖ = 1) (C : ℝ) (hc : 0 ≤ C) :
    ∃ d m : ℕ, 1 ≤ d ∧ 1 ≤ m ∧ C < ‖∑ i ∈ range m, u ((i+1)*d)‖ := by
  apply conditional_discrepancy hu _ C hc
  intro V φ hp hv
  obtain ⟨c,D⟩ := correlation_data hu hp hv
  obtain ⟨μ,R⟩ := herglotz D
  exact ⟨R.toSpectrum D (prime_mean _ inferInstance (R.diffuse D))⟩

#print axioms E67.discrepancy_of_prime_mean
end E67
end
end

/- Erdos67.Wiener -/
section
open Finset Filter Topology Real Classical
noncomputable section
namespace E67
set_option maxHeartbeats 1000000

open MeasureTheory ComplexConjugate

open scoped E67

def fourier (ν : Measure Circle) (h : ℕ) := ∫ z : Circle, (z:ℂ)^h ∂ν
def quotient (h : ℕ) (w : Circle × Circle) := w.1^h / w.2^h
def kernelAve (h n : ℕ) (w : Circle × Circle) : ℂ :=
  (∑ k ∈ range n, (quotient h w:ℂ)^k)/(n:ℂ)
lemma quotient_cont (h : ℕ) : Continuous (quotient h) :=
  (continuous_fst.pow h).div' (continuous_snd.pow h)
lemma kernelAve_cont (h n : ℕ) : Continuous (kernelAve h n) :=
  (continuous_finsetSum _ (fun i _ => (circ_cont.comp (quotient_cont h)).pow i)).div_const _
lemma kernelAve_bound (h n : ℕ) (w : Circle × Circle) :
    ‖kernelAve h n w‖ ≤ 1 := by
  rw [kernelAve,norm_div,Complex.norm_natCast]
  apply (div_le_div_of_nonneg_right (norm_sum_le _ _) (by positivity)).trans
  simp only [norm_pow,Circle.norm_coe,one_pow,sum_const,card_range,nsmul_eq_mul,mul_one]
  exact div_self_le_one _
lemma kernelAve_limit (h : ℕ) (w : Circle × Circle) (hw : quotient h w ≠ 1) :
    Tendsto (fun n => kernelAve h n w) atTop (𝓝 0) := by
  have hx : (quotient h w:ℂ) ≠ 1 := by rwa [Ne,Circle.coe_eq_one]
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hl := (tendsto_natCast_atTop_atTop (R:=ℝ)).const_div_atTop (2 / ‖(quotient h w:ℂ)-1‖)
  apply squeeze_zero (fun _ => norm_nonneg _) _ hl
  intro n
  rw [kernelAve,norm_div,Complex.norm_natCast,geom_sum_eq hx,norm_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply div_le_div_of_nonneg_right _ (norm_nonneg _)
  apply (norm_sub_le _ _).trans
  rw [norm_pow,Circle.norm_coe,one_pow,norm_one]
  norm_num

variable (ν : Measure Circle) [IsFiniteMeasure ν]
lemma quotient_ae [NullSingletonClass ν] {h : ℕ} (hh : 0 < h) :
    ∀ᵐ w ∂ν.prod ν, quotient h w ≠ 1 := by
  have he : MeasurableSet {w | quotient h w ≠ 1} :=
    (isClosed_eq (quotient_cont h) continuous_const).isOpen_compl.measurableSet
  apply (Measure.ae_prod_iff_ae_ae he).mpr
  refine Eventually.of_forall fun z => ?_
  rw [ae_iff]
  apply Set.Finite.measure_zero
  apply ((range h).finite_toSet.image (fun i => z / ratPoint h i)).subset
  intro t ht
  have e : (z/t)^h = 1 := by
    rw [div_pow]
    exact not_ne_iff.mp ht
  obtain ⟨i,hi,hi'⟩ := rat_index hh e
  exact ⟨i,mem_range.mpr hi,by dsimp only;rw [hi',div_div_cancel]⟩

lemma quotient_int (h k : ℕ) :
    ∫ w, (quotient h w:ℂ)^k ∂ν.prod ν = (‖fourier ν (k*h)‖^2 : ℝ) := by
  have he (w : Circle × Circle) : (quotient h w:ℂ)^k =
      (w.1:ℂ)^(k*h) * conj ((w.2:ℂ)^(k*h)) := by
    rw [← Circle.coe_pow,quotient,div_pow,← pow_mul,← pow_mul,mul_comm h k,
      div_eq_mul_inv,Circle.coe_mul,Circle.coe_inv_eq_conj,Circle.coe_pow,Circle.coe_pow]
  simp_rw [he]
  refine (integral_prod_mul (μ:=ν) (ν:=ν) (fun z : Circle => (z:ℂ)^(k*h)) (fun z : Circle => conj ((z:ℂ)^(k*h)))).trans ?_
  have hc : (∫ z : Circle, conj ((z:ℂ)^(k*h)) ∂ν) = conj (fourier ν (k*h)) := integral_conj
  apply (congrArg ((fourier ν (k*h)) * ·) hc).trans
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq]

lemma kernelAve_int (h n : ℕ) :
    ∫ w, kernelAve h n w ∂ν.prod ν =
      (((∑ k ∈ range n, ‖fourier ν (k*h)‖^2)/(n:ℝ) : ℝ):ℂ) := by
  unfold kernelAve
  apply (integral_div _ _).trans
  rw [Complex.ofReal_div,Complex.ofReal_natCast,Complex.ofReal_sum]
  have hf (k : ℕ) : Integrable (fun w => (quotient h w:ℂ)^k) (ν.prod ν) :=
    ((circ_cont.comp (quotient_cont h)).pow k).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  apply congrArg (fun z : ℂ => z/(n:ℂ))
  refine (integral_finsetSum (range n) (fun k _ => hf k)).trans ?_
  exact sum_congr rfl (fun k _ => quotient_int ν h k)

theorem wiener [NullSingletonClass ν] {h : ℕ} (hh : 0 < h) :
    Tendsto (fun n : ℕ => (∑ k ∈ range n, ‖fourier ν (k*h)‖^2)/(n:ℝ)) atTop (𝓝 0) := by
  have ht : Tendsto (fun n => ∫ w, kernelAve h n w ∂ν.prod ν) atTop
      (𝓝 (∫ _w, (0:ℂ) ∂ν.prod ν)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => 1)
    · exact fun n => (kernelAve_cont h n).aestronglyMeasurable
    · exact integrable_const _
    · exact fun n => Eventually.of_forall (kernelAve_bound h n)
    · exact (quotient_ae ν hh).mono fun w hw => kernelAve_limit h w hw
  have hr := (Complex.continuous_re.tendsto _).comp ht
  simpa only [Function.comp_def,kernelAve_int,integral_zero,Complex.ofReal_re,Complex.zero_re] using hr
#print axioms E67.wiener
end E67
end
end

/- Erdos67.PairMean -/
section
open Finset Filter Topology Real Classical
noncomputable section
namespace E67
set_option maxHeartbeats 1000000

open MeasureTheory ComplexConjugate

open scoped E67

variable (ν : Measure Circle) [IsFiniteMeasure ν]
lemma integral_sq_estimate {f : Circle → ℂ} (hf : Continuous f) :
    (∫ z, (f z).re ∂ν)^2 ≤ (ν.real Set.univ+1) * ∫ z, ‖f z‖^2 ∂ν := by
  let M := ν.real Set.univ+1
  let a := ∫ z, (f z).re ∂ν
  have hM : 0 < M := add_pos_of_nonneg_of_pos measureReal_nonneg one_pos
  have hi : Integrable (fun z => M^2 * ‖f z‖^2) ν :=
    circleInt (continuous_const.mul (hf.norm.pow 2))
  have hj : Integrable (fun z => (2*M*a) * (f z).re) ν :=
    circleInt (continuous_const.mul (Complex.continuous_re.comp hf))
  have hp : 0 ≤ ∫ z, (M^2 * ‖f z‖^2 - (2*M*a)*(f z).re) + a^2 ∂ν := by
    apply integral_nonneg
    intro z
    change 0 ≤ M^2 * ‖f z‖^2 - (2*M*a)*(f z).re + a^2
    have ht := pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm (f z)) 2
    rw [sq_abs] at ht
    nlinarith [sq_nonneg (M*(f z).re-a),mul_le_mul_of_nonneg_left ht (sq_nonneg M)]
  have hk : Integrable (fun z => M^2 * ‖f z‖^2 - (2*M*a)*(f z).re) ν := hi.sub hj
  rw [integral_add hk (integrable_const _),integral_sub hi hj,
    integral_const_mul,integral_const_mul,integral_const,smul_eq_mul] at hp
  change 0 ≤ M^2 * _ - 2*M*a*a + ν.real Set.univ * a^2 at hp
  change a^2 ≤ M * _
  apply (mul_le_mul_iff_right₀ hM).mp
  have h : ν.real Set.univ = M - 1 := by unfold M;ring
  rw [h] at hp
  nlinarith [sq_nonneg a]

def primeSet (n : ℕ) := (range n).filter Nat.Prime
def pairFreq (n k : ℕ) := (((primeSet n ×ˢ primeSet n).filter
    (fun x => Tests.gap x = k)).card : ℝ)
def pairCount (n : ℕ) := ∑ k ∈ range n, pairFreq n k ^2
def fourierCount (ν : Measure Circle) (n h : ℕ) :=
  ∑ k ∈ range n, ‖fourier ν (k*h)‖^2
lemma pairFreq_sum (n : ℕ) (f : ℕ → ℝ) :
    ∑ i ∈ primeSet n, ∑ j ∈ primeSet n, f (lag i j) =
      ∑ k ∈ range n, pairFreq n k * f k := by
  have h : ∀ x ∈ primeSet n ×ˢ primeSet n, Tests.gap x ∈ range n := by
    intro x hx
    obtain ⟨h1,h2⟩ := mem_product.mp hx
    exact Tests.maps n x (mem_product.mpr ⟨(mem_filter.mp h1).1,(mem_filter.mp h2).1⟩)
  have e := sum_fiberwise_of_maps_to h (fun x => f (Tests.gap x))
  rw [sum_product] at e
  apply e.symm.trans
  apply sum_congr rfl
  intro k _
  rw [pairFreq,← nsmul_eq_mul,← sum_const]
  exact sum_congr rfl fun x hx => congrArg f (mem_filter.mp hx).2

def primeWave (n h : ℕ) := wave (primeSet n) (fun _ => 1) h
lemma primeWave_cont (n h : ℕ) : Continuous (primeWave n h) := wave_cont _ _ _
lemma primeWave_int (n h : ℕ) :
    (∫ z, (primeWave n h z).re ∂ν) = ∑ i ∈ range n, piTerm i * coef ν (i*h) := by
  have e (z : Circle) : (primeWave n h z).re = ∑ i ∈ primeSet n, cosine (i*h) z := by
    simp only [primeWave,wave,Complex.re_sum,one_mul,cosine,mul_comm h]
  simp_rw [e]
  rw [integral_finsetSum _ (fun i _ => circleInt (μ:=ν) (cos_cont (i*h))),primeSet,sum_filter]
  simp [piTerm,ite_mul,coef]

lemma primeWave_sq (n h : ℕ) :
    (∫ z, ‖primeWave n h z‖^2 ∂ν) =
      ∑ k ∈ range n, pairFreq n k * coef ν (k*h) := by
  have e (z : Circle) : ‖primeWave n h z‖^2 =
      ∑ i ∈ primeSet n, ∑ j ∈ primeSet n, cosine (lag i j * h) z := by
    have ht := wave_sq (primeSet n) (fun _ => 1) h z
    have hl (i j : ℕ) : lag (h*i) (h*j) = lag i j * h := by rw [lag_mul,mul_comm]
    simpa only [primeWave,map_one,one_mul,Complex.re_sum,freq_re,hl] using ht
  have hf (i j : ℕ) : Integrable (cosine (lag i j*h)) ν := circleInt (cos_cont _)
  simp_rw [e]
  rw [← pairFreq_sum n (fun k => coef ν (k*h))]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hf i j))]
  apply sum_congr rfl
  intro i _
  exact integral_finsetSum _ (fun j _ => hf i j)

lemma real_of_fourier (h : ℕ) : coef ν h = (fourier ν h).re :=
  integral_re (circleInt (μ:=ν) (circ_cont.pow h))

lemma average_power_four (n h : ℕ) :
    (∑ i ∈ range n, piTerm i * coef ν (i*h))^4 ≤
      (ν.real Set.univ+1)^2 * (pairCount n * fourierCount ν n h) := by
  have ht := integral_sq_estimate ν (primeWave_cont n h)
  rw [primeWave_int,primeWave_sq] at ht
  rw [show 4 = 2*2 from rfl,pow_mul]
  apply (pow_le_pow_left₀ (sq_nonneg _) ht 2).trans
  rw [mul_pow]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  apply (sum_mul_sq_le_sq_mul_sq _ _ _).trans
  apply mul_le_mul_of_nonneg_left _ (sum_nonneg fun i _ => sq_nonneg _)
  apply sum_le_sum
  intro k _
  rw [real_of_fourier,← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) _


def PairBound : Prop := ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
  n * pairCount n ≤ C * ((primeSet n).card : ℝ)^4

lemma pi_sum (n : ℕ) : ∑ i ∈ range n, piTerm i = ((primeSet n).card:ℝ) := by
  simp [primeSet,piTerm]

theorem prime_mean_of_count (hc : PairBound) : PrimeMeanClaim := by
  intro μ hf hn h hh ε he
  obtain ⟨C,hC,hp⟩ := hc
  let M := μ.real Set.univ + 1
  have ht := (wiener μ hh).const_mul (M^2*C)
  rw [mul_zero] at ht
  filter_upwards [hp,ht.eventually_lt_const (by positivity : 0 < ε^4),eventually_gt_atTop 0]
    with n hN hs h0
  change M^2*C*(fourierCount μ n h/n) < ε^4 at hs
  rw [pi_sum]
  apply (pow_le_pow_iff_left₀ (abs_nonneg _) (by positivity) (by decide : 4 ≠ 0)).mp
  rw [Even.pow_abs (by decide : Even 4)]
  apply (average_power_four μ n h).trans
  have hfc : 0 ≤ fourierCount μ n h := sum_nonneg fun _ _ => sq_nonneg _
  have hnr : 0 < (n:ℝ) := by exact_mod_cast h0
  have hle := (le_div_iff₀ hnr).mpr ((mul_comm _ _).le.trans hN)
  calc
    _ ≤ M^2 * ((C * ((primeSet n).card : ℝ)^4 / n) * fourierCount μ n h) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hle hfc) (sq_nonneg _)
    _ = M^2 * C * (fourierCount μ n h / n) * ((primeSet n).card : ℝ)^4 := by ring
    _ ≤ _ := by rw [mul_pow ε];exact mul_le_mul_of_nonneg_right hs.le (by positivity)
#print axioms E67.prime_mean_of_count
end E67
end
end

/- Erdos67.Lower -/
section
open Finset Filter Topology Real Classical
noncomputable section
namespace E67
set_option maxHeartbeats 1000000

namespace Sieve
lemma scale_choice (N : ℕ) (h : 1 ≤ N) :
    ∃ D : ℕ, 1 ≤ D ∧ D^100 ≤ N ∧ N < (D+1)^100 := by
  have hs : ∃ d : ℕ, N < (d+1)^100 :=
    ⟨N,(Nat.lt_succ_self N).trans_le (Nat.le_self_pow (by decide) _)⟩
  let D := Nat.find hs
  have hu : N < (D+1)^100 := Nat.find_spec hs
  have hD : 1 ≤ D := by
    by_contra! he
    rw [show D=0 by omega] at hu
    norm_num at hu
    omega
  refine ⟨D,hD,?_,hu⟩
  have he : ¬ N < (D-1+1)^100 := Nat.find_min hs (show D-1 < D by omega)
  rwa [Nat.sub_add_cancel hD,not_lt] at he

lemma harmonic_log (n : ℕ) : log ((n:ℝ)+1) ≤ Harm.J n := by
  induction n with
  | zero => simp [Harm.J,Harm.S]
  | succ n ih =>
    have h := log_le_sub_one_of_pos (by positivity : 0 < ((n:ℝ)+1+1)/(n+1:ℝ))
    rw [log_div (by positivity) (by positivity)] at h
    have e : ((n:ℝ)+1+1)/(n+1:ℝ) - 1 = 1/(n+1:ℝ) := by field_simp; ring
    rw [e] at h
    rw [Harm.J,Harm.S,sum_range_succ,Nat.cast_add_one]
    exact (sub_le_iff_le_add'.mp h).trans (add_le_add_left ih _)

lemma central_ge (n : ℕ) : 2^n ≤ n.centralBinom := by
  induction n with
  | zero => simp
  | succ n ih =>
    apply (mul_le_mul_iff_right₀ (by omega : 0 < n+1)).mp
    rw [Nat.succ_mul_centralBinom_succ,pow_succ']
    calc
      _ = (2*(n+1))*2^n := by ring
      _ ≤ _ := Nat.mul_le_mul (by omega) ih

lemma central_le {n N : ℕ} (hn : 0 < n) (h : 2*n < N) :
    n.centralBinom ≤ N ^ (primeSet N).card := by
  let f := fun p => p ^ n.centralBinom.factorization p
  have e : ∏ p ∈ primeSet (2*n+1), f p = n.centralBinom := by
    apply Eq.trans _ n.prod_pow_factorization_centralBinom
    apply prod_filter_of_ne
    intro p _ he
    by_contra hp
    apply he
    simp [f,Nat.factorization_eq_zero_of_not_prime n.centralBinom hp]
  rw [← e]
  have subset : primeSet (2*n+1) ⊆ primeSet N :=
    filter_subset_filter _ (range_mono h)
  calc
    _ ≤ ∏ _p ∈ primeSet (2*n+1), N := by
      apply Finset.prod_le_prod
      intro p _
      exact (Nat.pow_factorization_choose_le (p:=p) (k:=n) (by omega : 0 < 2*n)).trans h.le
    _ ≤ _ := by rw [prod_const]; exact Nat.pow_le_pow_right (by omega) (card_le_card subset)

lemma prime_lower {N D : ℕ} (hN : 3 ≤ N) (he : N < (D+1)^100) :
    (N:ℝ) ≤ 1000 * Harm.J D * (primeSet N).card := by
  let n := N/3
  have hn : 0 < n := by unfold n;omega
  have ha : 2*n < N := by unfold n;omega
  have hb : N ≤ 5*n := by unfold n;omega
  have h1 := (central_ge n).trans (central_le hn ha)
  have hl := log_le_log (by positivity : 0 < (2:ℝ)^n)
    (show (2:ℝ)^n ≤ (N:ℝ)^(primeSet N).card by exact_mod_cast h1)
  rw [log_pow,log_pow] at hl
  have h2 := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 1/2)
  rw [log_div (by norm_num) (by norm_num),log_one] at h2
  have hl2 : 1/2 ≤ log 2 := by linarith
  have hx := log_le_log (by positivity : 0 < (N:ℝ))
    (show (N:ℝ) ≤ ((D:ℝ)+1)^100 by exact_mod_cast he.le)
  rw [log_pow] at hx
  norm_num at hx
  have hy := (mul_le_mul_of_nonneg_left hl2 (Nat.cast_nonneg n)).trans hl
  have hz := hy.trans (mul_le_mul_of_nonneg_left
    (hx.trans (mul_le_mul_of_nonneg_left (harmonic_log D) (by norm_num))) (Nat.cast_nonneg _))
  linarith [show (N:ℝ) ≤ 5*n by exact_mod_cast hb]
end Sieve
end E67
end
end

/- Erdos67.Supports -/
section
open Finset Filter Topology Real Classical
noncomputable section
namespace E67
set_option maxHeartbeats 1000000

namespace Sieve

abbrev Support := Finset ℕ
def modulus (s : Support) := ∏ p ∈ s, p
def IsSupport (s : Support) := ∀ p ∈ s, Nat.Prime p
def family (D : ℕ) := (primeSet (D+1)).powerset.filter fun s => modulus s ≤ D

lemma IsSupport.pos {s : Support} (hs : IsSupport s) : 0 < modulus s :=
  prod_pos fun p hp => (hs p hp).pos
lemma IsSupport.union {s t : Support} (hs : IsSupport s) (ht : IsSupport t) : IsSupport (s ∪ t) :=
  fun p hp => (mem_union.mp hp).elim (hs p) (ht p)
lemma IsSupport.sub {s t : Support} (hs : IsSupport s) (ht : t ⊆ s) : IsSupport t :=
  fun p hp => hs p (ht hp)
lemma prime_le {s : Support} (hs : IsSupport s) (p : ℕ) (hp : p ∈ s) : p ≤ modulus s :=
  Nat.le_of_dvd hs.pos (dvd_prod_of_mem (fun i => i) hp)
lemma mem_family {s : Support} {D : ℕ} : s ∈ family D ↔ IsSupport s ∧ modulus s ≤ D := by
  rw [family,mem_filter,mem_powerset]
  constructor
  · rintro ⟨h,hD⟩
    exact ⟨fun _ hp => (mem_filter.mp (h hp)).2,hD⟩
  · rintro ⟨hs,hD⟩
    exact ⟨fun p hp => mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
      ((prime_le hs p hp).trans hD)),hs p hp⟩,hD⟩
lemma modulus_union {s t : Support} (hs : IsSupport s) :
    modulus (s ∪ t) ≤ modulus s * modulus t := by
  have h : 1 ≤ modulus (s ∩ t) := (hs.sub inter_subset_left).pos
  have e : modulus (s ∪ t) * modulus (s ∩ t) = modulus s * modulus t := prod_union_inter
  exact (Nat.le_mul_of_pos_right _ h).trans e.le
lemma family_union {s t : Support} {D : ℕ} (hs : s ∈ family D) (ht : t ∈ family D) :
    s ∪ t ∈ family (D*D) := by
  obtain ⟨hs,hs'⟩ := mem_family.mp hs
  obtain ⟨ht,ht'⟩ := mem_family.mp ht
  exact mem_family.mpr ⟨hs.union ht,(modulus_union hs).trans (Nat.mul_le_mul hs' ht')⟩
lemma family_card (D : ℕ) : (family D).card ≤ D := by
  have h := card_le_card_of_injOn (s:=family D) (t:=range D) (fun s => modulus s - 1)
    (fun s h => mem_range.mpr (by
      have hp := (mem_family.mp h).1.pos
      have hd := (mem_family.mp h).2
      dsimp only
      omega)) (by
        intro s hs t ht e
        have hs' := (mem_family.mp hs).1
        have ht' := (mem_family.mp ht).1
        have he : modulus s = modulus t := by
          have := hs'.pos
          have hp := ht'.pos
          dsimp only at e
          omega
        exact (Nat.primeFactors_prod hs').symm.trans
          ((congrArg Nat.primeFactors he).trans (Nat.primeFactors_prod ht')))
  rwa [card_range] at h

def rho (r p : ℕ) : ℝ := (1+1/(p:ℝ))^r - 1
def rhoSet (r : ℕ) (s : Support) := ∏ p ∈ s, rho r p
def budget (D r : ℕ) := ∑ s ∈ family D, rhoSet r s
lemma rho_nn (r p : ℕ) : 0 ≤ rho r p := by
  unfold rho
  exact sub_nonneg.mpr (one_le_pow₀ (le_add_of_nonneg_right (by positivity)))
lemma rhoSet_nn (r : ℕ) (s : Support) : 0 ≤ rhoSet r s :=
  prod_nonneg fun _ _ => rho_nn _ _
lemma budget_nn (D r : ℕ) : 0 ≤ budget D r :=
  sum_nonneg fun _ _ => rhoSet_nn _ _
lemma rho_one (s : Support) : rhoSet 1 s = 1 / (modulus s:ℝ) := by
  simp [rhoSet,rho,modulus,prod_inv_distrib]

lemma reciprocal_sq (D : ℕ) : ∑ i ∈ range D, 1 / ((i:ℝ)+1)^2 ≤ 2 := by
  have h (n : ℕ) : (∑ i ∈ range (n+1), 1 / ((i:ℝ)+1)^2) + 1/((n:ℝ)+1) ≤ 2 := by
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [sum_range_succ _ (n+1),Nat.cast_add_one]
      have he : 1/((n:ℝ)+1+1)^2 + 1/(n+1+1:ℝ) ≤ 1/(n+1:ℝ) := by
        field_simp
        nlinarith
      linarith
  cases D with
  | zero => norm_num
  | succ n => exact (le_add_of_nonneg_right (by positivity : (0:ℝ) ≤ 1/(n+1:ℝ))).trans (h n)


lemma harmonic_budget (D : ℕ) : Harm.J D ≤ 2 * budget D 1 := by
  let T := range D ×ˢ family D
  let w : ℕ × Support → ℝ := fun x => (1 / ((x.1:ℝ)+1)^2) * rhoSet 1 x.2
  let k : ℕ × Support → ℕ := fun x => (x.1+1)^2 * modulus x.2 - 1
  have hw (x : ℕ × Support) : 0 ≤ w x :=
    mul_nonneg (by positivity) (rhoSet_nn _ _)
  have aux (i : ℕ) (hi : i ∈ range D) : 1/((i:ℝ)+1) ≤
      ∑ x ∈ T, if i = k x then w x else 0 := by
    obtain ⟨a,b,ha,hb,he,hf⟩ := Nat.sq_mul_squarefree_of_pos (Nat.succ_pos i)
    have hA : a ≤ i+1 := (Nat.le_mul_of_pos_left a (pow_pos hb 2)).trans he.le
    change b^2*a=i+1 at he
    have hB : b ≤ i+1 := le_trans (Nat.le_self_pow (by decide : 2 ≠ 0) b)
      ((Nat.le_mul_of_pos_right (b^2) ha).trans he.le)
    have hmod : modulus a.primeFactors = a := Nat.prod_primeFactors_of_squarefree hf
    let x := (b-1,a.primeFactors)
    have hx : x ∈ T := by
      have := mem_range.mp hi
      exact mem_product.mpr ⟨mem_range.mpr (by dsimp only [x];omega),mem_family.mpr
        ⟨fun _ hp => Nat.prime_of_mem_primeFactors hp,hmod.le.trans (by omega)⟩⟩
    have hk : i = k x := by
      dsimp only [k,x]
      rw [Nat.sub_add_cancel hb,hmod,he,Nat.add_sub_cancel]
    apply le_trans _ (single_le_sum (s:=T) (f:=fun y => if i=k y then w y else 0)
      (fun y _ => by split;exact hw y;exact le_rfl) hx)
    rw [if_pos hk]
    dsimp only [w,x]
    rw [rho_one,hmod,← Nat.cast_add_one (b-1), Nat.sub_add_cancel hb,
      ← Nat.cast_add_one i,← he,Nat.cast_mul,Nat.cast_pow]
    exact le_of_eq (by rw [div_mul_div_comm,one_mul])
  apply (sum_le_sum aux).trans
  rw [sum_comm]
  calc
    _ ≤ ∑ x ∈ T, w x := by
      apply sum_le_sum
      intro x _
      rw [sum_ite_eq']
      split
      · exact le_rfl
      · exact hw x
    _ = (∑ i ∈ range D, 1/((i:ℝ)+1)^2)*budget D 1 := by
      unfold T w budget
      rw [sum_product,sum_mul]
      simp_rw [mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_right (reciprocal_sq D) (budget_nn _ _)
end Sieve
end E67
end
end

/- Erdos67.Budget -/
section
open Finset Filter Topology Real Classical
noncomputable section
namespace E67
set_option maxHeartbeats 1000000

namespace Sieve

def join (x : Support × Support) := x.1 ∪ x.2
def slots (s : Support) :=
  (s.powerset ×ˢ s.powerset).filter (fun x => join x = s)
lemma slot {x : Support × Support} {s : Support} :
    x ∈ slots s ↔ join x = s := by
  constructor
  · exact fun hx => (mem_filter.mp hx).2
  · intro h
    subst s
    exact mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_powerset.mpr subset_union_left,mem_powerset.mpr subset_union_right⟩,rfl⟩
def massPair (r : ℕ) (x : Support × Support) := rhoSet r x.1 * rhoSet r x.2
lemma total_slots (s : Support) (r : ℕ) :
    ∑ t ∈ s.powerset, ∑ x ∈ slots t, massPair r x =
      ∑ t ∈ s.powerset, rhoSet (r+r) t := by
  have h : ∀ x ∈ s.powerset ×ˢ s.powerset, join x ∈ s.powerset := by
    intro x hx
    simp only [mem_product,mem_powerset] at hx
    exact mem_powerset.mpr (union_subset hx.1 hx.2)
  have e (t : Support) (ht : t ∈ s.powerset) :
      slots t = (s.powerset ×ˢ s.powerset).filter (fun x => join x = t) := by
    ext x
    rw [slot,mem_filter]
    have hs := mem_powerset.mp ht
    constructor
    · intro hx
      rw [← hx] at hs
      exact ⟨mem_product.mpr ⟨mem_powerset.mpr (subset_trans subset_union_left hs),
        mem_powerset.mpr (subset_trans subset_union_right hs)⟩,hx⟩
    · exact And.right
  rw [sum_congr rfl (fun t ht => congrArg (fun F => ∑ x ∈ F, massPair r x) (e t ht)),
    sum_fiberwise_of_maps_to h, sum_product]
  unfold massPair rhoSet
  simp only [← mul_sum,← sum_mul,← prod_one_add,← prod_mul_distrib]
  apply prod_congr rfl
  intro p _
  unfold rho
  rw [pow_add]
  ring

lemma slot_sum (s : Support) (r : ℕ) :
    ∑ x ∈ slots s, massPair r x = rhoSet (r+r) s := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    have e := total_slots s r
    have hs : s ∈ s.powerset := mem_powerset.mpr (Subset.refl _)
    rw [← sum_erase_add _ _ hs,← sum_erase_add _ (rhoSet (r+r)) hs] at e
    have he : ∑ t ∈ s.powerset.erase s, ∑ x ∈ slots t, massPair r x =
        ∑ t ∈ s.powerset.erase s, rhoSet (r+r) t := by
      apply sum_congr rfl
      intro t ht
      obtain ⟨hne,hs⟩ := mem_erase.mp ht
      exact ih t (Finset.ssubset_iff_subset_ne.mpr ⟨mem_powerset.mp hs,hne⟩)
    rw [he] at e
    exact add_left_cancel e

lemma budget_double (D r : ℕ) : budget D r ^ 2 ≤ budget (D*D) (r+r) := by
  have h : ∀ x ∈ family D ×ˢ family D, join x ∈ family (D*D) :=
    fun x hx => family_union (mem_product.mp hx).1 (mem_product.mp hx).2
  have e : budget D r ^ 2 = ∑ x ∈ family D ×ˢ family D, massPair r x := by
    rw [sq,budget,sum_product,sum_mul]
    simp only [mul_sum,massPair]
  rw [e,← sum_fiberwise_of_maps_to h,budget]
  apply sum_le_sum
  intro s _
  rw [← slot_sum]
  apply sum_le_sum_of_subset_of_nonneg
  · exact fun _ hx => slot.mpr (mem_filter.mp hx).2
  · exact fun _ _ _ => mul_nonneg (rhoSet_nn _ _) (rhoSet_nn _ _)

lemma budget_four (D : ℕ) : Harm.J D ^ 4 ≤ 16 * budget (D^4) 4 := by
  have h₁ := budget_double D 1
  have h₂ := budget_double (D*D) 2
  rw [show D^4 = D*D*(D*D) by ring]
  calc
    _ ≤ (2 * budget D 1)^4 := pow_le_pow_left₀
      (by unfold Harm.J Harm.S;positivity) (harmonic_budget D) _
    _ = 16 * (budget D 1 ^ 2)^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((pow_le_pow_left₀ (sq_nonneg _) h₁ 2).trans h₂) (by norm_num)
end Sieve
end E67
end
end

/- Erdos67.Local -/
section
open Finset Filter Topology Real Classical
noncomputable section
namespace E67
set_option maxHeartbeats 1000000

namespace Sieve

abbrev Triple := ℕ × ℕ × ℕ
def cube (N : ℕ) : Finset Triple := range N ×ˢ range N ×ˢ range N
lemma cube_card (N : ℕ) : (cube N).card = N^3 := by
  simp only [cube,card_product,card_range]
  ring
lemma in_cube {N : ℕ} {x : Triple} :
    x ∈ cube N ↔ x.1 < N ∧ x.2.1 < N ∧ x.2.2 < N := by
  simp only [cube,mem_product,mem_range]

def ok (p t a : ℕ) : Prop := ¬ p ∣ a ∧ ¬ p ∣ (a+t)
def avoids4 (p : ℕ) (x : Triple) := ok p x.1 x.2.1 ∧ ok p x.1 x.2.2
def good (p t : ℕ) := (range p).filter (ok p t)
def cells (p : ℕ) := ((p:ℝ)-1)^2 + ((p:ℝ)-1)*((p:ℝ)-2)^2
def g (p : ℕ) := (p:ℝ)^3 / cells p - 1
def factor (p : ℕ) (x : Triple) : ℝ :=
  (if avoids4 p x then (1:ℝ) else 0) * ((p:ℝ)^3 / cells p) - 1

lemma good_card {p : ℕ} (hp : p.Prime) (t : ℕ) (ht : t < p) :
    (good p t).card = if t = 0 then p-1 else p-2 := by
  have hl := hp.pos
  have he : good p t = ((range p).erase 0).erase (offset p hl t).val := by
    ext a
    simp only [good,mem_filter,mem_range,mem_erase,ok]
    by_cases ha : a < p
    · have h₀ : p ∣ a ↔ a = 0 := by
        rw [← Nat.modEq_zero_iff_dvd,Nat.ModEq,Nat.mod_eq_of_lt ha,Nat.zero_mod]
      have h₁ : p ∣ a+t ↔ a = (offset p hl t).val := by
        rw [add_comm,← Nat.modEq_zero_iff_dvd]
        constructor
        · intro h
          exact (Nat.mod_eq_of_lt ha).symm.trans (unique_offset p hl t a h).symm
        · intro h
          rw [h]
          exact hits_zero p hl t
      simp only [ha,h₀,h₁,true_and,and_comm]
    · simp [ha]
  rw [he]
  have h0 : 0 ∈ range p := mem_range.mpr hl
  have hz : (offset p hl t).val = 0 ↔ t = 0 := by
    rw [offset_dvd,← Nat.modEq_zero_iff_dvd,Nat.ModEq,Nat.mod_eq_of_lt ht,Nat.zero_mod]
  split
  · rename_i h
    rw [hz.mpr h,erase_idem,card_erase_of_mem h0,card_range]
  · rename_i h
    rw [card_erase_of_mem (mem_erase.mpr ⟨mt hz.mp h,mem_range.mpr (offset p hl t).isLt⟩),
      card_erase_of_mem h0,card_range]
    omega

lemma cells_pos {p : ℕ} (hp : p.Prime) : 0 < cells p := by
  have hh : 0 < (p:ℝ) - 1 := sub_pos.mpr (by exact_mod_cast hp.one_lt)
  unfold cells
  positivity
lemma cells_ge {p : ℕ} (hp : p.Prime) : 1 ≤ cells p := by
  have hh : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have h1 : 1 ≤ (p:ℝ)-1 := by linarith
  exact (one_le_pow₀ h1).trans (le_add_of_nonneg_right
    (mul_nonneg (by linarith) (sq_nonneg _)))
lemma cells_sum {p : ℕ} (hp : p.Prime) :
    (∑ x ∈ cube p, if avoids4 p x then (1:ℝ) else 0) = cells p := by
  rw [cube,sum_product]
  have ht (t : ℕ) (hh : t ∈ range p) :
      (∑ x ∈ range p ×ˢ range p, if avoids4 p (t,x) then (1:ℝ) else 0) =
      ((if t = 0 then ((p:ℝ)-1)^2 else ((p:ℝ)-2)^2)) := by
    rw [← sum_filter]
    have e : (range p ×ˢ range p).filter (fun x => avoids4 p (t,x)) = good p t ×ˢ good p t := by
      ext x
      rw [Finset.mem_filter]
      simp only [good,avoids4,mem_filter,mem_product]
      tauto
    rw [e,sum_const,nsmul_eq_mul,mul_one,card_product,Nat.cast_mul,good_card hp t (mem_range.mp hh)]
    split
    · rw [Nat.cast_sub hp.one_le,Nat.cast_one,sq]
    · rw [Nat.cast_sub hp.two_le,Nat.cast_ofNat,sq]
  rw [sum_congr rfl ht]
  have h0 := mem_range.mpr hp.pos
  rw [← sum_erase_add _ _ h0,if_pos rfl]
  rw [sum_congr rfl (g:=fun _ => ((p:ℝ)-2)^2) (fun _ ht => if_neg (mem_erase.mp ht).1)]
  rw [sum_const,card_erase_of_mem h0,card_range,nsmul_eq_mul,Nat.cast_sub hp.one_le,Nat.cast_one]
  unfold cells
  ring


lemma factor_pass {p : ℕ} {x : Triple} (h : avoids4 p x) : factor p x = g p := by
  rw [factor,if_pos h,one_mul,g]
lemma local_gain {p : ℕ} (hp : p.Prime) : rho 4 p ≤ g p := by
  have hh : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have h0 : 0 < (p:ℝ) := by linarith
  let y : ℝ := p-2
  have hy : 0 ≤ y := sub_nonneg.mpr hh
  have e : (p:ℝ)^7 - cells p * ((p:ℝ)+1)^4 =
      4*y^5 + 39*y^4 + 143*y^3 + 240*y^2 + 178*y + 47 := by
    unfold y cells
    ring
  have ht := cells_pos hp
  rw [rho,g,sub_le_sub_iff_right]
  field_simp
  have he : 0 ≤ (p:ℝ)^7 - cells p * ((p:ℝ)+1)^4 := by rw [e];positivity
  linarith
lemma g_nn {p : ℕ} (hp : p.Prime) : 0 ≤ g p := (rho_nn _ _).trans (local_gain hp)
lemma factor_bound {p : ℕ} (hp : p.Prime) (x : Triple) : |factor p x| ≤ (p:ℝ)^3 := by
  have hh : (1:ℝ) ≤ p := by exact_mod_cast hp.one_le
  by_cases h : avoids4 p x
  · rw [factor_pass h,abs_of_nonneg (g_nn hp),g]
    exact (sub_le_self _ zero_le_one).trans (div_le_self (by positivity) (cells_ge hp))
  · rw [factor,if_neg h,zero_mul,zero_sub,abs_neg,abs_one]
    exact one_le_pow₀ hh
lemma factor_mean {p : ℕ} (hp : p.Prime) : ∑ x ∈ cube p, factor p x = 0 := by
  unfold factor
  rw [sum_sub_distrib,← sum_mul,cells_sum hp,sum_const,cube_card,
    nsmul_eq_mul,Nat.cast_pow,mul_one]
  have h := cells_pos hp
  exact sub_eq_zero.mpr (mul_div_cancel₀ _ h.ne')
lemma factor_second {p : ℕ} (hp : p.Prime) :
    ∑ x ∈ cube p, factor p x * factor p x = (p:ℝ)^3*g p := by
  have e (x : Triple) : factor p x * factor p x = (g p-1)*factor p x + g p := by
    by_cases h : avoids4 p x
    · rw [factor_pass h];ring
    · rw [factor,if_neg h,zero_mul];ring
  simp_rw [e]
  rw [sum_add_distrib,← mul_sum,factor_mean hp,mul_zero,zero_add,sum_const,
    nsmul_eq_mul,cube_card,Nat.cast_pow]
end Sieve
end E67
end
end

/- Erdos67.Cubes -/
section
open Finset Filter Topology Real Classical
noncomputable section
namespace E67
set_option maxHeartbeats 1000000

namespace Sieve

def act (f : ℕ → ℕ) (x : Triple) : Triple := (f x.1,f x.2.1,f x.2.2)
def rem (d : ℕ) : Triple → Triple := act fun i => i%d
def periodic (d : ℕ) (f : Triple → ℝ) := ∀ x, f (rem d x) = f x

lemma split_cube (a b : ℕ) (ha : 0 < a) (k : ℕ → ℕ) (u : ℕ → ℕ → ℕ)
    (hk : ∀ i < a*b, k i < b) (hu : ∀ i < a, ∀ j < b, u i j < a*b)
    (hl : ∀ i < a*b, u (i%a) (k i) = i)
    (hr : ∀ i < a, ∀ j < b, u i j%a = i ∧ k (u i j) = j)
    (f g : Triple → ℝ) :
    (∑ x ∈ cube (a*b), f (rem a x) * g (act k x)) =
      (∑ x ∈ cube a, f x)*(∑ y ∈ cube b, g y) := by
  let I := fun x => (rem a x,act k x)
  let J := fun y : Triple × Triple => (u y.1.1 y.2.1,u y.1.2.1 y.2.2.1,u y.1.2.2 y.2.2.2)
  have he : (∑ x ∈ cube a, f x)*(∑ y ∈ cube b, g y) =
      ∑ y ∈ cube a ×ˢ cube b, f y.1 * g y.2 := by
    rw [sum_product,sum_mul]
    simp_rw [mul_sum]
  rw [he]
  apply sum_nbij' I J
  · intro x hx
    obtain ⟨h1,h2,h3⟩ := in_cube.mp hx
    exact mem_product.mpr ⟨in_cube.mpr ⟨Nat.mod_lt _ ha,Nat.mod_lt _ ha,Nat.mod_lt _ ha⟩,
      in_cube.mpr ⟨hk _ h1,hk _ h2,hk _ h3⟩⟩
  · intro x hx
    obtain ⟨u1,u2,u3⟩ := in_cube.mp (mem_product.mp hx).1
    obtain ⟨v1,v2,v3⟩ := in_cube.mp (mem_product.mp hx).2
    exact in_cube.mpr ⟨hu _ u1 _ v1,hu _ u2 _ v2,hu _ u3 _ v3⟩
  · intro x hx
    obtain ⟨h1,h2,h3⟩ := in_cube.mp hx
    simp only [I,J,rem,act,hl _ h1,hl _ h2,hl _ h3]
  · intro x hx
    obtain ⟨u1,u2,u3⟩ := in_cube.mp (mem_product.mp hx).1
    obtain ⟨v1,v2,v3⟩ := in_cube.mp (mem_product.mp hx).2
    obtain ⟨e1,f1⟩ := hr _ u1 _ v1
    obtain ⟨e2,f2⟩ := hr _ u2 _ v2
    obtain ⟨e3,f3⟩ := hr _ u3 _ v3
    simp only [I,J,rem,act,e1,e2,e3,f1,f2,f3]
  · intros; rfl

lemma crt_sum {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : a.Coprime b)
    {f g : Triple → ℝ} (hf : periodic a f) (hg : periodic b g) :
    ∑ x ∈ cube (a*b), f x * g x = (∑ x ∈ cube a, f x)*(∑ y ∈ cube b, g y) := by
  let u := fun i j => (Nat.chineseRemainder hc i j).val
  have hu (i j) : u i j < a*b := Nat.chineseRemainder_lt_mul hc i j ha.ne' hb.ne'
  have hl (i) (hi : i < a*b) : u (i%a) (i%b) = i := by
    have e := Nat.chineseRemainder_modEq_unique hc (Nat.mod_modEq i a).symm (Nat.mod_modEq i b).symm
    exact (e.eq_of_lt_of_lt hi (hu _ _)).symm
  have hr (i) (hi : i < a) (j) (hj : j < b) : u i j%a = i ∧ u i j%b = j := by
    obtain ⟨h₁,h₂⟩ := (Nat.chineseRemainder hc i j).property
    exact ⟨Eq.trans h₁ (Nat.mod_eq_of_lt hi),Eq.trans h₂ (Nat.mod_eq_of_lt hj)⟩
  rw [← split_cube a b ha (fun i => i%b) u (fun _ _ => Nat.mod_lt _ hb)
    (fun i _ j _ => hu i j) hl hr]
  exact sum_congr rfl fun x _ => congrArg₂ (· * ·) (hf x).symm (hg x).symm

lemma full_cubes {a : ℕ} (ha : 0 < a) (b : ℕ) {f : Triple → ℝ} (hf : periodic a f) :
    ∑ x ∈ cube (a*b), f x = (∑ x ∈ cube a, f x)*(b:ℝ)^3 := by
  let u := fun i j => i + a*j
  have hk : ∀ i < a*b, i/a < b := fun i hi => (Nat.div_lt_iff_lt_mul ha).mpr
    (by rw [mul_comm];exact hi)
  have hu (i) (hi : i < a) (j) (hj : j < b) : u i j < a*b := by
    have h := Nat.mul_le_mul_left a (show j+1 ≤ b from hj)
    rw [Nat.mul_succ] at h
    unfold u
    omega
  have hr (i) (hi : i < a) (j) (_ : j < b) : u i j % a = i ∧ u i j / a = j := by
    simp only [u,Nat.add_mul_div_left _ _ ha,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hi,
      Nat.div_eq_of_lt hi,zero_add,and_self]
  have e := split_cube a b ha (fun i => i/a) u hk hu (fun i _ => Nat.mod_add_div i a)
    hr f (fun _ => 1)
  simp only [show ∀ x, f (rem a x) = f x from hf,mul_one,sum_const,cube_card,nsmul_eq_mul,
    Nat.cast_pow] at e
  exact e
lemma rem_rem {p d : ℕ} (hp : p ∣ d) (x : Triple) : rem p (rem d x) = rem p x := by
  simp only [rem,act,Nat.mod_mod_of_dvd _ hp]
lemma periodic_multiple {p d : ℕ} {f : Triple → ℝ} (hp : p ∣ d) (hf : periodic p f) :
    periodic d f := fun x => (hf _).symm.trans ((congrArg f (rem_rem hp x)).trans (hf x))
lemma factor_period (p : ℕ) : periodic p (factor p) := by
  have h (t a : ℕ) : ok p (t%p) (a%p) ↔ ok p t a := by
    simp only [ok,(Nat.mod_modEq a p).dvd_iff (dvd_refl p),
      ((Nat.mod_modEq a p).add (Nat.mod_modEq t p)).dvd_iff (dvd_refl p)]
  intro x
  simp only [factor,avoids4,rem,act,h]
  split <;> rename_i hcase <;> simp [hcase]
end Sieve
end E67
end
end

/- Erdos67.Orthogonal -/
section
open Finset Filter Topology Real Classical
noncomputable section
namespace E67
set_option maxHeartbeats 1000000

namespace Sieve

def F (s : Support) (x : Triple) := ∏ p ∈ s, factor p x
def G (s : Support) := ∏ p ∈ s, g p
def total (R : ℕ) := ∑ s ∈ family R, G s
lemma G_nn {s : Support} (hs : IsSupport s) : 0 ≤ G s :=
  prod_nonneg fun _ hp => g_nn (hs _ hp)
lemma G_lower (R : ℕ) : budget R 4 ≤ total R := by
  apply sum_le_sum
  intro s hs
  exact prod_le_prod₀ (fun _ _ => rho_nn _ _) fun p hp =>
    local_gain ((mem_family.mp hs).1 p hp)
lemma G_one {R : ℕ} (hR : 1 ≤ R) : 1 ≤ total R := by
  have h : ∅ ∈ family R := mem_family.mpr ⟨by simp [IsSupport],by simpa [modulus] using hR⟩
  have e := single_le_sum (s:=family R) (f:=G) (fun _ hs => G_nn (mem_family.mp hs).1) h
  simpa only [G,prod_empty] using! e
lemma F_bound {s : Support} (hs : IsSupport s) (x : Triple) : |F s x| ≤ (modulus s:ℝ)^3 := by
  rw [F,Finset.abs_prod,modulus,Nat.cast_prod,← prod_pow]
  exact prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun p hp => factor_bound (hs p hp) x)
lemma F_period {s t : Support} (ht : s ⊆ t) : periodic (modulus t) (F s) := by
  intro x
  apply prod_congr rfl
  intro p hp
  exact periodic_multiple (dvd_prod_of_mem (fun i => i) (ht hp)) (factor_period p) x

lemma cross_period (s t : Support) :
    periodic (modulus (s ∪ t)) (fun x => F s x * F t x) := by
  intro x
  exact congrArg₂ (· * ·) (F_period subset_union_left x) (F_period subset_union_right x)

lemma pairwise_mod {p : ℕ} {s : Support} (hp : p.Prime) (hs : IsSupport s) (hn : p ∉ s) :
    p.Coprime (modulus s) := by
  apply hp.coprime_iff_not_dvd.mpr
  intro h
  have ht : p ∈ (modulus s).primeFactors := Nat.mem_primeFactors.mpr ⟨hp,h,hs.pos.ne'⟩
  exact hn ((Nat.primeFactors_prod hs) ▸ ht)

lemma diagonal {s : Support} (hs : IsSupport s) :
    ∑ x ∈ cube (modulus s), F s x * F s x = (modulus s:ℝ)^3 * G s := by
  induction s using Finset.induction_on with
  | empty => simp [cube,F,G,modulus]
  | @insert p s hn ih =>
    have hp := hs p (mem_insert_self _ _)
    have ht := hs.sub (subset_insert p s)
    have h : periodic p (fun x => factor p x * factor p x) := by
      intro x
      simp only [factor_period p x]
    have hh : periodic (modulus s) (fun x => F s x * F s x) := by
      intro x
      simp only [F_period (Subset.refl s) x]
    have e := crt_sum hp.pos ht.pos (pairwise_mod hp ht hn) h hh
    rw [factor_second hp,ih ht] at e
    rw [show modulus (insert p s) = p * modulus s by rw [modulus,prod_insert hn];rfl,
      show G (insert p s) = g p * G s by rw [G,prod_insert hn];rfl]
    calc
      _ = ∑ x ∈ cube (p * modulus s), (factor p x * factor p x) * (F s x * F s x) := by
        apply sum_congr rfl
        intro x _
        rw [show F (insert p s) x = factor p x * F s x by rw [F,prod_insert hn];rfl]
        ring
      _ = _ := by rw [e,Nat.cast_mul]; ring

lemma off_diag {s t : Support} (hs : IsSupport s) (ht : IsSupport t)
    {p : ℕ} (ha : p ∈ s) (hb : p ∉ t) :
    ∑ x ∈ cube (modulus (s ∪ t)), F s x * F t x = 0 := by
  have hp := hs p ha
  have hst := (hs.sub (erase_subset p s)).union ht
  have hn : p ∉ s.erase p ∪ t := by simp [hb]
  have hu : s ∪ t = insert p (s.erase p ∪ t) := by rw [← insert_union,insert_erase ha]
  have hu' : modulus (s ∪ t) = p * modulus (s.erase p ∪ t) := by
    rw [hu,modulus,prod_insert hn];rfl
  have he := crt_sum hp.pos hst.pos (pairwise_mod hp hst hn) (factor_period p)
    (cross_period (s.erase p) t)
  rw [factor_mean hp,zero_mul] at he
  rw [hu',← he]
  apply sum_congr rfl
  intro x _
  rw [← mul_assoc]
  exact congrArg (· * F t x) (mul_prod_erase s (fun i => factor i x) ha).symm

lemma orthogonality {s t : Support} (hs : IsSupport s) (ht : IsSupport t) :
    ∑ x ∈ cube (modulus (s ∪ t)), F s x * F t x =
      (modulus (s ∪ t):ℝ)^3 * (if s = t then G s else 0) := by
  by_cases he : s = t
  · subst t; rw [union_idempotent,if_pos rfl,diagonal hs]
  rw [if_neg he,mul_zero]
  by_cases h : s ⊆ t
  · obtain ⟨p,ha,hb⟩ := (Finset.ssubset_iff_of_subset h).mp
      (Finset.ssubset_iff_subset_ne.mpr ⟨h,he⟩)
    rw [union_comm]
    simp_rw [mul_comm (F s _) (F t _)]
    exact off_diag ht hs ha hb
  · obtain ⟨p,ha,hb⟩ := not_subset.mp h
    exact off_diag hs ht ha hb
end Sieve
end E67
end
end

/- Erdos67.Sift -/
section
open Finset Filter Topology Real Classical
noncomputable section
namespace E67
set_option maxHeartbeats 1000000

namespace Sieve

lemma edge_count {L N a : ℕ} (hl : L ≤ N) (hd : N-L ≤ a) :
    ((cube N \ cube L).card:ℝ) ≤ 3*(N:ℝ)^2*a := by
  have hc : cube L ⊆ cube N := by
    intro x hx
    obtain ⟨h1,h2,h3⟩ := in_cube.mp hx
    exact in_cube.mpr ⟨h1.trans_le hl,h2.trans_le hl,h3.trans_le hl⟩
  rw [card_sdiff_of_subset hc,cube_card,cube_card,Nat.cast_sub (Nat.pow_le_pow_left hl _),
    Nat.cast_pow,Nat.cast_pow]
  have h₁ : (L:ℝ) ≤ N := by exact_mod_cast hl
  have h₂ : (N:ℝ) ≤ (L:ℝ)+a := by exact_mod_cast (show N ≤ L+a by omega)
  calc
    _ = (N^2 + N*(L:ℝ) + L^2)*((N:ℝ)-L) := by ring
    _ ≤ _ := by
      apply mul_le_mul _ (by linarith) (by linarith) (by positivity)
      nlinarith [sq_nonneg ((N:ℝ)-L)]

lemma box_est {a : ℕ} (ha : 0 < a) (N : ℕ) {f : Triple → ℝ} (hf : periodic a f)
    {M B : ℝ} (hm : 0 ≤ M) (main : ∑ x ∈ cube a, f x = (a:ℝ)^3*M)
    (hB : 0 ≤ B) (hb : ∀ x, f x ≤ B) :
    ∑ x ∈ cube N, f x ≤ (N:ℝ)^3*M + 3*(N:ℝ)^2*a*B := by
  let L := a * (N/a)
  have hl : L ≤ N := Nat.mul_div_le N a
  have hd : N-L ≤ a := by
    have h := Nat.mod_add_div N a
    have hm' := Nat.mod_lt N ha
    unfold L
    omega
  have hc : cube L ⊆ cube N := by
    intro x hx
    obtain ⟨h1,h2,h3⟩ := in_cube.mp hx
    exact in_cube.mpr ⟨h1.trans_le hl,h2.trans_le hl,h3.trans_le hl⟩
  rw [← sum_sdiff hc,add_comm]
  apply add_le_add
  · unfold L
    rw [full_cubes ha _ hf,main,show (a:ℝ)^3*M*↑(N/a)^3 = (L:ℝ)^3*M by
      rw [show L = a*(N/a) from rfl,Nat.cast_mul];ring]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hl) 3) hm
  · apply (sum_le_sum (s:=cube N \ cube L) (fun x _ => hb x)).trans
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (edge_count hl hd) hB

lemma cross_bound {R : ℕ} {s t : Support} (hs : s ∈ family R) (ht : t ∈ family R) (N : ℕ) :
    ∑ x ∈ cube N, F s x * F t x ≤
      (N:ℝ)^3 * (if s = t then G s else 0) + 3*(N:ℝ)^2*R^8 := by
  obtain ⟨hs,h₁⟩ := mem_family.mp hs
  obtain ⟨ht,h₂⟩ := mem_family.mp ht
  have d : (modulus (s ∪ t):ℝ) ≤ (R:ℝ)^2 := by
    rw [sq];exact_mod_cast (modulus_union hs).trans (Nat.mul_le_mul h₁ h₂)
  have hB (x : Triple) : F s x * F t x ≤ (R:ℝ)^6 := by
    apply (le_abs_self _).trans
    rw [abs_mul,show 6 = 3+3 from rfl,pow_add]
    exact mul_le_mul ((F_bound hs x).trans (by gcongr)) ((F_bound ht x).trans (by gcongr))
      (abs_nonneg _) (by positivity)
  apply (box_est (hs.union ht).pos N (cross_period s t) (by split;exact G_nn hs;exact le_rfl)
    (orthogonality hs ht) (by positivity : 0 ≤ (R:ℝ)^6) hB).trans
  apply add_le_add le_rfl
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left d
    (by positivity : 0 ≤ 3*(N:ℝ)^2)) (by positivity : 0 ≤ (R:ℝ)^6)).trans
  exact le_of_eq (by ring)

def sieveSquare (R : ℕ) (x : Triple) := (∑ s ∈ family R, F s x)^2
theorem sieve_upper (N R : ℕ) :
    ∑ x ∈ cube N, sieveSquare R x ≤ (N:ℝ)^3 * total R + 3*(N:ℝ)^2*R^10 := by
  have h (x : Triple) : sieveSquare R x =
      ∑ s ∈ family R, ∑ t ∈ family R, F s x * F t x := by
    rw [sieveSquare,sq,sum_mul]
    simp_rw [mul_sum]
  simp_rw [h]
  rw [sum_comm]
  calc
    _ ≤ ∑ s ∈ family R, ∑ t ∈ family R, ((N:ℝ)^3*(if s=t then G s else 0)+3*(N:ℝ)^2*R^8) := by
      apply sum_le_sum
      intro s hs
      rw [sum_comm]
      exact sum_le_sum fun t ht => cross_bound hs ht N
    _ = (N:ℝ)^3 * total R + ((family R).card : ℝ)^2 * (3*(N:ℝ)^2*R^8) := by
      simp only [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul]
      rw [total,show (∑ s ∈ family R, ∑ t ∈ family R, if s=t then G s else 0) =
          ∑ s ∈ family R, G s by
            apply sum_congr rfl
            intro s hs
            simp [hs]]
      ring
    _ ≤ _ := by
      apply add_le_add le_rfl
      apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _)
        (show ((family R).card:ℝ) ≤ R by exact_mod_cast family_card R) 2)
        (by positivity : 0 ≤ 3*(N:ℝ)^2*R^8)).trans
      exact le_of_eq (by ring)
#print axioms E67.Sieve.sieve_upper
end Sieve
end E67
end
end

/- Erdos67.Counts -/
section
open Finset Filter Topology Real Classical
noncomputable section
namespace E67
set_option maxHeartbeats 1000000

namespace Sieve

def large (N R t : ℕ) :=
  (range N).filter fun a => R < a ∧ a.Prime ∧ (a+t).Prime
def P2 (N R : ℕ) := ∑ t ∈ range N, ((large N R t).card:ℝ)^2

lemma codeg (N R t : ℕ) : pairFreq N t ≤ 2 * (R+1 + ((large N R t).card:ℝ)) := by
  let A := range (R+1) ∪ large N R t
  let f := fun a => (a,a+t)
  let g := fun a => (a+t,a)
  have hA (a b : ℕ) (ha : a ∈ primeSet N) (hb : b ∈ primeSet N)
      (he : a+t = b) : a ∈ A := by
    by_cases h : R < a
    · obtain ⟨ha,hp⟩ := mem_filter.mp ha
      exact mem_union_right _ (mem_filter.mpr ⟨ha,h,hp,he.symm ▸ (mem_filter.mp hb).2⟩)
    · exact mem_union_left _ (mem_range.mpr (by omega))
  have h : (primeSet N ×ˢ primeSet N).filter (fun x => Tests.gap x = t) ⊆
      A.image f ∪ A.image g := by
    rintro ⟨a,b⟩ he
    obtain ⟨hp,hg⟩ := mem_filter.mp he
    obtain ⟨ha,hb⟩ := mem_product.mp hp
    simp only [Tests.gap,lag] at hg
    rcases le_total a b with h|h
    · have e : a+t = b := by omega
      exact mem_union_left _ (mem_image.mpr ⟨a,hA a b ha hb e,by rw [show f a = (a,a+t) from rfl,e]⟩)
    · have e : b+t = a := by omega
      exact mem_union_right _ (mem_image.mpr ⟨b,hA b a hb ha e,by rw [show g b = (b+t,b) from rfl,e]⟩)
  have he := (card_le_card h).trans ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le))
  have hB : A.card ≤ R + 1 + (large N R t).card := by
    unfold A
    exact (card_union_le _ _).trans (by rw [card_range])
  unfold pairFreq
  exact_mod_cast (he.trans (show A.card + A.card ≤ 2 * (R+1 + (large N R t).card) by omega))

lemma count_to_large (N R : ℕ) :
    pairCount N ≤ 8*(N:ℝ)*(R+1:ℝ)^2 + 8*P2 N R := by
  calc
    _ ≤ ∑ t ∈ range N, (8*(R+1:ℝ)^2 + 8*((large N R t).card:ℝ)^2) := by
      apply sum_le_sum
      intro t _
      apply (pow_le_pow_left₀ (by unfold pairFreq;positivity) (codeg N R t) 2).trans
      nlinarith [sq_nonneg ((R+1:ℝ)-((large N R t).card:ℝ))]
    _ = _ := by rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,← mul_sum,P2]; ring

lemma large_pass {N R t a p : ℕ} (ha : a ∈ large N R t)
    (hp : p.Prime) (hR : p ≤ R) : ok p t a := by
  obtain ⟨_,hh,h₁,h₂⟩ := mem_filter.mp ha
  have aux (b : ℕ) (h : b.Prime) (hb : R < b) : ¬ p ∣ b := by
    intro he
    rcases h.eq_one_or_self_of_dvd p he with h'|h'
    · exact hp.ne_one h'
    · omega
  exact ⟨aux a h₁ hh,aux (a+t) h₂ (by omega)⟩

lemma large_value {N R t a b : ℕ} (ha : a ∈ large N R t) (hb : b ∈ large N R t) :
    sieveSquare R (t,a,b) = total R ^ 2 := by
  unfold sieveSquare total
  apply congrArg (fun r : ℝ => r^2)
  apply sum_congr rfl
  intro s hs
  obtain ⟨hs,hR⟩ := mem_family.mp hs
  apply prod_congr rfl
  intro p hp
  have h := (prime_le hs p hp).trans hR
  exact factor_pass ⟨large_pass ha (hs p hp) h,large_pass hb (hs p hp) h⟩

lemma count_sieve (N R : ℕ) :
    P2 N R * total R ^ 2 ≤ (N:ℝ)^3 * total R + 3*(N:ℝ)^2*R^10 := by
  apply le_trans _ (sieve_upper N R)
  rw [P2,sum_mul,cube,sum_product]
  apply sum_le_sum
  intro t _
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (s:=large N R t ×ˢ large N R t)
    (f:=fun x => sieveSquare R (t,x)) (product_subset_product (filter_subset _ _) (filter_subset _ _))
    (fun _ _ _ => sq_nonneg _))
  apply le_of_eq
  rw [sum_congr rfl (g:=fun _ => total R ^ 2)
    (fun x hx => large_value (mem_product.mp hx).1 (mem_product.mp hx).2)]
  rw [sum_const,card_product,nsmul_eq_mul,Nat.cast_mul,sq ((large N R t).card:ℝ)]
end Sieve
end E67
end
end

/- Erdos67.PrimeBound -/
section
open Finset Filter Topology Real Classical
noncomputable section
namespace E67
set_option maxHeartbeats 1000000

namespace Sieve

lemma small_harmonic (D : ℕ) : Harm.J D ≤ D := by
  calc
    _ ≤ ∑ _i ∈ range D, (1:ℝ) := by
      unfold Harm.J Harm.S
      apply sum_le_sum
      intro i _
      exact div_le_self (by norm_num) (by simp)
    _ = _ := by simp

lemma large_est {N D : ℕ} (hd : 1 ≤ D) (hn : D^100 ≤ N) :
    P2 N (D^4) * Harm.J D ^ 4 ≤ 64*(N:ℝ)^3 := by
  let R := D^4
  have hR : 1 ≤ R := one_le_pow₀ hd
  have ht := G_one hR
  have ht' : 0 < total R := lt_of_lt_of_le zero_lt_one ht
  have h : (R:ℝ)^10 ≤ (N:ℝ) := by
    exact_mod_cast (show R^10 ≤ N by
      unfold R
      rw [← pow_mul]
      exact (Nat.pow_le_pow_right hd (by decide : 4*10 ≤ 100)).trans hn)
  have hs : P2 N R * total R ≤ 4*(N:ℝ)^3 := by
    apply (mul_le_mul_iff_left₀ ht').mp
    rw [mul_assoc,← sq]
    apply (count_sieve N R).trans
    have hu := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 3*(N:ℝ)^2)
    have hv := mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ (N:ℝ)^3)
    linarith
  have hc := (budget_four D).trans (mul_le_mul_of_nonneg_left (G_lower R) (by norm_num))
  have hp : 0 ≤ P2 N R := sum_nonneg fun _ _ => sq_nonneg _
  apply (mul_le_mul_of_nonneg_left hc hp).trans
  change P2 N R * (16 * total R) ≤ _
  linarith

lemma boundary_est {N D : ℕ} (hd : 1 ≤ D) (hn : D^100 ≤ N) :
    8*(N:ℝ)*((↑(D^4:ℕ):ℝ)+1)^2 * Harm.J D ^ 4 ≤ 32*(N:ℝ)^3 := by
  rw [Nat.cast_pow]
  have h : 1 ≤ (D:ℝ) := by exact_mod_cast hd
  have h' : (D:ℝ)^12 ≤ (N:ℝ) := by
    exact_mod_cast (Nat.pow_le_pow_right hd (by decide : 12 ≤ 100)).trans hn
  have hn' : 1 ≤ (N:ℝ) := by exact_mod_cast (show 1 ≤ N from (one_le_pow₀ hd).trans hn)
  have hj : 0 ≤ Harm.J D := by unfold Harm.J Harm.S;positivity
  calc
    _ ≤ 8*(N:ℝ)*(2*(D:ℝ)^4)^2 * (D:ℝ)^4 := by
      have he : (D:ℝ)^4+1 ≤ 2*(D:ℝ)^4 := by linarith [one_le_pow₀ h (n:=4)]
      have hh := small_harmonic D
      gcongr
    _ = 32*(N:ℝ)*D^12 := by ring
    _ ≤ 32*(N:ℝ)*N := mul_le_mul_of_nonneg_left h' (by positivity)
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hn' (sq_nonneg (N:ℝ))]

theorem pair_bound : PairBound := by
  refine ⟨544 * 1000^4,by norm_num,?_⟩
  filter_upwards [eventually_ge_atTop 3] with N hN
  obtain ⟨D,hd,hn,he⟩ := scale_choice N (by omega)
  have hJ : 0 < Harm.J D := by
    obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show D ≠ 0 by omega)
    exact Harm.pos d
  have hx := mul_le_mul_of_nonneg_right (count_to_large N (D^4)) (pow_nonneg hJ.le 4)
  have ha : pairCount N * Harm.J D^4 ≤ 544 * (N:ℝ)^3 := by
    linarith [large_est hd hn,boundary_est hd hn]
  have hb := pow_le_pow_left₀ (Nat.cast_nonneg _) (prime_lower hN he) 4
  apply (mul_le_mul_iff_left₀ (pow_pos hJ 4)).mp
  calc
    _ = (N:ℝ)*(pairCount N * Harm.J D ^ 4) := by ring
    _ ≤ N*(544*(N:ℝ)^3) := mul_le_mul_of_nonneg_left ha (by positivity)
    _ = 544*(N:ℝ)^4 := by ring
    _ ≤ 544 * (1000 * Harm.J D * (primeSet N).card)^4 :=
      mul_le_mul_of_nonneg_left hb (by norm_num)
    _ = _ := by ring
end Sieve

theorem prime_mean : PrimeMeanClaim := prime_mean_of_count Sieve.pair_bound
#print axioms E67.Sieve.pair_bound
#print axioms E67.prime_mean
end E67
end
end

/- Erdos67.Discrepancy -/
section
open Finset Filter Topology Real Classical
noncomputable section
namespace E67
set_option maxHeartbeats 1000000

open MeasureTheory ComplexConjugate

open scoped E67

/-- Theorem 1, including the real Hilbert-space formulation. The index zero
is unused. No finite dimensionality or completeness assumption is needed. -/
theorem discrepancy {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u : ℕ → E) (hu : ∀ n, 0 < n → ‖u n‖ = 1) (C : ℝ) :
    ∃ d m : ℕ, 1 ≤ d ∧ 1 ≤ m ∧ C < ‖∑ i ∈ range m, u ((i+1)*d)‖ := by
  obtain ⟨d,m,hd,hm,h⟩ := discrepancy_of_prime_mean prime_mean hu (max C 0) (le_max_right _ _)
  exact ⟨d,m,hd,hm,lt_of_le_of_lt (le_max_left _ _) h⟩

theorem discrepancy_complex {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (u : ℕ → E) (hu : ∀ n, 0 < n → ‖u n‖ = 1) (C : ℝ) :
    ∃ d m : ℕ, 1 ≤ d ∧ 1 ≤ m ∧ C < ‖∑ i ∈ range m, u ((i+1)*d)‖ := by
  letI := InnerProductSpace.complexToReal (G := E)
  exact discrepancy u hu C

/-- Erdős Problem 67, for signs indexed by positive integers. -/
theorem paper_theorem (ε : ℕ → ℝ) (hε : ∀ n, 0 < n → ε n = 1 ∨ ε n = -1) (C : ℝ) :
    ∃ d m : ℕ, 1 ≤ d ∧ 1 ≤ m ∧ C < |∑ i ∈ range m, ε ((i+1)*d)| := by
  apply discrepancy ε _ C
  intro n hn
  rcases hε n hn with h|h <;> simp [h]

/-- Simultaneous consequences for every common subsequential limit from §2. -/
theorem block_spectrum {V : ℕ → ℝ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u : ℕ → E} (hu : ∀ n, 0 < n → ‖u n‖ = 1) {φ : ℕ → ℕ}
    (hφ : StrictMono φ) (hv : ∀ h, Tendsto (fun m => sampled (Nat.nth Nat.Prime) u (φ m) h)
      atTop (𝓝 (V h))) :
    ∃ (c : ℕ → ℝ) (μ : ProbabilityMeasure Circle),
      CorrelationData V c ∧ Represents (μ : Measure Circle) c ∧
      (∀ h, 0 < h → coef (remainder μ) h = 0) ∧
      (∀ q, 1 < q → ∀ i ∈ unitsAt q, ∀ j ∈ unitsAt q, atom μ q i = atom μ q j) ∧
      (∀ q d : ℕ, 0 < q → 0 < d → (∀ p : ℕ, p.Prime → p ∣ d → p ∣ q) →
        atomWeight μ q / d ≤ atomWeight μ (q*d)) ∧
      (∀ h, HasSum (fun i => levelEnergy μ (i+1) h)
        (V h - (remainder μ).real Set.univ * h)) := by
  obtain ⟨c,D⟩ := correlation_data hu hφ hv
  obtain ⟨μ,R⟩ := herglotz D
  have hm := prime_mean _ inferInstance (R.diffuse D)
  exact ⟨c,μ,D,R,R.white D hm,fun _ hq _ hi _ hj => R.equal_atoms D hq hi hj,
    fun _ _ hq hd hs => R.levels D hq hd hs,R.exact_energy D hm⟩

#check E67.paper_theorem
#check E67.discrepancy
#check E67.discrepancy_complex
#print axioms E67.paper_theorem
#print axioms E67.discrepancy
#print axioms E67.discrepancy_complex
#print axioms E67.block_spectrum


/- The two statement forms in google-deepmind/formal-conjectures,
   FormalConjectures/ErdosProblems/67.lean. Only the names change. -/
private theorem shift_interval {A : Type*} [AddCommMonoid A] (g : ℕ → A) (m : ℕ) :
    ∑ k ∈ Finset.Icc 1 m, g k = ∑ i ∈ Finset.range m, g (i+1) := by
  have e : Finset.Icc 1 m = Finset.Ico 1 (m+1) := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  rw [e, Finset.sum_Ico_eq_sum_range]
  simp only [Nat.add_sub_cancel, Nat.add_comm 1]

theorem formal_signs (f : ℕ → ({-1, 1} : Finset ℝ)) (C : ℝ) (_hC : 0 < C) :
    ∃ d ≥ 1, ∃ m ≥ 1, C < |∑ k ∈ Finset.Icc 1 m, (f (k * d)).1| := by
  have hf (n : ℕ) (_ : 0 < n) : (f n).1 = 1 ∨ (f n).1 = -1 := by
    simpa only [Finset.mem_insert, Finset.mem_singleton, or_comm] using (f n).2
  obtain ⟨d,m,hd,hm,h⟩ := paper_theorem (fun n => (f n).1) hf C
  refine ⟨d,hd,m,hm,?_⟩
  rw [shift_interval]
  exact h

theorem formal_complex (f : ℕ → Metric.sphere (0 : ℂ) 1) (C : ℝ) (_hC : 0 < C) :
    ∃ d ≥ 1, ∃ m ≥ 1, C < ‖∑ k ∈ Finset.Icc 1 m, (f (k * d)).1‖ := by
  have hf (n : ℕ) (_ : 0 < n) : ‖(f n).1‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using (f n).2
  obtain ⟨d,m,hd,hm,h⟩ := discrepancy_complex (fun n => (f n).1) hf C
  refine ⟨d,hd,m,hm,?_⟩
  rw [shift_interval]
  exact h

#check formal_signs
#check formal_complex
#print axioms E67.formal_signs
#print axioms E67.formal_complex
end E67
end
end

