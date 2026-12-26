module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Data.Nat.PrimeFin

public section

/- Discrepancy by dilation and entropy. C. M. Hong, doi:10.5281/zenodo.25645827. -/
namespace Hong67

theorem erdos_67 (f : ℕ → ({-1, 1} : Finset ℝ)) (C : ℝ) (_hC : 0 < C) :
    ∃ d ≥ 1, ∃ m ≥ 1, C < |∑ k ∈ Finset.Icc 1 m, (f (k * d)).1| :=
  by sorry

theorem erdos_67_complex (f : ℕ → Metric.sphere (0 : ℂ) 1) (C : ℝ) (_hC : 0 < C) :
    ∃ d ≥ 1, ∃ m ≥ 1, C < ‖∑ k ∈ Finset.Icc 1 m, (f (k * d)).1‖ :=
  by sorry

end Hong67
