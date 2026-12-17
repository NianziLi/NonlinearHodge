import ComplexFiberBundle.Geometry.Mabuchi.BesselData

noncomputable section
open MeasureTheory
open scoped ContDiff ENNReal
namespace ComplexFiberBundle.Analysis.Elliptic.Bessel
set_option maxHeartbeats 2400000

variable {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (hf : Test f) (b : Module.Basis ι ℝ E)

include hf in
theorem Test.jet (l : List ι) : Test (jet b l f) := by
  induction l with
  | nil => exact hf
  | cons i l ih =>
    refine ⟨(ih.1.fderiv_right (by simp)).clm_apply contDiff_const,ih.2.mono' ?_⟩
    intro x hx
    by_contra hn
    exact hx (by simp [Bessel.jet,fderiv_of_notMem_tsupport ℝ hn])

variable [Fintype ι]

theorem lap_eq_sum : lap b f = ∑ i, jet b [i,i] f := by
  funext x
  simp [lap,Finset.sum_apply]

include hf in
theorem Test.lap : Test (lap b f) := by
  constructor
  · unfold Bessel.lap
    exact ContDiff.sum fun i _ => (hf.jet b [i,i]).1
  · rw [lap_eq_sum]
    exact HasCompactSupport.finset_sum fun i _ => (hf.jet b [i,i]).2

include hf in
theorem Test.shift : Test (shift b f) :=
  ⟨hf.1.sub (hf.lap b).1, hf.2.sub (hf.lap b).2⟩

include hf in
theorem Test.op : Test (op b f) := (hf.shift b).shift b

include hf in
theorem Test.memLp [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
    [μ.IsAddHaarMeasure] : MemLp f 2 μ :=
  hf.1.continuous.memLp_of_hasCompactSupport hf.2

end ComplexFiberBundle.Analysis.Elliptic.Bessel
