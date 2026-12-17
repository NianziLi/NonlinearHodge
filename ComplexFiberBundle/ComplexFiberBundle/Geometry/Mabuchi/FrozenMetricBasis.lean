import ComplexFiberBundle.Geometry.Mabuchi.WeakLichnerowiczEquation

noncomputable section
open Filter Set MeasureTheory
open scoped ContDiff Topology Manifold
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.Mabuchi
open ComplexFiberBundle.Geometry.Mabuchi.HolomorphicVariation
open ComplexFiberBundle.Geometry.Mabuchi.IntegralTransport
open ComplexFiberBundle.Geometry.KahlerFibrations.ComponentPrimitives
open ComplexFiberBundle.Geometry.KahlerFibrations.WeakPrimitive
open ComplexFiberBundle.Geometry.KahlerFibrations.WeakPrimitive.Distributional
namespace ComplexFiberBundle.Geometry.KahlerFibrations.CscK

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] {om : Forms n Y}

namespace LocalLich

variable {x : Coord n} (ho : Kahler om)

include ho in
/-- A fixed real basis which is orthonormal at the chosen point. The
basis is not differentiated when the base point of the operator varies. -/
theorem orthonormal_at (c : Patch n Y) (hx : x ∈ c.dom) :
    ∃ b : Module.Basis (Fin n × Bool) ℝ (Coord n),
      ∀ i j, om c x (b i) (Complex.I • b j) = if i = j then 1 else 0 := by
  obtain ⟨e,_,he⟩ := smoothAdaptedChartFrame ho c
  let w := e x
  have hw : Adapted (om c x) w := he x hx
  let v : Fin n × Bool → Coord n := fun p => if p.2 then Complex.I • w p.1 else w p.1
  have hk := ((ho.1 c).2.2 x hx)
  have hv (i j : Fin n × Bool) :
      om c x (v i) (Complex.I • v j) = if i = j then 1 else 0 := by
    rcases i with ⟨i,_|_⟩ <;> rcases j with ⟨j,_|_⟩
    · simpa [v] using hw.1 i j
    · simp [v,smul_smul,Complex.I_mul_I,hw.2.1]
    · simp [v,hk.2.1,hw.2.1]
    · change om c x (Complex.I • w i) (Complex.I • (Complex.I • w j)) = _
      rw [hk.2.1,hw.1]
      simp
  have hi : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]
    intro a ha i
    have hh := congrArg (fun u => om c x u (Complex.I • v i)) ha
    simpa only [map_sum,map_smul,sum_apply,smul_apply,smul_eq_mul,hv,
      mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true,
      map_zero,zero_apply] using hh
  have hs : ⊤ ≤ Submodule.span ℝ (Set.range v) := by
    intro t _
    obtain ⟨a,b,heq⟩ := hw.2.2 t
    rw [heq]
    apply Submodule.sum_mem
    intro i _
    apply Submodule.add_mem
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(i,false),rfl⟩)
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(i,true),rfl⟩)
  refine ⟨Module.Basis.mk hi hs,?_⟩
  simpa only [Module.Basis.mk_apply] using hv

variable {A : Coord n → Bilinear n}

abbrev Frame (n : ℕ) := Module.Basis (Fin n × Bool) ℝ (Coord n)

def row (b : Frame n) (i : Fin n × Bool) : Covector n :=
  (b.coord i).toContinuousLinearMap

def raise (A : Coord n → Bilinear n) (b : Frame n) (i : Fin n × Bool)
    (z : Coord n) : Coord n :=
  (A z).inverse ((row b i).comp (-J n))

def ric (A : Coord n → Bilinear n) (b : Frame n) (i : Fin n × Bool)
    (z : Coord n) : Coord n :=
  (A z).inverse (-(curv (logDens A) z (raise A b i z)))

include ho in
theorem raise_at (c : Patch n Y) (hx : x ∈ c.dom) (b : Frame n)
    (hb : ∀ i j, om c x (b i) (Complex.I • b j) = if i = j then 1 else 0)
    (i : Fin n × Bool) : raise (om c) b i x = b i := by
  have he (v : Coord n) : row b i v = om c x (b i) (Complex.I • v) := by
    have hh := congrArg (fun w => om c x (b i) (Complex.I • w)) (b.sum_repr v)
    simp only [Finset.smul_sum,smul_comm Complex.I (_ : ℝ),map_sum,map_smul,
      hb,smul_eq_mul,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq,
      Finset.mem_univ,ite_true] at hh
    exact hh
  have h : (row b i).comp (-J n) = om c x (b i) := by
    ext v
    rw [ContinuousLinearMap.comp_apply,neg_apply,J_apply,map_neg,he,
      smul_smul,Complex.I_mul_I,neg_one_smul,map_neg,neg_neg]
  rw [raise,h,inverse_apply ho c hx]

include ho in
theorem raise_smooth (c : Patch n Y) (hx : x ∈ c.dom) (b : Frame n) (i : Fin n × Bool) :
    ContDiffAt ℝ ∞ (raise (om c) b i) x := by
  have hi : ContDiffAt ℝ ∞ ContinuousLinearMap.inverse (om c x) :=
    (kahler_invertible ho c hx).contDiffAt_map_inverse
  exact (hi.comp x ((ho.1 c).1.contDiffAt (c.openDom.mem_nhds hx))).clm_apply
    contDiffAt_const

include ho in
theorem ric_smooth (c : Patch n Y) (hx : x ∈ c.dom) (b : Frame n) (i : Fin n × Bool) :
    ContDiffAt ℝ ∞ (ric (om c) b i) x := by
  have hi : ContDiffAt ℝ ∞ ContinuousLinearMap.inverse (om c x) :=
    (kahler_invertible ho c hx).contDiffAt_map_inverse
  exact (hi.comp x ((ho.1 c).1.contDiffAt (c.openDom.mem_nhds hx))).clm_apply
    (((curv_smooth (density_log_smooth ho c hx)).clm_apply (raise_smooth ho c hx b i)).neg)

end LocalLich
end ComplexFiberBundle.Geometry.KahlerFibrations.CscK
end
