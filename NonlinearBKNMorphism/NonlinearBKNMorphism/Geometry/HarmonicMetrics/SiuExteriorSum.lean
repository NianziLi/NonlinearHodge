import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatEnergyBalance

noncomputable section
open Set Filter
open scoped Topology ContDiff
open ComplexFiberBundle.Analysis.HarmonicMaps
open ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow
open ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parabolic
namespace ComplexFiberBundle.Geometry.HarmonicMetrics.Siu
set_option maxHeartbeats 2400000
set_option maxSynthPendingDepth 6
set_option synthInstance.maxHeartbeats 250000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev Three (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ

def traceEntry (J : E →L[ℝ] E) (c : E → Three E) (Γ : E →L[ℝ] E →L[ℝ] E)
    (x v w : E) :=
  fderiv ℝ (fun y => c y (J v) w (J w)) x v -
    c x (J v) (Γ v w) (J w) - c x (J v) w (J (Γ v w)) - c x (J (Γ v v)) w (J w)

def threeExterior (c : E → Three E) (x u v w z : E) : ℝ :=
  fderiv ℝ (fun y => c y v w z) x u - fderiv ℝ (fun y => c y u w z) x v +
  fderiv ℝ (fun y => c y u v z) x w - fderiv ℝ (fun y => c y u v w) x z

theorem threeExterior_sum {ι : Type*} [Fintype ι] {J : E →L[ℝ] E} (hJ : ∀ u, J (J u) = -u)
    {c : E → Three E} {x : E} (_h : ContDiffAt ℝ ∞ c x)
    (hcy : ∀ᶠ y in 𝓝 x, ∀ u v w, c y u v w = c y v w u)
    (hs : ∀ u v w, c x u v w = -c x u w v)
    {Γ : E →L[ℝ] E →L[ℝ] E} (ht : ∀ u v, Γ u v = Γ v u)
    (hp : ∀ u v, Γ u (J v) = J (Γ u v)) (e : ι → E) :
    ∑ i, ∑ j, threeExterior c x (e i) (J (e i)) (e j) (J (e j)) =
      2 * ((∑ i, ∑ j, traceEntry J c Γ x (e i) (e j)) +
        ∑ i, ∑ j, traceEntry J c Γ x (J (e i)) (e j)) := by
  have H (u v : E) : Γ (J u) v = J (Γ u v) := by rw [ht,hp,ht v u]
  have H' (u : E) : Γ (J u) (J u) = -Γ u u := by rw [hp,H,hJ]
  have cy := hcy.self_of_nhds
  have rev (u v w : E) : c x w v u = -c x u v w := by
    rw [cy w v u,cy v u w,hs u w v]
  have rot (u v w : E) : (fun y => c y u v w) =ᶠ[𝓝 x] fun y => c y w u v :=
    hcy.mono fun _ hy => (hy w u v).symm
  have dn (u v w : E) : fderiv ℝ (fun y => c y (J (J u)) v (J v)) x w =
      -fderiv ℝ (fun y => c y u v (J v)) x w := by
    simp only [hJ,map_neg,neg_apply,fderiv_fun_neg]
  let P := fun i j => traceEntry J c Γ x (e i) (e j) + traceEntry J c Γ x (J (e i)) (e j)
  have pair (i j : ι) :
      threeExterior c x (e i) (J (e i)) (e j) (J (e j)) = P i j + P j i := by
    let v := e i
    let w := e j
    unfold P traceEntry threeExterior
    rw [(rot v (J v) (J w)).fderiv_eq,(rot v (J v) w).fderiv_eq,dn,dn]
    rw [H' v,H' w]
    simp only [H,hJ,map_neg,neg_apply,neg_neg]
    rw [ht w v,rev (J v) (Γ v w) (J w),cy (J w) v (J (Γ v w)),
      ← cy (J v) w (J (Γ v w)),cy w v (Γ v w),hs v (Γ v w) w]
    ring
  simp_rw [pair]
  simp only [Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j => P j i)]
  simp only [P,Finset.sum_add_distrib,two_mul]

end ComplexFiberBundle.Geometry.HarmonicMetrics.Siu
