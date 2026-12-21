import NonlinearBKNMorphism.Geometry.Mabuchi.ChartDdcTesting
import NonlinearBKNMorphism.Geometry.Mabuchi.WeakLaplacianRegularity
import NonlinearBKNMorphism.Geometry.KahlerFibrations.WeakPrimitiveInLowDimension

noncomputable section
open Filter MeasureTheory Set Metric
open scoped ContDiff Topology
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.KahlerFibrations.ComponentPrimitives
open ComplexFiberBundle.Geometry.KahlerFibrations.WeakPrimitive.Distributional (Test)
namespace ComplexFiberBundle.Geometry.Mabuchi.LocalPoisson
open HolomorphicVariation

set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2400000

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] {A : Forms n Y}

/-- Cartan's formula gives smooth Lie derivative coefficients on the
chart domain without any regularity of the zero extension outside it. -/
lemma lieTwo_smooth (hA : Kahler A) (V : holomorphicFields n Y) (c : Patch n Y)
    (a b : Coord n) : ContDiffOn ℝ ∞ (fun z => lieTwo (A c) (V.val c) z a b) c.dom := by
  intro z hz
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ (insertion A V c)) z :=
    (smoothInsertion hA V c z hz).fderiv_right (by simp)
  have he (v w : Coord n) : ContDiffAt ℝ ∞
      (fun y => fderiv ℝ (insertion A V c) y v w) z :=
    (hd.clm_apply contDiffAt_const).clm_apply contDiffAt_const
  have hs : ContDiffAt ℝ ∞ (fun y => exteriorOne (insertion A V c) y a b) z :=
    (he a b).sub (he b a)
  apply ContDiffAt.contDiffWithinAt
  apply hs.congr_of_eventuallyEq
  filter_upwards [c.openDom.mem_nhds hz] with y hy
  exact lie_formula hA V c y hy a b

lemma lieTwo_integrable (hA : Kahler A) (V : holomorphicFields n Y) (c : Patch n Y)
    {ψ : Coord n → ℝ} (hψ : Test c ψ) (a b : Coord n) :
    Integrable (fun z => ψ z * lieTwo (A c) (V.val c) z a b) (chartLebesgue n) := by
  have hc := (lieTwo_smooth hA V c a b).continuousOn.mono hψ.2.2
  have hi : IntegrableOn (fun z => ψ z * lieTwo (A c) (V.val c) z a b)
      (tsupport ψ) (chartLebesgue n) :=
    (hψ.1.continuous.continuousOn.mul hc).integrableOn_compact hψ.2.1
  exact hi.integrable_of_forall_notMem_eq_zero
    (fun _ hz => mul_eq_zero_of_left (image_eq_zero_of_notMem_tsupport hz) _)

lemma ddcFlat_test_integrable {c : Patch n Y} {F : Coord n → ℝ}
    (hF : LocallyIntegrableOn F c.dom (chartLebesgue n))
    {ψ : Coord n → ℝ} (hψ : Test c ψ) (a b : Coord n) :
    Integrable (fun z => F z * ddcFlat ψ z a b) (chartLebesgue n) := by
  have hi := hF.integrableOn_compact_subset hψ.2.2 hψ.2.1
  have hg := hi.mul_continuousOn (ddcFlat_smooth hψ.1 a b).continuous.continuousOn hψ.2.1
  apply hg.integrable_of_forall_notMem_eq_zero
  intro z hz
  have hn : z ∉ tsupport (fun w => ddcFlat ψ w a b) :=
    fun h => hz (ddcFlat_support ψ a b h)
  have hz0 : ddcFlat ψ z a b = 0 :=
    image_eq_zero_of_notMem_tsupport (f := fun w => ddcFlat ψ w a b) hn
  exact mul_eq_zero_of_right _ hz0

/-- Trace only in the fixed real coordinate frame. The factor two
comes from the convention dᶜψ = −dψ ∘ J / 2. -/
def flatLieTrace (A : Forms n Y) (V : holomorphicFields n Y) (c : Patch n Y)
    (z : Coord n) : ℝ :=
  2 * ∑ j : Fin n, lieTwo (A c) (V.val c) z (realFrame n (j,false))
    (Complex.I • realFrame n (j,false))

lemma flatLieTrace_smooth (hA : Kahler A) (V : holomorphicFields n Y) (c : Patch n Y) :
    ContDiffOn ℝ ∞ (flatLieTrace A V c) c.dom := by
  unfold flatLieTrace
  apply contDiffOn_const.mul
  apply ContDiffOn.sum
  intro j _
  exact lieTwo_smooth hA V c _ _

/-- Taking the flat trace passes the distributional i∂∂̄ equation
to the classical scalar Poisson equation in this chart. -/
lemma weak_trace_laplacian (hA : Kahler A) (V : holomorphicFields n Y)
    (c : Patch n Y) (f : Y → ℝ)
    (hF : LocallyIntegrableOn (f ∘ c.param) c.dom (chartLebesgue n))
    (hw : ∀ ψ : Coord n → ℝ, Test c ψ → ∀ a b,
      (∫ z, (f ∘ c.param) z * ddcFlat ψ z a b ∂chartLebesgue n) =
        ∫ z, ψ z * lieTwo (A c) (V.val c) z a b ∂chartLebesgue n)
    {ψ : Coord n → ℝ} (hψ : Test c ψ) :
    (∫ z, (f ∘ c.param) z * flatLaplace ψ z ∂chartLebesgue n) =
      ∫ z, flatLieTrace A V c z * ψ z ∂chartLebesgue n := by
  let e := fun j : Fin n => realFrame n (j,false)
  let F := fun j z => (f ∘ c.param) z * ddcFlat ψ z (e j) (Complex.I • e j)
  let G := fun j z => ψ z * lieTwo (A c) (V.val c) z (e j) (Complex.I • e j)
  have hf (j) : Integrable (F j) (chartLebesgue n) :=
    ddcFlat_test_integrable hF hψ _ _
  have hg (j) : Integrable (G j) (chartLebesgue n) :=
    lieTwo_integrable hA V c hψ _ _
  have hleft (z : Coord n) :
      (f ∘ c.param) z * flatLaplace ψ z = 2 * ∑ j, F j z := by
    rw [← trace_ddcFlat hψ.1, mul_left_comm, Finset.mul_sum]
  have hright (z : Coord n) :
      flatLieTrace A V c z * ψ z = 2 * ∑ j, G j z := by
    rw [flatLieTrace, mul_comm, mul_left_comm, Finset.mul_sum]
  simp only [hleft,hright]
  rw [integral_const_mul,integral_const_mul,
    integral_finsetSum (f := F) Finset.univ (fun j _ => hf j),
    integral_finsetSum (f := G) Finset.univ (fun j _ => hg j)]
  exact congrArg (fun t : ℝ => 2*t) (Finset.sum_congr rfl
    (fun j _ => hw ψ hψ (e j) (Complex.I • e j)))

/-- Each interior point admits a smooth local representative of the
given locally integrable potential. Neither a preassigned smooth
solution nor any compatibility of representatives is assumed. -/
theorem chartTraceRegularity (hA : Kahler A) (V : holomorphicFields n Y)
    (c : Patch n Y) (f : Y → ℝ)
    (hF : LocallyIntegrableOn (f ∘ c.param) c.dom (chartLebesgue n))
    (hw : ∀ ψ : Coord n → ℝ, Test c ψ → ∀ a b,
      (∫ z, (f ∘ c.param) z * ddcFlat ψ z a b ∂chartLebesgue n) =
        ∫ z, ψ z * lieTwo (A c) (V.val c) z a b ∂chartLebesgue n)
    {p : Coord n} (hp : p ∈ c.dom) :
    ∃ b : ℝ, 0 < b ∧ closedBall p b ⊆ c.dom ∧ ∃ u : Coord n → ℝ, ContDiff ℝ ∞ u ∧
      ∀ᵐ z ∂chartLebesgue n, z ∈ ball p b → (f ∘ c.param) z = u z := by
  exact weakLaplacianRegularity c.openDom hF (flatLieTrace_smooth hA V c)
    (fun ψ hψ hk hs => weak_trace_laplacian hA V c f hF hw (ψ := ψ) ⟨hψ,hk,hs⟩) hp

end ComplexFiberBundle.Geometry.Mabuchi.LocalPoisson
end
