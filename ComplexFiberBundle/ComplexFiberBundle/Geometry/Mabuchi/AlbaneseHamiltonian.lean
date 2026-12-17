import ComplexFiberBundle.Geometry.KahlerFibrations.HolFlowClosed
import ComplexFiberBundle.Geometry.Mabuchi.AlbaneseKernel
import ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedKillingPotentials

noncomputable section
open Filter Set MeasureTheory
open scoped ContDiff Topology Manifold
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.Mabuchi
open ComplexFiberBundle.Geometry.Mabuchi.HolomorphicVariation
open ComplexFiberBundle.Geometry.Mabuchi.IntegralTransport
open ComplexFiberBundle.Geometry.KahlerFibrations.ComponentPrimitives
open ComplexFiberBundle.Geometry.KahlerFibrations.WeakPrimitive.Distributional
open ComplexFiberBundle.Geometry.KahlerFibrations.CscK

namespace ComplexFiberBundle.Geometry.Mabuchi.Albanese

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y] [MeasurableSpace Y]

local notation "E" => Coord n

open ComplexFiberBundle.Geometry.KahlerFibrations.ChernCircle
open ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedKilling
open NzLean.HolomorphicConnections.FiniteEvaluationsForVerticalFields

variable [BorelSpace Y] [IsManifold 𝓘(ℂ,Coord n) ∞ Y] [CompactSpace Y] [T2Space Y]
  {om : Forms n Y}

/-- Let X be a vector field for which ι_X ω is closed. If every
holomorphic one-form annihilates X, then ι_X ω is exact. -/
theorem exactContraction (ho : Kahler om) {X : Patch n Y → E → E}
    (hX : KillsOneForms X)
    (ha : SmoothCovectorField (fun c z => om c z (X c z)))
    (hc : ClosedOne (fun c z => om c z (X c z))) :
    ∃ f : Y → ℝ, SmoothPotential (n := n) f ∧
      ∀ c z, z ∈ c.dom → fderiv ℝ (f ∘ c.param) z = om c z (X c z) := by
  obtain ⟨f,b,hf,hb,hd,hr,hs⟩ := splitClosed ho ha hc
  obtain ⟨V,hv,he⟩ := smoothCovectorDual ho (rotate b) (smooth_rotate hb)
  have h₀ (c : Patch n Y) (z : E) (hz : z ∈ c.dom) : wdiv (om c) (V.val c) z = 0 := by
    have h : (fun y => om c y (V.val c y)) =ᶠ[𝓝 z] rotate b c := by
      filter_upwards [c.openDom.mem_nhds hz] with y hy using he c y hy
    have e : localExterior (fun y => om c y (V.val c y)) z = 0 := by
      ext v w
      rw [localExterior,h.fderiv_eq]
      exact hr c z hz v w
    rw [wdiv_trace ho c hz (hv c z hz),e]
    simp [traceA]
  let W := fun c z => (f ∘ c.param) z • V.val c z
  have hw : PoissonFieldLaw W := by
    intro c d z g hz hy hg h
    dsimp only [W,Function.comp_apply]
    rw [map_smul,V.property.1 c d z g hz hy hg h,h.self_of_nhds]
  have hsm (c : Patch n Y) : ContDiffOn ℝ ∞ (W c) c.dom :=
    fun z hz => (((hf.2 c).contDiffAt (c.openDom.mem_nhds hz)).smul (hv c z hz)).contDiffWithinAt
  have henergy (c : Patch n Y) (z : E) (hz : z ∈ c.dom) :
      wdiv (om c) (W c) z = om c z (V.val c z) (Complex.I • V.val c z) := by
    have hx : om c z (X c z) (V.val c z) = 0 := by
      rw [skew_alt ((ho.1 c).2.2 z hz).1 (V.val c z) (X c z),he c z hz,
        vanishing_rotate hX hb hd hr c z hz,neg_zero]
    have h : om c z (X c z) (V.val c z) =
        b c z (V.val c z) + fderiv ℝ (f ∘ c.param) z (V.val c z) :=
      congrArg (fun p : Covector n => p (V.val c z)) (hs c z)
    dsimp only [W]
    rw [wdiv_mul (((hf.2 c).contDiffAt (c.openDom.mem_nhds hz)).differentiableAt (by simp))
      ((hv c z hz).differentiableAt (by simp)),h₀ c z hz,mul_zero,zero_add,he c z hz]
    change _ = b c z (J n (J n (V.val c z)))
    rw [J_sq,map_neg]
    linarith
  have hz : ∀ c, ∀ z ∈ c.dom, wdiv (om c) (W c) z = 0 := by
    apply wdiv_zero_of_nonneg ho hw hsm
    intro c z hz
    rw [henergy c z hz]
    by_cases e : V.val c z = 0
    · simp [e]
    exact (((ho.1 c).2.2 z hz).2.2.1 _ e).le
  refine ⟨f,hf,?_⟩
  intro c z hcz
  have e : V.val c z = 0 := by
    by_contra h
    exact (((ho.1 c).2.2 z hcz).2.2.1 _ h).ne
      ((hz c z hcz).symm.trans (henergy c z hcz))
  have he' : rotate b c z = 0 := by rw [← he c z hcz,e,map_zero]
  have hzero : b c z = 0 := by
    ext v
    have h : b c z (J n (J n v)) = 0 := DFunLike.congr_fun he' (J n v)
    rw [J_sq,map_neg,neg_eq_zero] at h
    exact h
  have h := hs c z
  rw [hzero,zero_add] at h
  exact h.symm

/-- For a smooth one-parameter group of holomorphic isometries,
annihilation by the Albanese differentials implies the Hamiltonian
identity in every holomorphic chart. -/
theorem hamiltonianOfFlow (ho : Kahler om) (F : HolFlow n Y)
    (hk : ∀ t, pull (F.φ t) om = om) (hX : KillsOneForms F.W) :
    ∃ f : Y → ℝ, SmoothPotential (n := n) f ∧
      ∀ c z, z ∈ c.dom → fderiv ℝ (f ∘ c.param) z = om c z (F.W c z) := by
  apply exactContraction ho hX _ (contraction_closed (F := F) ho hk)
  constructor
  · intro c _ z hz
    have hs := ((F.hol c).contDiffAt (c.openDom.mem_nhds hz)).restrict_scalars ℝ
    exact ((ho.1 c).1.contDiffAt (c.openDom.mem_nhds hz)).clm_apply hs
  · intro c d h₁ h₂ z hz hi v
    have hy : changeParam c d z ∈ d.dom := (readSpec d hi).1
    have hg := (overlap_transition h₁ h₂ hz hi).differentiableAt (by simp)
    have h : ∀ᶠ x in 𝓝 z, c.param x = d.param (changeParam c d x) := by
      filter_upwards [(c.hol _ hz).continuousAt (d.openImage.mem_nhds hi)] with x hx
      exact (readSpec d hx).2.1.symm
    have ht := ho.2 c d z _ hz hy hg h (F.W c z) v
    rw [field_law F c d z _ hz hy hg h] at ht
    exact ht.symm

theorem hamiltonianOfGenerator (ho : Kahler om) (F : HolFlow n Y)
    {Z : holFields E Y} (hZ : Generates Z F)
    (hk : ∀ t, pull (F.φ t) om = om) (hX : KillsOneForms F.W) :
    Hamiltonian om Z := by
  obtain ⟨f,hf,he⟩ := hamiltonianOfFlow ho F hk hX
  refine ⟨f,hf,fun c z hz => ?_⟩
  rw [← hZ c z hz,he c z hz]

end ComplexFiberBundle.Geometry.Mabuchi.Albanese
end
