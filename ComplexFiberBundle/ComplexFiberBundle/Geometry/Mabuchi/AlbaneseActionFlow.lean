import ComplexFiberBundle.Geometry.Mabuchi.AlbaneseAction
noncomputable section
open Set Filter Topology
open scoped Manifold ContDiff
open NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics.CentralCompactImaginaryReturn
open NzLean.NonlinearHarmonicMetrics.CartanAdjointWeightFlow
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.Mabuchi.IntegralTransport
open NzLean.HolomorphicConnections.FiniteEvaluationsForVerticalFields
open ComplexFiberBundle.Geometry.KahlerFibrations.ChernCircle
open ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedKilling
open ComplexFiberBundle.Geometry.KahlerFibrations.Matsushima
open ComplexFiberBundle.Algebra.LieGroups.RealCenter

namespace ComplexFiberBundle.Geometry.Mabuchi.Albanese

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6


open ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
open private exponential_line fixed_of_zero from
  ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedExponentialFixedPoint
variable {G : ComplexManifold.{0}} [Group G.carrier] [LieGroup 𝓘(ℂ,G.model) ∞ G.carrier]
variable {n : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] [BorelSpace Y] [IsManifold 𝓘(ℂ,Coord n) ∞ Y]
  {om : Forms n Y}
  [CompactSpace Y] [T2Space Y]

/-- The flow is the given orbital action at every time, including in the
    non-isometric imaginary directions. -/
theorem action_flow (A : Action n Y (complexFrame G))
    (c : ExpChart G.carrier G.model)
    (hd : ∀ X, chartD G.model G.model c.exp 0 X = X)
    (hol : MDifferentiable 𝓘(ℂ,G.model) 𝓘(ℂ,G.model) c.exp) (X : G.model) :
    ∃ F : HolFlow n Y, F.φ = (fun t : ℝ => A.act (c.exp (t • X))) ∧
      F.W = patchField (A.rho X) := by
  let C := complexFrame G
  let γ := fun t : ℝ => c.exp (t • X)
  obtain ⟨hγ,hg⟩ := exponential_line (G := G) c hd hol X
  have hcont : Continuous γ := hol.continuous.comp (continuous_id.smul continuous_const)
  have shift (t : ℝ) : ∀ᶠ s in 𝓝 t, γ s = C.pt (C.read (γ (s-t))) * γ t := by
    have ht : Tendsto (fun s => s-t) (𝓝 t) (𝓝 0) := by
      simpa using (continuous_id.sub continuous_const).tendsto t (f := fun s : ℝ => s-t)
    filter_upwards [(hγ.tend.comp ht).eventually C.pt_read] with s hs
    rw [show C.pt (C.read (γ (s-t))) = γ (s-t) from hs]
    exact (congrArg γ (sub_add_cancel s t)).symm.trans (hγ.add _ _)
  obtain ⟨F,hF⟩ := compactHolomorphicFlow (A.rho X)
  have hr : ∀ d, ContDiffOn ℂ ∞ (patchField (A.rho X) d) d.dom := hF ▸ F.hol
  have hz (y) : (A.act (γ 0)).e y = y := by
    rw [show γ 0 = 1 from hγ.zero,A.one]
  have ha (t s y) : (A.act (γ (t+s))).e y = (A.act (γ t)).e ((A.act (γ s)).e y) := by
    rw [show γ (t+s) = γ t * γ s from hγ.add t s,A.mul]
  have hj : Continuous (fun p : ℝ × Y => (A.act (γ p.1)).e p.2) :=
    A.cont.comp ((hcont.comp continuous_fst).prodMk continuous_snd)
  refine ⟨⟨fun t => A.act (γ t),patchField (A.rho X),hr,hz,ha,hj,?_,?_⟩,rfl,rfl⟩
  · intro b d t x hx hy
    let b' := move (A.act (γ t)) b
    let f := fun p : ℝ × Coord n => (C.read (γ (p.1-t)),p.2)
    have h₁ : ContDiffAt ℝ ∞ (fun s => C.read (γ s)) (((t,x) : ℝ × Coord n).1-t) := by
      simp only [sub_self]
      exact hg
    have h₂ : ContDiffAt ℝ ∞ f (t,x) :=
      (h₁.comp (f := fun p : ℝ × Coord n => p.1-t) (t,x)
        (contDiffAt_fst.sub contDiffAt_const)).prodMk contDiffAt_snd
    have h₃ : ContDiffAt ℝ ∞ (fun p : G.model × Coord n =>
        reader d ((A.act (C.pt p.1)).e (b'.param p.2))) (f (t,x)) := by
      simp only [f,sub_self,show γ 0 = 1 from hγ.zero,C.read_one]
      exact (A.regular b' d x hx hy).restrict_scalars ℝ
    apply (h₃.comp (t,x) h₂).congr_of_eventuallyEq
    filter_upwards [(continuous_fst.tendsto (t,x)).eventually (shift t)] with p hp
    change reader d ((A.act (γ p.1)).e (b.param p.2)) =
      reader d ((A.act (C.pt (C.read (γ (p.1-t))))).e ((A.act (γ t)).e (b.param p.2)))
    rw [hp,A.mul]
  · intro d t y hy
    let x := reader d ((A.act (γ t)).e y)
    have hx : x ∈ d.dom := (readSpec d hy).1
    let q := fun z => reader d ((A.act (C.pt z)).e (d.param x))
    have hs : ContDiffAt ℝ ∞ q 0 :=
      ((A.eval_reg d x hx).restrict_scalars ℝ).comp (f := fun z => (z,x)) (0:G.model)
        (contDiffAt_id.prodMk contDiffAt_const)
    have hh : HasFDerivAt q (fderiv ℝ q 0) (C.read (γ 0)) := by
      rw [show γ 0 = 1 from hγ.zero,C.read_one]
      exact (hs.differentiableAt (by simp)).hasFDerivAt
    have hv : HasDerivAt (fun s => q (C.read (γ s))) (patchField (A.rho X) d x) (t-t) := by
      rw [sub_self,← A.rho_tangent d x hx]
      exact hh.comp_hasDerivAt 0 hγ.deriv
    apply (hv.comp_sub_const t t).congr_of_eventuallyEq
    filter_upwards [shift t] with s hs'
    rw [hs',A.mul]
    unfold q
    rw [show d.param x = (A.act (γ t)).e y from (readSpec d hy).2.1]

end ComplexFiberBundle.Geometry.Mabuchi.Albanese
end
