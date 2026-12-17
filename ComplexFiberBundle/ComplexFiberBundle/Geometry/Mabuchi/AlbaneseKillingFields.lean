import ComplexFiberBundle.Geometry.Mabuchi.AlbaneseHamiltonian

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

variable [BorelSpace Y] [IsManifold 𝓘(ℂ,Coord n) ∞ Y]
  {om : Forms n Y}

private theorem evaluation_holomorphic (F : HolFlow n Y) {α : Patch n Y → E → StrongDual ℂ E}
    (hα : HolomorphicOne α) (c : Patch n Y) (z : E) (hz : z ∈ c.dom) :
    DifferentiableAt ℂ (fun t => α c t (F.W c t)) z := by
  let b := Pi.basisFun ℂ (Fin n)
  have h : (fun t => α c t (F.W c t)) =
      (fun t => ∑ i, F.W c t i * α c t (b i)) := by
    funext t
    have e := congrArg (α c t) (b.sum_repr (F.W c t))
    symm
    simpa only [b,map_sum,map_smul,smul_eq_mul,Pi.basisFun_repr] using e
  rw [h]
  exact DifferentiableAt.fun_sum fun i _ =>
    ((differentiableAt_pi.mp (((F.hol c).contDiffAt (c.openDom.mem_nhds hz)).differentiableAt
      (by simp))) i).mul (hα.1 c z hz _)

private theorem evaluation_glue (F : HolFlow n Y) {α : Patch n Y → E → StrongDual ℂ E}
    (hα : HolomorphicOne α) :
    ∃ g : Y → ℂ, ∀ c z, z ∈ c.dom → g (c.param z) = α c z (F.W c z) := by
  classical
  choose d hd using (fun y : Y => patchCover (n := n) y)
  let g := fun y => α (d y) (reader (d y) y) (F.W (d y) (reader (d y) y))
  refine ⟨g,?_⟩
  intro c z hz
  let y := c.param z
  have hi : c.param z ∈ chartSet (d y) := hd y
  have hy : changeParam c (d y) z ∈ (d y).dom := (readSpec (d y) hi).1
  have hg := (overlap_transition (allPatchesSmooth c)
    (allPatchesSmooth (d y)) hz hi).differentiableAt (by simp)
  have ht : ∀ᶠ t in 𝓝 z, c.param t = (d y).param (changeParam c (d y) t) := by
    filter_upwards [(c.hol _ hz).continuousAt ((d y).openImage.mem_nhds hi)] with t ht
    exact (readSpec (d y) ht).2.1.symm
  have he : fderiv ℂ (changeParam c (d y)) z (F.W c z) = F.W (d y) (changeParam c (d y) z) := by
    have h := field_law F c (d y) z _ hz hy hg ht
    rwa [(hg.hasFDerivAt.restrictScalars ℝ).fderiv] at h
  have h := hα.2 c (d y) z hz hi (F.W c z)
  rwa [he] at h

variable [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]

omit [T2Space Y] in
theorem evaluation_constant (F : HolFlow n Y) {α : Patch n Y → E → StrongDual ℂ E}
    (hα : HolomorphicOne α) :
    ∃ a : ℂ, ∀ c z, z ∈ c.dom → α c z (F.W c z) = a := by
  obtain ⟨g,hg⟩ := evaluation_glue F hα
  have h (c : Patch n Y) (z : E) (hz : z ∈ c.dom) :
      DifferentiableAt ℂ (g ∘ c.param) z :=
    (evaluation_holomorphic F hα c z hz).congr_of_eventuallyEq
      ((c.openDom.eventually_mem hz).mono (hg c))
  have hc : Continuous g := by
    apply continuous_iff_continuousAt.mpr
    intro y
    obtain ⟨c,hc⟩ := patchCover (n := n) y
    have hr := readSpec c hc
    have p := (h c _ hr.1).continuousAt.comp (f := reader c) hr.2.2.continuousAt
    apply p.congr_of_eventuallyEq
    filter_upwards [c.openImage.mem_nhds hc] with x hx
    exact congrArg g (readSpec c hx).2.1.symm
  obtain ⟨p,_,hp⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hc.norm.continuousOn
  have hu : IsOpen {y | g y = g p} := by
    apply isOpen_iff_mem_nhds.mpr
    intro y hy
    obtain ⟨c,hc⟩ := patchCover (n := n) y
    have hr := readSpec c hc
    have hm : IsLocalMax (norm ∘ g ∘ c.param) (reader c y) := by
      apply IsMaxOn.isLocalMax (s := univ) _ univ_mem
      intro z _
      change ‖g (c.param z)‖ ≤ ‖g (c.param (reader c y))‖
      rw [hr.2.1,show g y = g p from hy]
      exact hp (mem_univ _)
    have he := Complex.eventually_eq_of_isLocalMax_norm
      ((c.openDom.eventually_mem hr.1).mono (h c)) hm
    filter_upwards [c.openImage.mem_nhds hc,hr.2.2.continuousAt.eventually he] with x hx hh
    change g (c.param (reader c x)) = g (c.param (reader c y)) at hh
    rw [(readSpec c hx).2.1,hr.2.1] at hh
    exact hh.trans hy
  have he := (show IsClopen {y | g y = g p} from ⟨isClosed_eq hc continuous_const,hu⟩).eq_univ
    ⟨p,rfl⟩
  refine ⟨g p,fun c z hz => (hg c z hz).symm.trans ?_⟩
  exact show c.param z ∈ {y | g y = g p} from he.symm ▸ mem_univ _

/-- The holomorphic Killing fields annihilated by the Albanese
differentials are exactly the Hamiltonian ones. -/
theorem killing_iff_hamiltonian (ho : Kahler om) (F : HolFlow n Y)
    {Z : holFields E Y} (hZ : Generates Z F)
    (hk : ∀ t, pull (F.φ t) om = om) :
    KillsOneForms F.W ↔ Hamiltonian om Z := by
  refine ⟨hamiltonianOfGenerator ho F hZ hk,?_⟩
  rintro ⟨f,hf,he⟩ α hα
  obtain ⟨a,ha⟩ := evaluation_constant F hα
  obtain ⟨y,_,hy⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hf.1.continuousOn
  obtain ⟨c,z,hz,rfl⟩ := patchCover (n := n) y
  have hm : IsLocalMax (f ∘ c.param) z := by
    exact Eventually.of_forall fun w => hy (mem_univ (c.param w))
  have hzero : F.W c z = 0 := by
    apply (kahler_invertible ho c hz).injective
    rw [map_zero,hZ c z hz,← he c z hz,hm.fderiv_eq_zero]
  have e := ha c z hz
  rw [hzero,map_zero] at e
  exact fun d w hw => (ha d w hw).trans e.symm

end ComplexFiberBundle.Geometry.Mabuchi.Albanese
end
