import ComplexFiberBundle.Geometry.HodgeVariation.ChernFrameSpeed
import ComplexFiberBundle.Geometry.HodgeVariation.ChernCompactSpeeds

noncomputable section
open Set Filter
open scoped Topology ContDiff ComplexConjugate
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.Isom
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential

namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked.FramedAtlas

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {P E S G ι κ η α Z F : Type*}
    [TopologicalSpace P] [TopologicalSpace S] [Group G] [TopologicalSpace G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {A : Atlas P E S G ι} {D : Charts S (Fin 2 → ℝ) α} {H : Charts G Z η} {e : η}
    {j : CurveAtlas S κ} {u : FixedTensor ι E Z}
    [IsTopologicalGroup G] [FiniteDimensional ℂ Z]


omit [Group G] [IsTopologicalGroup G] [FiniteDimensional ℂ Z] in
theorem frame_lift_velocity (U : FramedAtlas A j H u) {i : κ} {z : ℂ}
    (hz : z ∈ (j.e i).target) {γ : ℝ → ℂ} (hγ : γ 0 = z) {a : ℂ} (ha : HasDerivAt γ a 0) :
    ∃ l, U.σ i z ∈ (A.c l).source ∧
      ∃ w, Velocity A l (U.σ i z) (U.σ i ∘ γ) w := by
  obtain ⟨l,hl⟩ := A.cover (U.σ i z)
  have hs := U.frame i z hz
  have hd : DifferentiableAt ℝ (A.c l ∘ U.σ i) (γ 0) := hγ.symm ▸ (hs.1.2.2.2 l hl).1
  have hc : ContinuousAt (U.σ i) (γ 0) := hγ.symm ▸ hs.1.2.2.1
  exact ⟨l,hl,_,congrArg (U.σ i) hγ,hc.comp ha.continuousAt,
    hd.hasFDerivAt.comp_hasDerivAt (0:ℝ) ha⟩

omit [FiniteDimensional ℂ Z] in
theorem orbit_frame_velocity (U : FramedAtlas A j H u) (pr : Principal A D H)
    (hg : ComplexSemisimple H e) {i : κ} {z : ℂ} (hz : z ∈ (j.e i).target)
    (g : G) (v : Z) :
    let p := A.R g (U.σ i z)
    let β := orbit A H e p v
    HasDerivAt (fun t => j.e i (A.π (β t))) 0 0 ∧
    HasDerivAt (fun t => H.c e (U.ratio pr i (β t) * g⁻¹)) (adjointAt H e g v) 0 := by
  intro p β
  let k := fun t : ℝ => (H.c e).symm (H.c e 1 + t • v)
  have hx : ∀ t, β t = A.R (g * k t) (U.σ i z) := fun t => pr.act _ _ _
  have hy (t : ℝ) : A.π (β t) = (j.e i).symm z :=
    ((A.fibers (U.σ i z) (β t)).mpr ⟨_,(hx t).symm⟩).symm.trans (U.frame i _ hz).1.2.1
  have hr (t : ℝ) : U.ratio pr i (β t) = g * k t := by
    apply U.ratio_eq pr ((j.e i).map_target hz)
    rw [U.section_value hz,hx]
  have h₀ : k 0 = 1 := by simp [k,(H.c e).left_inv hg.identityChart]
  have hl : HasDerivAt (fun t : ℝ => H.c e 1 + t • v) v 0 :=
    along (H.c e 1) v
  have hm : H.c e 1 + (0:ℝ) • v ∈ (H.c e).target := by
    simpa using (H.c e).map_source hg.identityChart
  have hc : ContinuousAt k 0 :=
    ((H.c e).symm.continuousAt hm).comp (f := fun t : ℝ => H.c e 1 + t • v) hl.continuousAt
  have hd : HasDerivAt (fun t => H.c e (k t)) v 0 := by
    apply hl.congr_of_eventuallyEq
    filter_upwards [hl.continuousAt.eventually ((H.c e).open_target.eventually_mem hm)] with t ht
    exact (H.c e).right_inv ht
  simp_rw [hy,hr]
  exact ⟨hasDerivAt_const _ _,centered_conjugate_speed hg g h₀ hc hd⟩

omit [IsTopologicalGroup G] [FiniteDimensional ℂ Z] in
theorem flat_frame_velocity_input (U : FramedAtlas A j H u) (pr : Principal A D H)
    {i : κ} {z : ℂ} (hz : z ∈ (j.e i).target) {s : S → P}
    (hs : ∀ᶠ y in 𝓝 ((j.e i).symm z), A.π (s y) = y) (g : G)
    {γ : ℝ → ℂ} (hγ : γ 0 = z) {a : ℂ} (ha : HasDerivAt γ a 0) :
    let f := fun w => U.ratio pr i (s ((j.e i).symm w))
    let r := (f z)⁻¹ * g
    let β := fun t => A.R r (s (A.π (U.σ i (γ t))))
    A.R r (s ((j.e i).symm z)) = A.R g (U.σ i z) ∧
    HasDerivAt (fun t => j.e i (A.π (β t))) a 0 ∧
    (fun t => U.ratio pr i (β t) * g⁻¹) =ᶠ[𝓝 0] (fun t => f (γ t) * (f z)⁻¹) := by
  intro f r β
  have hf (w : ℂ) (hw : w ∈ (j.e i).target) (hp : A.π (s ((j.e i).symm w)) = (j.e i).symm w) :
      s ((j.e i).symm w) = A.R (f w) (U.σ i w) := by
    have hx := U.recover pr i (s ((j.e i).symm w)) (by rw [hp]; exact (j.e i).map_target hw)
    rw [hp,U.section_value hw] at hx
    exact hx.symm
  have hf₀ := hf z hz hs.self_of_nhds
  have hγ₀ : Tendsto γ (𝓝 0) (𝓝 z) := hγ ▸ ha.continuousAt.tendsto
  have hq : ∀ᶠ t in 𝓝 0, j.e i (A.π (β t)) = γ t ∧
      U.ratio pr i (β t) * g⁻¹ = f (γ t) * (f z)⁻¹ := by
    filter_upwards [hγ₀.eventually ((j.e i).open_target.eventually_mem hz),
      hγ₀.eventually ((j.e i).symm.continuousAt hz |>.eventually hs)] with t ht ht'
    have hβ : β t = A.R (f (γ t)*r) (U.σ i (γ t)) := by
      dsimp only [β]
      rw [(U.frame i _ ht).1.2.1,hf (γ t) ht ht',pr.act]
    have hπ : A.π (β t) = (j.e i).symm (γ t) :=
      ((A.fibers (U.σ i (γ t)) (β t)).mpr ⟨_,hβ.symm⟩).symm.trans (U.frame i _ ht).1.2.1
    have hr : U.ratio pr i (β t) = f (γ t)*r := by
      apply U.ratio_eq pr ((j.e i).map_target ht)
      rw [U.section_value ht,hβ]
    rw [hπ,(j.e i).right_inv ht,hr]
    exact ⟨rfl,by simp [r,mul_assoc]⟩
  refine ⟨?_,ha.congr_of_eventuallyEq (hq.mono fun _ h => h.1),hq.mono fun _ h => h.2⟩
  rw [hf₀,pr.act]
  simp [r]

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked.FramedAtlas
end
