import ComplexFiberBundle.Geometry.HodgeVariation.MarkedCTWFields
import ComplexFiberBundle.Geometry.HodgeVariation.ChernFrameSpeed

noncomputable section
open Filter Set
open ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation
open ComplexFiberBundle.Geometry.HodgeVariation.RelativeJoint.Coordinates
open Dirichlet.Parametric BeltramiEnergy
open scoped Topology ContDiff
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.Isom
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation.Connection.Product
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential

namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {P E S G ι κ η α Z F Q D ν δ U : Type*}
    [TopologicalSpace P] [TopologicalSpace S] [Group G] [TopologicalSpace G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    [TopologicalSpace Q] [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    {A : Atlas P E S G ι} {B : Atlas Q D S G ν}
    {C : Charts S (Fin 2 → ℝ) α} {H : Charts G Z η} {e : η}
    {j : CurveAtlas S κ} {u u₀ : FixedTensor ι E Z}
    {j' : CurveAtlas S δ} {v : FixedTensor ν D Z}
    [IsTopologicalGroup G] [FiniteDimensional ℂ Z]

/-- Read the original Higgs form on any real direction using a
moving holomorphic frame. The coordinate derivative and the adjoint
action of the change of frame occur separately. -/
theorem moving_axis_value (pr : Principal B C H) (hg : ComplexSemisimple H e)
    (hj : FramedAtlas.CurveCompatible j' C) (hv : fixedPair B H e F v)
    (V : FramedAtlas B j' H v) (W : FramedAtlas A j H u₀)
    (m : SliceMotion j U) {y : U} {a : S ≃ₜ S} {f : P ≃ₜ Q}
    (hf : ∀ p, B.π (f p) = a (A.π p)) (ht : Isom.tensor A B u v f)
    {i : κ} {k : δ} {z : ℂ} {ζ : ℂ → ℂ}
    (he : ζ =ᶠ[𝓝 z] fun w => j'.e k (a ((j.e i).symm (m.localMap i (y,w)))))
    (hζ : DifferentiableAt ℝ ζ z)
    (hy : m.localMap i (y,z) ∈ (j.e i).target) (hz : ζ z ∈ (j'.e k).target)
    (hm : DifferentiableAt ℝ (m.localMap i) (y,z))
    {g : G} (hframe : f (W.σ i (m.localMap i (y,z))) = B.R g (V.σ k (ζ z)))
    {l : ι} (hl : W.σ i (m.localMap i (y,z)) ∈ (A.c l).source) (d : ℂ) :
    let x := m.localMap i (y,z)
    u.Φ l (A.c l (W.σ i x)) (fderiv ℝ (A.c l ∘ W.σ i) x (m.spatial i (y,z) d)) =
      fderiv ℝ ζ z d • adjointAt H e g⁻¹ (V.φ k (ζ z)) := by
  intro x
  let p := W.σ i x
  let b := fderiv ℝ (A.c l ∘ W.σ i) x (m.spatial i (y,z) d)
  let γ := fun t : ℝ => m.localMap i (y,z + t • d)
  let β := W.σ i ∘ γ
  have hγ : γ 0 = x := by simp [γ,x]
  have hγd : HasDerivAt γ (m.spatial i (y,z) d) 0 := by
    have dq : HasDerivAt (fun t : ℝ => (y,z + t • d)) (0,d) 0 :=
      (hasDerivAt_const 0 y).prodMk (along z d)
    have hd : HasFDerivAt (m.localMap i) (fderiv ℝ (m.localMap i) (y,z))
        (y,z + (0:ℝ) • d) := by rw [zero_smul,add_zero]; exact hm.hasFDerivAt
    exact hd.comp_hasDerivAt (0:ℝ) dq
  have hW := W.frame i x hy
  have hβ : Velocity A l p β b := by
    have dh := (hW.1.2.2.2 l hl).1.hasFDerivAt
    have dc := hW.1.2.2.1
    rw [← hγ] at dh dc
    refine ⟨congrArg (W.σ i) hγ,dc.comp hγd.continuousAt,?_⟩
    have e := dh.comp_hasDerivAt (0:ℝ) hγd
    rw [hγ] at e
    exact e
  obtain ⟨q,hq⟩ := B.cover (f p)
  obtain ⟨a',ha'⟩ := H.cover g
  have hβ' := ht.pushed hl hq hβ
  have hval := (ht.eval hl hq b).2
  change f p = _ at hframe
  rw [hframe] at hq hβ' hval
  obtain ⟨T,hT,hV⟩ := V.frame_speed pr hg hv hj hz ha' hq
  have hζ' : HasDerivAt (fun t : ℝ => ζ (z + t • d)) (fderiv ℝ ζ z d) 0 := by
    have hs : HasFDerivAt ζ (fderiv ℝ ζ z) (z + (0:ℝ) • d) := by
      rw [zero_smul,add_zero]
      exact hζ.hasFDerivAt
    exact hs.comp_hasDerivAt (0:ℝ) (along z d)
  have haxis : (T (transport A B l q f p b)).1 = fderiv ℝ ζ z d := by
    apply (hT _ _ hβ').1.unique
    apply hζ'.congr_of_eventuallyEq
    have hd : Tendsto (fun t : ℝ => z + t • d) (𝓝 0) (𝓝 z) := by
      have h₀ : Continuous (fun t : ℝ => z + t • d) := by fun_prop
      have ht₀ := h₀.tendsto 0
      simpa only [zero_smul,add_zero] using ht₀
    have hg' : Tendsto γ (𝓝 0) (𝓝 x) := hγ ▸ hγd.continuousAt.tendsto
    filter_upwards [hd.eventually he,hg'.eventually ((j.e i).open_target.eventually_mem hy)]
      with t h₁ h₂
    change j'.e k (B.π (f (W.σ i (γ t)))) = _
    rw [hf,(W.frame i (γ t) h₂).1.2.1]
    exact h₁.symm
  exact hval.trans (by rw [(hV _).2,haxis])

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked
end
