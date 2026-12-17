import ComplexFiberBundle.Geometry.HodgeVariation.MarkedClassLabels
import ComplexFiberBundle.Geometry.HodgeVariation.ChernFrameSpeed
import ComplexFiberBundle.Geometry.HodgeVariation.TransportedSliceMotion

noncomputable section
open Filter Set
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
    {j : CurveAtlas S κ} {u u₀ : FixedTensor ι E Z} {c : δ → OpenPartialHomeomorph S ℂ}
    [IsTopologicalGroup G] [FiniteDimensional ℂ Z]

/-- Read the transported field on a lift of the real coordinate axis.
The lift of the marking is chosen separately at the single parameter,
with no differentiability assumption on the gauge as it varies. -/
theorem coefficient_of_label (pr : Principal B C H) (hg : ComplexSemisimple H e)
    (hj : FramedAtlas.CurveCompatible j C) {x : stableClasses B c H e F}
    (v : Subtype (stablePair B c H e F)) (hv : Quot.mk _ v = x)
    (V : FramedAtlas B j H v.val) (W : FramedAtlas A j H u₀)
    (M : SliceMotion j U) {t : U} {a : S ≃ₜ S}
    (ha : M.α t = a.symm) (hl : Labels a A u x)
    {i : κ} {z : ℂ} (hz : z ∈ (j.e i).target)
    (hs : M.α t ((j.e i).symm z) ∈ (j.e i).source)
    (hd : DifferentiableAt ℝ (M.localMap i) (t,z))
    {l : ι} (hp : W.σ i (M.localMap i (t,z)) ∈ (A.c l).source) :
    let _ := hg.chartRing
    let y := M.localMap i (t,z)
    let b := fderiv ℝ (A.c l ∘ W.σ i) y (M.spatial i (t,z) 1)
    ∃ T : Z ≃ₗ[ℂ] Z, (∀ p q, T ⁅p,q⁆ = ⁅T p,T q⁆) ∧
      u.Φ l (A.c l (W.σ i y)) b = T (V.φ i z) := by
  intro _ y b
  obtain ⟨f,hf,_,htr,_⟩ := (labels_iff_lift v hv).mp hl
  have ht : Isom.tensor A B u v.val f := htr
  let p := W.σ i y
  let γ := fun s : ℝ => M.localMap i (t,z + s • (1:ℂ))
  let β := W.σ i ∘ γ
  have hγ : γ 0 = y := by simp [γ,y]
  have hγd : HasDerivAt γ (M.spatial i (t,z) 1) 0 := by
    have dq : HasDerivAt (fun s : ℝ => (t,z + s • (1:ℂ))) (0,1) 0 :=
      (hasDerivAt_const 0 t).prodMk (along z 1)
    have hd' : HasFDerivAt (M.localMap i) (fderiv ℝ (M.localMap i) (t,z))
        (t,z + (0:ℝ) • (1:ℂ)) := by rw [zero_smul,add_zero];exact hd.hasFDerivAt
    exact hd'.comp_hasDerivAt (0:ℝ) dq
  have hy : y ∈ (j.e i).target := (j.e i).map_source hs
  have hW := W.frame i y hy
  have hvβ : Velocity A l p β b := by
    have dh := (hW.1.2.2.2 l hp).1.hasFDerivAt
    have dc := hW.1.2.2.1
    rw [← hγ] at dh dc
    refine ⟨congrArg (W.σ i) hγ,dc.comp hγd.continuousAt,?_⟩
    have d := dh.comp_hasDerivAt (0:ℝ) hγd
    rw [hγ] at d
    exact d
  have hπ : B.π (f p) = (j.e i).symm z := by
    rw [hf,hW.1.2.1,show y = j.e i (M.α t ((j.e i).symm z)) from rfl,
      (j.e i).left_inv hs,ha,a.apply_symm_apply]
  obtain ⟨k,hk⟩ := B.cover (f p)
  obtain ⟨g,hg'⟩ := (B.fibers (V.σ i z) (f p)).mp
    ((V.frame i z hz).1.2.1.trans hπ.symm)
  obtain ⟨m,hm⟩ := H.cover g
  have hvf := ht.pushed hp hk hvβ
  have hh := ht.eval hp hk b
  rw [← hg'] at hk hvf hh
  obtain ⟨T,hT,hV⟩ := V.frame_speed pr hg v.property.1 hj hz hm hk
  have hh₁ : (T (transport A B l k f p b)).1 = 1 := by
    have hz' : HasDerivAt (fun t : ℝ => z + t • (1:ℂ)) 1 0 := along z 1
    apply (hT _ _ hvf).1.unique
    apply hz'.congr_of_eventuallyEq
    have hcon : ContinuousAt (fun s : ℝ => M.α t ((j.e i).symm (z + s • (1:ℂ)))) 0 := by
      have he : ContinuousAt (a.symm ∘ (j.e i).symm) (z + (0:ℝ) • (1:ℂ)) := by
        rw [zero_smul,add_zero]
        exact a.symm.continuous.continuousAt.comp ((j.e i).symm.continuousAt hz)
      rw [ha]
      exact he.comp (f := fun s : ℝ => z + s • (1:ℂ)) hz'.continuousAt
    have ht₀ : M.α t ((j.e i).symm (z + (0:ℝ) • (1:ℂ))) ∈ (j.e i).source :=
      by rw [zero_smul,add_zero];exact hs
    have hz₀ : z + (0:ℝ) • (1:ℂ) ∈ (j.e i).target := by simpa using hz
    filter_upwards [hcon.eventually ((j.e i).open_source.eventually_mem ht₀),
      hz'.continuousAt.eventually ((j.e i).open_target.eventually_mem hz₀)] with s hs' hz'
    have hsγ : γ s ∈ (j.e i).target := (j.e i).map_source hs'
    change j.e i (B.π (f (W.σ i (γ s)))) = _
    rw [hf,(W.frame i (γ s) hsγ).1.2.1]
    unfold γ SliceMotion.localMap
    rw [(j.e i).left_inv hs',ha,a.apply_symm_apply,(j.e i).right_inv hz']
  refine ⟨hg.adjointEquiv g⁻¹,hg.adjoint_bracket _,?_⟩
  rw [hh.2,(hV _).2,hh₁,one_smul]
  rfl

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked
end
