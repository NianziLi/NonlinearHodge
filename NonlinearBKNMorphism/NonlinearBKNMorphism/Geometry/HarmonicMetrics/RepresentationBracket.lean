import NonlinearBKNMorphism.Geometry.HiggsBundles.PseudocurvatureCorrespondence
import NonlinearBKNMorphism.Geometry.HarmonicMetrics.QuotientGram

/-! # The derivative of a holomorphic matrix representation preserves brackets -/

noncomputable section
open Filter Matrix ChartedSpace IsManifold
open scoped Topology Manifold ContDiff Matrix.Norms.Frobenius
open NonlinearHodge.PaperGeometry
open NzLean.ComplexGeometry.AssociatedBundle
open NzLean.DifferentialGeometry.Lemma232
open NzLean.NonlinearHarmonicMetrics.Lemma54

namespace ComplexFiberBundle.Geometry.HarmonicMetrics
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

universe u
variable {n : ℕ}
local instance bracketTopology : TopologicalSpace (HMat n) :=
  (inferInstance : NormedAddCommGroup (HMat n)).toUniformSpace.toTopologicalSpace
local instance bracketModule : Module ℝ (HMat n) :=
  (inferInstance : NormedSpace ℝ (HMat n)).toModule
local instance bracketCModule : Module ℂ (HMat n) :=
  (inferInstance : NormedSpace ℂ (HMat n)).toModule
local instance bracketCharts : ChartedSpace (HMat n) (HMat n) := chartedSpaceSelf _

variable (G : ComplexManifold.{u}) [Group G.carrier] [LieGroup 𝓘(ℂ,G.model) ∞ G.carrier]

private theorem centerSmooth :
    ContMDiffAt 𝓘(ℂ,G.model) 𝓘(ℂ,G.model) ∞ (fromCenter G 1) 0 := by
  let e := chartAt G.model (1 : G.carrier)
  have h : ContMDiffOn 𝓘(ℂ,G.model) 𝓘(ℂ,G.model) ∞ e.symm e.target :=
    contMDiffOn_chart_symm
  have he : 0 + e 1 ∈ e.target := by
    rw [zero_add]
    exact e.map_source (mem_chart_source _ _)
  have h₁ : ContDiffAt ℂ ∞ (fun x : G.model => x + e 1) 0 :=
    contDiffAt_id.add contDiffAt_const
  exact (h.contMDiffAt (e.open_target.mem_nhds he)).comp 0 h₁.contMDiffAt

private theorem unitProductSmooth : ContDiffAt ℂ 2 (unitProduct G) (0,0) := by
  let e := chartAt G.model (1 : G.carrier)
  let p : G.model × G.model → G.carrier :=
    fun w => fromCenter G 1 w.1 * fromCenter G 1 w.2
  have hf : ContDiffAt ℂ ∞ (@Prod.fst G.model G.model) (0,0) := contDiffAt_fst
  have hs : ContDiffAt ℂ ∞ (@Prod.snd G.model G.model) (0,0) := contDiffAt_snd
  have hp : ContMDiffAt 𝓘(ℂ,G.model × G.model) 𝓘(ℂ,G.model) ∞ p (0,0) :=
    ((centerSmooth G).comp (f := @Prod.fst G.model G.model) (0,0) hf.contMDiffAt).mul
      ((centerSmooth G).comp (f := @Prod.snd G.model G.model) (0,0) hs.contMDiffAt)
  have he : p (0,0) ∈ e.source := by
    simp only [p,fromCenter_zero,one_mul]
    exact mem_chart_source _ _
  have h : ContMDiffOn 𝓘(ℂ,G.model) 𝓘(ℂ,G.model) ∞ e e.source :=
    contMDiffOn_chart
  have h' := ((h.contMDiffAt (e.open_source.mem_nhds he)).comp (0,0) hp).contDiffAt
  exact (h'.sub (contDiffAt_const (c := e 1))).of_le (by simp)

omit [LieGroup 𝓘(ℂ,G.model) ∞ G.carrier] in
private theorem centeredRepresentationD (ρ : G.carrier →* HMat n)
    (σ : G.model →L[ℂ] HMat n)
    (hσ : HasMFDerivAt 𝓘(ℂ,G.model) 𝓘(ℂ,HMat n) (fun g => ρ g) (1:G.carrier) σ) :
    HasFDerivAt (fun x => ρ (fromCenter G 1 x)) σ 0 := by
  let e := chartAt G.model (1 : G.carrier)
  have hd : HasFDerivAt (fun z => ρ (e.symm z)) σ (e 1) :=
    hσ.2.hasFDerivAt (by
      refine Filter.mem_of_superset Filter.univ_mem ?_
      intro z _
      exact ⟨z,rfl⟩)
  have h : HasFDerivAt (fun x : G.model => x + e 1)
      (ContinuousLinearMap.id ℂ G.model) 0 := (hasFDerivAt_id _).add_const _
  have he : HasFDerivAt (fun z => ρ (e.symm z)) σ (0 + e 1) := by rw [zero_add]; exact hd
  exact he.comp 0 h

/-- Work on the product with the group model so that the signed-action
bracket theorem applies in every universe. The matrix component is the
usual left action. Its signed field at w is minus σ(a) times w. -/
theorem representation_bracket [NormedSpace ℝ G.model] [IsScalarTower ℝ ℂ G.model]
    [FiniteDimensional ℂ G.model] (ρ : G.carrier →* HMat n)
    (σ : G.model →L[ℂ] HMat n)
    (hρ : ContMDiff 𝓘(ℂ,G.model) 𝓘(ℂ,HMat n) ∞ (fun g => ρ g))
    (hσ : HasMFDerivAt 𝓘(ℂ,G.model) 𝓘(ℂ,HMat n) (fun g => ρ g) (1:G.carrier) σ)
    (a b : G.model) :
    σ (algebraBracket (unitProduct G) a b) = σ a * σ b - σ b * σ a := by
  let _ : IsTopologicalGroup G.carrier := topologicalGroup_of_lieGroup 𝓘(ℂ,G.model) ∞
  let V := G.model × HMat n
  let z : V := (0,1)
  let F : G.model × V → V := fun q => (0,ρ (fromCenter G 1 q.1) * q.2.2)
  have hd := centeredRepresentationD G ρ σ hσ
  have hR : ContDiffAt ℂ ∞ (fun x => ρ (fromCenter G 1 x)) 0 :=
    ((hρ _).comp 0 (centerSmooth G)).contDiffAt
  have hf (w : V) : ContDiffAt ℂ 2 F (0,w) := by
    have h₁ : ContDiffAt ℂ ∞ (@Prod.fst G.model V) (0,w) := contDiffAt_fst
    have h₂ : ContDiffAt ℂ ∞ (fun q : G.model × V => q.2.2) (0,w) :=
      contDiffAt_snd.comp _ contDiffAt_snd
    have hfull : ContDiffAt ℂ ∞ F (0,w) :=
      (contDiffAt_const (c := (0 : G.model))).prodMk
        ((hR.comp (f := @Prod.fst G.model V) (0,w) h₁).mul h₂)
    exact hfull.of_le (by simp)
  have hunit : F (0,z) = z := by simp [F,z]
  have hid : (fun g => unitProduct G (0,g)) =ᶠ[𝓝 0] id := by
    filter_upwards [centered_fromCenter G (1 : G.carrier)] with g hg
    simpa only [unitProduct, fromCenter_zero, one_mul, id_eq] using hg
  have ha : ∀ᶠ g in 𝓝 (0 : G.model),
      (fun h => F (unitProduct G (h,g),z)) =ᶠ[𝓝 (0 : G.model)] (fun h => F (h,F (g,z))) := by
    filter_upwards [near_source G (1 : G.carrier) (fromCenter_limit G 1)] with g hg
    have ht := (fromCenter_limit G 1).mul_const (fromCenter G 1 g)
    rw [one_mul] at ht
    filter_upwards [ht.eventually ((chartAt G.model (1 : G.carrier)).open_source.mem_nhds hg)]
      with h hh
    simp only [unitProduct, F, fromCenter_centered G 1 _ hh, map_mul, Matrix.mul_assoc]
  let L : G.model → V →L[ℂ] V := fun c => (0 : V →L[ℂ] G.model).prod
    ((ContinuousLinearMap.mul ℂ (HMat n) (-σ c)).comp (ContinuousLinearMap.snd ℂ G.model (HMat n)))
  have hτ (c : G.model) : (fun w => tau F w c) = ⇑(L c) := by
    funext w
    rw [← negative_slice F w c ((hf w).differentiableAt (by decide))]
    have ht := (hasFDerivAt_const (𝕜 := ℂ) (0 : G.model) (0 : G.model)).prodMk
      (hd.mul_const' w.2)
    change fderiv ℂ (fun x => ((0 : G.model),ρ (fromCenter G 1 x) * w.2)) 0 (-c) = _
    rw [ht.fderiv]
    change ((0 : G.model),σ (-c) * w.2) = (0,(-σ c) * w.2)
    rw [map_neg]
  have hb := signed_action_bracket (unitProduct G) F z (unitProductSmooth G) (hf z)
    hunit hid ha a b
  rw [hτ a,hτ b,show tau F z (algebraBracket (unitProduct G) a b) = _
      from congrFun (hτ _) z,fieldBracket,(L a).hasFDerivAt.fderiv,(L b).hasFDerivAt.fderiv] at hb
  have eq := congrArg Prod.snd hb
  change (-σ b) * ((-σ a) * 1) - (-σ a) * ((-σ b) * 1) =
    (-σ (algebraBracket (unitProduct G) a b)) * 1 at eq
  simp only [mul_one,neg_mul_neg] at eq
  rw [← neg_sub] at eq
  exact (neg_injective eq).symm

end ComplexFiberBundle.Geometry.HarmonicMetrics
end
