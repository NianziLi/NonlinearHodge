import NonlinearBKNMorphism.Geometry.Graphs.InducedAtlas
import NonlinearBKNMorphism.Geometry.Correspondence.FormContinuity

/-!
# Independence of the Higgs equations from the adapted complex atlas

On an overlap, express each contracted field in the other chart by the
derivative of the transition map. Holomorphic regularity and naturality
of the bracket then transfer both equations. The two chart models may
be different complex vector spaces.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Filter NonlinearHodge.PaperGeometry
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21

namespace NonlinearBKNMorphism.Graphs.HiggsTensor

open ComplexCoordinates

variable {E G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedSpace ℂ G]
    [IsScalarTower ℝ ℂ G] [FiniteDimensional ℂ G]

private theorem smooth_of_hol {f : E → G} {x : E}
    (h : ∀ᶠ z in 𝓝 x, DifferentiableAt ℂ f z) : ContDiffAt ℂ ∞ f x := by
  let _ := FiniteDimensional.completeSpace ℂ G
  obtain ⟨U,hu,ho,hx⟩ := mem_nhds_iff.mp h
  have hd : DifferentiableOn ℂ f U := fun z hz =>
    (show DifferentiableAt ℂ f z from hu hz).differentiableWithinAt
  have ha := MultiComplexRegularity.differentiableOn_analyticOnNhd ho hd
  exact (ha.contDiffOn ho.uniqueDiffOn).contDiffAt (ho.mem_nhds hx)

section Transition

variable {D X : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [TopologicalSpace X] [ChartedSpace D X] {J : X → D →ₗ[ℝ] D}
    (c : Chart J E) (d : Chart J G) {y : E}

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ G] in
private theorem related_field (hy : y ∈ c.e.target) (hz : c.e.symm y ∈ d.e.source)
    (a : X → D) :
    Descent.Related ℂ (d.e ∘ c.e.symm) (c.field a) (d.field a) y := by
  filter_upwards [c.e.open_target.eventually_mem hy,
    (c.e.symm.continuousAt hy).eventually (d.e.open_source.eventually_mem hz)] with z h₁ h₂
  exact c.related d (f := id) mdifferentiable_id (by simp)
    (a := a) (b := a) (by simp) h₁ h₂

private theorem change_regular (hy : y ∈ c.e.target) (hz : c.e.symm y ∈ d.e.source) :
    ContDiffAt ℂ ∞ (d.e ∘ c.e.symm) y ∧
      Function.Injective (fderiv ℂ (d.e ∘ c.e.symm) y) := by
  have hd : ContDiffAt ℂ ∞ (d.e ∘ c.e.symm) y := by
    apply smooth_of_hol
    filter_upwards [c.e.open_target.eventually_mem hy,
      (c.e.symm.continuousAt hy).eventually (d.e.open_source.eventually_mem hz)] with z h₁ h₂
    exact c.holomorphic d (f := id) h₁ h₂ mdifferentiableAt_id (by simp)
  have hg : DifferentiableAt ℂ (c.e ∘ d.e.symm) ((d.e ∘ c.e.symm) y) :=
    d.holomorphic c (f := id) (d.e.map_source hz)
      (by rw [id_eq, Function.comp_apply, d.e.left_inv hz]; exact c.e.map_target hy)
      mdifferentiableAt_id (by simp)
  have he : (c.e ∘ d.e.symm) ∘ (d.e ∘ c.e.symm) =ᶠ[𝓝 y] id := by
    filter_upwards [c.e.open_target.eventually_mem hy,
      (c.e.symm.continuousAt hy).eventually (d.e.open_source.eventually_mem hz)] with z h₁ h₂
    simp only [Function.comp_apply,d.e.left_inv h₂,c.e.right_inv h₁,id_eq]
  have eq := he.fderiv_eq (𝕜 := ℂ)
  rw [fderiv_comp y hg (hd.differentiableAt (by simp)), fderiv_id] at eq
  have hl : Function.LeftInverse (fderiv ℂ (c.e ∘ d.e.symm) ((d.e ∘ c.e.symm) y))
      (fderiv ℂ (d.e ∘ c.e.symm) y) := fun a => DFunLike.congr_fun eq a
  exact ⟨hd,hl.injective⟩

end Transition

universe u v w z

variable {B V : Type u} {X : Type v} {S : Type w} {Y : Type z}
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
    [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
    [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
    [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
    [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
    {P : ComplexFiberBundleOver B V X S Y}
    {I : TotalJ P} {θ : HiggsTensor P} {T : Cover I.endomorphism G}

private theorem smooth_field (h : θ.Integrable T) (x : X) (s : S) (y : G)
    (hy : y ∈ (T.atPoint x).e.target)
    (hs : P.f ((T.atPoint x).e.symm y) ∈ (chartAt B s).source) (b : B) :
    ContDiffAt ℂ ∞ ((T.atPoint x).field (θ.contraction s b)) y := by
  let d := T.atPoint x
  have hc : ContinuousAt (P.f ∘ d.e.symm) y :=
    P.smooth.continuous.continuousAt.comp (d.e.symm.continuousAt hy)
  apply smooth_of_hol
  filter_upwards [d.e.open_target.eventually_mem hy,
    hc.eventually ((chartAt B s).open_source.eventually_mem hs)] with z hz hs'
  exact h.hol x s z hz hs' b

/-- Both nonlinear Higgs equations hold in every complex atlas for the
same endomorphism, once they hold in one covering atlas. -/
theorem Integrable.changeCover (h : θ.Integrable T) (C : Cover I.endomorphism E) :
    θ.Integrable C := by
  have aux (x : X) (s : S) (y : E) (hy : y ∈ (C.atPoint x).e.target)
      (hs : P.f ((C.atPoint x).e.symm y) ∈ (chartAt B s).source) (b b' : B) :
      ContDiffAt ℂ ∞ ((C.atPoint x).field (θ.contraction s b)) y ∧
      ContDiffAt ℂ ∞ ((C.atPoint x).field (θ.contraction s b')) y ∧
      VectorField.lieBracket ℂ ((C.atPoint x).field (θ.contraction s b))
        ((C.atPoint x).field (θ.contraction s b')) y = 0 := by
    let c := C.atPoint x
    let z := c.e.symm y
    let d := T.atPoint z
    have hz : c.e.symm y ∈ d.e.source := T.mem z
    have hr := change_regular c d hy hz
    have hy' : (d.e ∘ c.e.symm) y ∈ d.e.target := d.e.map_source hz
    have hs' : P.f (d.e.symm ((d.e ∘ c.e.symm) y)) ∈ (chartAt B s).source := by
      rw [Function.comp_apply,d.e.left_inv hz]
      exact hs
    exact Descent.induced_commuting hr.1 hr.2
      (smooth_field h z s _ hy' hs' b) (smooth_field h z s _ hy' hs' b')
      (related_field c d hy hz _) (related_field c d hy hz _)
      (h.commute z s _ hy' hs' b b')
  exact ⟨fun x s y hy hs b => (aux x s y hy hs b b).1.differentiableAt (by simp),
    fun x s y hy hs b b' => (aux x s y hy hs b b').2.2⟩

end NonlinearBKNMorphism.Graphs.HiggsTensor
