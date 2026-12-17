import ComplexFiberBundle.Geometry.WeilCriterion.WeilConnectionForms
import ComplexFiberBundle.Analysis.ComplexAnalysis.MultiComplexJacobian

/-! # Differentiation in holomorphic curve coordinates

The base changes appearing in affine connection forms are the derivatives
of chart transitions. Derivatives in these coordinates are holomorphic
and obey the chain rule and the product rule for linear maps.
-/

noncomputable section

open Filter TopologicalSpace Topology
open scoped Manifold

namespace NonlinearHodge.PaperGeometry.Weil.Remak

local notation "IC" => 𝓘(ℂ, ℂ)
variable {S ι : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
  {O : ι → Opens S} {J : ι → ι → S → ℂ →L[ℂ] ℂ}

/-- Holomorphic curve coordinates realizing the base component changes. -/
structure CurveFrames (O : ι → Opens S) (J : ι → ι → S → ℂ →L[ℂ] ℂ) where
  chart : ι → OpenPartialHomeomorph S ℂ
  source (i : ι) : (chart i).source = O i
  hol (i : ι) : MDifferentiableOn IC IC (chart i) (O i)
  invHol (i : ι) : MDifferentiableOn IC IC (chart i).symm (chart i).target
  change (i j : ι) (s : S) : s ∈ O i → s ∈ O j →
    J i j s = fderiv ℂ (chart j ∘ (chart i).symm) (chart i s)

variable {V W Z : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [NormedAddCommGroup Z] [NormedSpace ℂ Z]

namespace CurveFrames
variable (e : CurveFrames O J) {s : S} {i j : ι}

/-- The derivative in the chosen base frame. -/
def D (i : ι) (f : S → V) (s : S) : ℂ →L[ℂ] V :=
  fderiv ℂ (f ∘ (e.chart i).symm) (e.chart i s)

theorem mem (hi : s ∈ O i) : s ∈ (e.chart i).source := by
  rw [e.source]
  exact hi

theorem in_chart {f : S → V} (hi : s ∈ O i) (hf : MDifferentiableAt IC 𝓘(ℂ,V) f s) :
    DifferentiableAt ℂ (f ∘ (e.chart i).symm) (e.chart i s) := by
  have ht := (e.chart i).map_source (e.mem hi)
  have hinv := (e.invHol i).mdifferentiableAt ((e.chart i).open_target.mem_nhds ht)
  have h : MDifferentiableAt IC 𝓘(ℂ,V) f ((e.chart i).symm (e.chart i s)) := by
    rwa [(e.chart i).left_inv (e.mem hi)]
  exact mdifferentiableAt_iff_differentiableAt.mp (h.comp _ hinv)

theorem D_eq_mfderiv {f : S → V} (hi : s ∈ O i) (hf : MDifferentiableAt IC 𝓘(ℂ,V) f s)
    (v : ℂ) : e.D i f s v =
      mfderiv IC 𝓘(ℂ,V) f s (mfderiv IC IC (e.chart i).symm (e.chart i s) v) := by
  have ht := (e.chart i).map_source (e.mem hi)
  have hinv := (e.invHol i).mdifferentiableAt ((e.chart i).open_target.mem_nhds ht)
  have h : MDifferentiableAt IC 𝓘(ℂ,V) f ((e.chart i).symm (e.chart i s)) := by
    rwa [(e.chart i).left_inv (e.mem hi)]
  have hd := mvfderiv_comp _ h hinv
  rw [mvfderiv_eq_fderiv, (e.chart i).left_inv (e.mem hi)] at hd
  exact DFunLike.congr_fun hd v

theorem hol_D [FiniteDimensional ℂ V] {f : S → V} (hi : s ∈ O i)
    (hf : MDifferentiableOn IC 𝓘(ℂ,V) f (O i)) :
    MDifferentiableAt IC 𝓘(ℂ,ℂ →L[ℂ] V) (e.D i f) s := by
  letI : NormedSpace ℝ V := NormedSpace.restrictScalars ℝ ℂ V
  letI : CompleteSpace V := FiniteDimensional.complete ℂ V
  have near : ∀ᶠ z in 𝓝 (e.chart i s), DifferentiableAt ℂ (f ∘ (e.chart i).symm) z := by
    filter_upwards [(e.chart i).open_target.mem_nhds ((e.chart i).map_source (e.mem hi))] with z hz
    have hz' : (e.chart i).symm z ∈ O i := by
      change (e.chart i).symm z ∈ (O i : Set S)
      rw [← e.source]
      exact (e.chart i).map_target hz
    have h := e.in_chart hz' (hf.mdifferentiableAt ((O i).isOpen.mem_nhds hz'))
    rwa [(e.chart i).right_inv hz] at h
  exact (MultiComplexRegularity.differentiableAt_jacobian near).mdifferentiableAt.comp _
    ((e.hol i).mdifferentiableAt ((O i).isOpen.mem_nhds hi))

theorem D_change {f : S → V} (hi : s ∈ O i) (hj : s ∈ O j)
    (hf : MDifferentiableAt IC 𝓘(ℂ,V) f s) (v : ℂ) :
    e.D j f s (J i j s v) = e.D i f s v := by
  have ht := (e.chart i).map_source (e.mem hi)
  have hcont := (e.chart i).continuousOn_symm.continuousAt ((e.chart i).open_target.mem_nhds ht)
  have heq : (f ∘ (e.chart j).symm) ∘ (e.chart j ∘ (e.chart i).symm) =ᶠ[𝓝 (e.chart i s)]
      f ∘ (e.chart i).symm := by
    have hx : (e.chart i).symm (e.chart i s) ∈ (e.chart j).source := by
      rw [(e.chart i).left_inv (e.mem hi)]
      exact e.mem hj
    filter_upwards [hcont ((e.chart j).open_source.mem_nhds hx)] with y hy
    exact congrArg f ((e.chart j).left_inv hy)
  have h := e.in_chart hj hf
  have h' : DifferentiableAt ℂ (f ∘ (e.chart j).symm)
      ((e.chart j ∘ (e.chart i).symm) (e.chart i s)) := by
    rwa [Function.comp_apply, (e.chart i).left_inv (e.mem hi)]
  have hcomp := e.in_chart hi ((e.hol j).mdifferentiableAt ((O j).isOpen.mem_nhds hj))
  have hd := heq.fderiv_eq (𝕜 := ℂ)
  rw [fderiv_comp _ h' hcomp, Function.comp_apply, (e.chart i).left_inv (e.mem hi)] at hd
  rw [e.change i j s hi hj]
  exact DFunLike.congr_fun hd v

theorem D_comp {f : S → W →L[ℂ] Z} {g : S → V →L[ℂ] W} (hi : s ∈ O i)
    (hf : MDifferentiableAt IC 𝓘(ℂ,W →L[ℂ] Z) f s)
    (hg : MDifferentiableAt IC 𝓘(ℂ,V →L[ℂ] W) g s) (v : ℂ) (w : V) :
    e.D i (fun y => (f y).comp (g y)) s v w =
      f s (e.D i g s v w) + e.D i f s v (g s w) := by
  have hd := fderiv_clm_comp (e.in_chart hi hf) (e.in_chart hi hg)
  rw [Function.comp_apply, Function.comp_apply, (e.chart i).left_inv (e.mem hi)] at hd
  exact DFunLike.congr_fun (DFunLike.congr_fun hd v) w

end CurveFrames

end NonlinearHodge.PaperGeometry.Weil.Remak
