import ComplexFiberBundle.Geometry.Energy.DirichletEnvelopeCalculus
import Mathlib.Analysis.Calculus.Deriv.MeanValue

noncomputable section
open Complex LieAlgebra Filter MeasureTheory
open scoped Manifold ContDiff Topology ComplexConjugate
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open NzLean.VariationNonabelianHodgeStructure.HarmonicAdjointSwap
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift.HiggsData
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault
open ComplexFiberBundle.Geometry.HodgeVariation.RotatedVerticalRepresentative
open ComplexFiberBundle.Geometry.HodgeVariation.FiberRotationOnHarmonicClasses
open ComplexFiberBundle.Geometry.HodgeVariation.PlanarDolbeault
open ComplexFiberBundle.Geometry.HodgeVariation.CurveStokes
open ComplexFiberBundle.Geometry.HodgeVariation.LinearizedHodge
open ComplexFiberBundle.Geometry.HodgeVariation.ChernFrameTransfer
open ComplexFiberBundle.Geometry.HodgeVariation.ChernFrameTransfer.MovingReduction

namespace ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
variable {X ι : Type*} [TopologicalSpace X] {j : CurveAtlas X ι}
  {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
  {J : AdjointFrames j L} {P : HiggsData J} {D : PrincipalJet J}

namespace Dirichlet
open BeltramiEnergy Set


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

def rep (b : baseForms j) : BeltramiRep j := b.property.choose

theorem rep_val (b : baseForms j) : (rep b).v = b.val := b.property.choose_spec.symm

theorem joint_rep (T : E →ₗ[ℝ] baseForms j) (x : E)
    (i : ι) (z : ℂ) (hz : z ∈ (j.e i).target) :
    ContDiffAt ℝ ∞ (fun p : E × ℂ => (rep (T p.1)).v i p.2) (x,z) := by
  let b := Module.finBasis ℝ E
  have hh : (fun p : E × ℂ => (rep (T p.1)).v i p.2) =
      fun p : E × ℂ => ∑ k, b.coord k p.1 • (rep (T (b k))).v i p.2 := by
    funext p
    simp only [rep_val]
    conv_lhs => rw [← b.sum_repr p.1]
    simp only [map_sum,map_smul,Submodule.coe_sum,Finset.sum_apply]
    rfl
  rw [hh]
  apply ContDiffAt.sum
  intro k _
  exact (((b.coord k).toContinuousLinearMap.contDiff.contDiffAt.comp (x,z) contDiffAt_fst).smul
    (((rep (T (b k))).smooth i z hz).comp (x,z) contDiffAt_snd))

theorem uniform_small [CompactSpace X] (T : E →ₗ[ℝ] baseForms j) :
    ∀ᶠ x in 𝓝 0, admissible (rep (T x)) 1 := by
  choose k hk using j.cover
  let f := fun p : E × X => ‖higgsFactor * (rep (T p.1)).v (k p.2) (j.e (k p.2) p.2)‖
  have he (x : E) (w : X) (i : ι) (hi : w ∈ (j.e i).source) :
      f (x,w) = ‖higgsFactor * (rep (T x)).v i (j.e i w)‖ := by
    change ‖higgsFactor * (rep (T x)).v (k w) (j.e (k w) w)‖ = _
    rw [norm_mul,norm_mul,norm_change _ _ _ w (hk w) hi]
  have hf : Continuous f := by
    rw [continuous_iff_continuousAt]
    rintro ⟨x,w⟩
    have hw : ContinuousAt (fun p : E × X => (p.1,j.e (k w) p.2)) (x,w) :=
      continuousAt_fst.prodMk_nhds (((j.e (k w)).continuousAt (hk w)).comp continuousAt_snd)
    have hp := (continuousAt_const (y := higgsFactor) |>.mul
      ((joint_rep T x (k w) _ ((j.e (k w)).map_source (hk w))).continuousAt.comp (f := fun p : E × X => (p.1,j.e (k w) p.2)) hw)).norm
    apply hp.congr
    filter_upwards [continuousAt_snd.eventually ((j.e (k w)).open_source.mem_nhds (hk w))]
      with p hu
    exact (he p.1 p.2 _ hu).symm
  have hin : ({0} : Set E) ×ˢ (univ : Set X) ⊆ {p | f p < 1/16} := by
    rintro ⟨x,w⟩ ⟨hx,_⟩
    change x = 0 at hx
    subst x
    change f (0,w) < (1/16:ℝ)
    simp only [f,rep_val,map_zero,Submodule.coe_zero,Pi.zero_apply,mul_zero,norm_zero]
    positivity
  obtain ⟨U,V,hu,_,h₀,hv,hw⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_univ (isOpen_lt hf continuous_const) hin
  filter_upwards [hu.mem_nhds (h₀ (mem_singleton 0))] with x hx
  intro i z hz
  have he' := he x ((j.e i).symm z) i ((j.e i).map_target hz)
  rw [(j.e i).right_inv hz] at he'
  rw [ofReal_one,one_mul,← he']
  exact le_of_lt (hw ⟨hx,hv (mem_univ _)⟩)

theorem joint_density (P : HiggsData J) (a : Hol J)
    (T : E →ₗ[ℝ] baseForms j) (t : ℝ) (i : ι) (z : ℂ) (hz : z ∈ (j.e i).target) :
    ContDiffAt ℝ ∞ (fun p : E × ℂ => density P a (rep (T p.1)) t i p.2) (0,z) := by
  let b := fun p : E × ℂ => (t:ℂ)*higgsFactor*(rep (T p.1)).v i p.2
  have hs (v : ℂ) : ContDiffAt ℝ ∞ (fun p => structureAt (b p) v) (0,z) := by
    have hb : ContDiffAt ℝ ∞ b (0,z) := contDiffAt_const.mul (joint_rep T 0 i z hz)
    exact (structure_smooth (b (0,z)) v (by simp [b,rep_val])).comp
      (f := fun p => (b p,v)) (0,z) (hb.prodMk contDiffAt_const)
  have hf (f : E × ℂ → ℂ) (h : ContDiffAt ℝ ∞ f (0,z)) (l : L →ₗ[ℂ] ℂ) :
      ContDiffAt ℝ ∞ (fun p : E × ℂ => l (realForm P a i p.2 (f p))) (0,z) := by
    simp only [realForm,splitCoeff,map_add,map_smul,smul_eq_mul]
    exact (h.mul ((a.property.2.1 i z hz l).comp (f := Prod.snd) _ contDiffAt_snd)).add
      ((Complex.conjCLE.contDiff.contDiffAt.comp _ h).mul
        (((barStar P a).property.2.1 i z hz l).comp (f := Prod.snd) _ contDiffAt_snd))
  have hw (v u : ℂ) : ContDiffAt ℝ ∞
      (fun p : E × ℂ => kill (realForm P a i p.2 v)
        (realForm P a i p.2 (structureAt (b p) u))) (0,z) := by
    rw [show (fun p : E × ℂ => kill (realForm P a i p.2 v)
        (realForm P a i p.2 (structureAt (b p) u))) = _
      from funext fun _ => killing_expansion _ _]
    apply ContDiffAt.sum
    intro n _
    exact (hf (fun _ => v) contDiffAt_const ((Module.finBasis ℂ L).coord n)).mul
      (hf _ (hs u) (LieModule.traceForm ℂ L L ((Module.finBasis ℂ L) n)))
  exact (Complex.reCLM.contDiff.contDiffAt).comp (0,z)
    ((contDiffAt_const (c := (-2:ℂ))).mul ((hw 1 I).sub (hw I 1)))

theorem joint_error (P : HiggsData J) (T : E →ₗ[ℝ] baseForms j)
    (i : ι) (z : ℂ) (hz : z ∈ (j.e i).target) :
    ContDiffAt ℝ ∞ (fun p : E × ℂ => errorDensity P (rep (T p.1)) i p.2) (0,z) := by
  have hn : ContDiff ℝ ∞ normSq := by
    have e : (fun v => normSq v) = fun v => 1 - det v := by
      funext v
      simp [det]
    rw [show ⇑normSq = _ from e]
    exact contDiff_const.sub det_smooth
  exact (contDiffAt_const.mul (hn.contDiffAt.comp _
    (contDiffAt_const.mul (joint_rep T 0 i z hz)))).mul (joint_density P _ T 0 i z hz)

end Dirichlet

end ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation
end
