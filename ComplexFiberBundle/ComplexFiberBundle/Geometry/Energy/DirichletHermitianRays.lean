import ComplexFiberBundle.Geometry.Energy.DirichletFourDirections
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

def central (P : HiggsData J) : Hol J := ⟨_,q_form P⟩

def realForm (P : HiggsData J) (a : Hol J) (i : ι) (z v : ℂ) :=
  splitCoeff (a.val i z) (P.dag i z (a.val i z)) v

theorem realForm_herm (P : HiggsData J) (a : Hol J) (i : ι) (z v : ℂ) :
    P.dag i z (realForm P a i z v) = realForm P a i z v := by
  simp only [realForm,splitCoeff,map_add,map_smulₛₗ,conj_conj,dag_square,add_comm]

def sq (P : HiggsData J) (a : Hol J) (i : ι) (z v : ℂ) :=
  dot (realForm P a i z v) (realForm P a i z v)

theorem sq_pos (C : HitchinConnection P D) {a : Hol J} {i : ι} {z : ℂ} (hz : z ∈ (j.e i).target)
    (v : ℂ) : 0 ≤ sq P a i z v := dot_pos C hz (realForm_herm P a i z v)

/-- The Jacobi equation of the Hermitian part of the flat connection
under an exponential change of compact reduction. The central speed
is the covariant derivative of the Hermitian infinitesimal gauge. -/
structure Ray (P : HiggsData J) where
  s : Sec J
  herm : ∀ i z, P.dag i z (s.val i z) = s.val i z
  q : ℝ → Hol J
  u : ℝ → Hol J
  start : q 0 = central P
  speed : ∀ i z, z ∈ (j.e i).target → ChernAt P i (s.val i) z ((u 0).val i z)
  first : ∀ i z, z ∈ (j.e i).target → ∀ v r,
    RateAt (fun t => realForm P (q t) i z v) (realForm P (u r) i z v) r
  second : ∀ i z, z ∈ (j.e i).target → ∀ v r,
    RateAt (fun t => realForm P (u t) i z v) ⁅⁅realForm P (q r) i z v,s.val i z⁆,s.val i z⁆ r

def trivialRay (P : HiggsData J) : Ray P where
  s := 0
  herm := by simp
  q _ := central P
  u _ := 0
  start := rfl
  speed := by
    intro i z _
    simp only [ChernAt,Submodule.coe_zero,Pi.zero_apply,map_zero]
    intro l
    simp only [map_zero]
    exact ⟨0,hasFDerivAt_const _ _,by simp⟩
  first := by
    intro i z _ v r l
    simp [realForm,splitCoeff]
    exact hasDerivAt_const _ _
  second := by
    intro i z _ v r l
    simp [realForm,splitCoeff]
    exact hasDerivAt_const _ _

def density (P : HiggsData J) (a : Hol J) (m : BeltramiRep j) (t : ℝ) (i : ι) (z : ℂ) :=
  wedgeDensity (realForm P a i z)
    (fun v => realForm P a i z (structureAt ((t:ℂ)*higgsFactor*m.v i z) v))

theorem speed_trace (C : HitchinConnection P D) (R : Ray P) {i : ι} {z : ℂ}
    (hz : z ∈ (j.e i).target) :
    four 0 (fun v => 2 * dot (realForm P (central P) i z v)
      (realForm P (R.u 0) i z v)) = 16 * (traceSection P R.s).divergence i z := by
  let q := higgsPart P i z
  let u := (R.u 0).val i z
  let d := P.dag i z
  have hb := R.speed i z hz
  unfold ChernAt at hb
  simp only [R.herm] at hb
  rw [trace_divergence C R.s i z hz _ hb,four_zero]
  change 2 * dot (splitCoeff q (d q) 1) (splitCoeff u (d u) 1) +
    2 * dot (splitCoeff q (d q) I) (splitCoeff u (d u) I) +
    (2 * dot (splitCoeff q (d q) (1+I)) (splitCoeff u (d u) (1+I)) +
     2 * dot (splitCoeff q (d q) (1-I)) (splitCoeff u (d u) (1-I)))/2 =
    16 * (kill q (d u)).re
  have he : kill (d q) u = conj (kill q (d u)) := by
    simpa only [d,dag_square] using real_killing C i z hz q (P.dag i z u)
  have hf : dot (splitCoeff q (d q) 1) (splitCoeff u (d u) 1) +
      dot (splitCoeff q (d q) I) (splitCoeff u (d u) I) = 4 * (kill q (d u)).re := by
    simp only [dot,splitCoeff,kill,map_one,one_smul,map_add,map_smul,conj_I,
      LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,
      show LieModule.traceForm ℂ L L (d q) u = _ from he,
      add_re,mul_re,add_im,mul_im,neg_re,neg_im,I_re,I_im,conj_re,conj_im]
    ring
  rw [dot_cross _ _ _ _ (1+I),dot_cross _ _ _ _ (1-I)]
  simp only [add_re,add_im,sub_re,sub_im,I_re,I_im,one_re,one_im]
  linarith

def admissible (m : BeltramiRep j) (t : ℝ) :=
  ∀ i z, z ∈ (j.e i).target → ‖(t:ℂ)*higgsFactor*m.v i z‖ ≤ 1/16

theorem pointwise (C : HitchinConnection P D) (R : Ray P)
    {m : BeltramiRep j} {t : ℝ} (h : admissible m t) {i : ι} {z : ℂ}
    (hz : z ∈ (j.e i).target) :
    density P (central P) m t i z + 16 * (traceSection P R.s).divergence i z -
      128 * normSq ((t:ℂ)*higgsFactor*m.v i z) * density P (central P) m 0 i z ≤
      density P (R.q 1) m t i z := by
  have hb : ‖(t:ℂ)*higgsFactor*m.v i z‖ < 1 := by linarith [h i z hz]
  have h₀ : ‖((0:ℝ):ℂ)*higgsFactor*m.v i z‖ < 1 := by simp
  unfold density realForm
  rw [← four_wedge _ _ hb,← four_wedge _ _ hb,← four_wedge _ _ h₀,← speed_trace C R hz,
    ofReal_zero,zero_mul,zero_mul]
  refine four_compare (h i z hz) (sq_pos C (a := central P) hz) ?_
  intro v c hc
  have he := endpoint C hz (R.herm i z)
    (fun r => realForm_herm P (R.q r) i z v) (fun r => realForm_herm P (R.u r) i z v)
    (R.first i z hz v) (R.second i z hz v) hc
  rw [R.start] at he
  exact he

end Dirichlet

end ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation
end
