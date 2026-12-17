import ComplexFiberBundle.Geometry.HodgeVariation.HodgeReductionRate

noncomputable section
open Complex LieAlgebra Filter
open scoped ContDiff ComplexConjugate Topology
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

namespace ComplexFiberBundle.Geometry.HodgeVariation.LinearizedHodge
set_option maxHeartbeats 2400000
variable {X ι : Type*} [TopologicalSpace X] {j : CurveAtlas X ι}
  {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
  {J : AdjointFrames j L}

private def sectionBar (u : Sec J) (i : ι) (z : ℂ) : L :=
  let e := Module.finBasis ℂ L
  ∑ a, dbar (fun w => e.coord a (u.val i w)) z • e a

private theorem sectionBar_eval (u : Sec J) (i : ι) (z : ℂ) (hz : z ∈ (j.e i).target)
    (l : L →ₗ[ℂ] ℂ) :
    l (sectionBar u i z) = dbar (fun w => l (u.val i w)) z := by
  let e := Module.finBasis ℂ L
  let f := fun a w => e.coord a (u.val i w)
  have hf (a) : DifferentiableAt ℝ (f a) z :=
    (u.property.2.1 i z hz (e.coord a)).differentiableAt (by simp)
  have he : (fun w => l (u.val i w)) = (fun w => ∑ a, f a w * l (e a)) := by
    funext w
    have h := congrArg l (e.sum_repr (u.val i w))
    simpa only [map_sum,map_smul,smul_eq_mul,Module.Basis.coord_apply,f] using h.symm
  rw [he,(dbar_sum Finset.univ (fun a w => f a w * l (e a))
    (fun a => (hf a).mul (differentiableAt_const _))).2]
  change l (∑ a, dbar (f a) z • e a) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro a _
  have hc : DifferentiableAt ℂ (fun _ : ℂ => l (e a)) z := differentiableAt_const _
  rw [map_smul,smul_eq_mul,dbar_mul (hf a) (hc.restrictScalars ℝ),dbar_hol hc,mul_zero,add_zero]

private theorem sectionBar_glue (u : Sec J) (i k : ι) (x : X)
    (hi : x ∈ (j.e i).source) (hk : x ∈ (j.e k).source) :
    sectionBar u i (j.e i x) =
      star (j.jac i k x) • J.g i k x (sectionBar u k (j.e k x)) := by
  let e := Module.finBasis ℂ L
  let g := fun w => j.e k ((j.e i).symm w)
  let z := j.e i x
  have hz : z ∈ (j.e i).target := (j.e i).map_source hi
  have hg : DifferentiableAt ℂ g z := j.compatible i k x hi hk
  have hgz : g z = j.e k x := congrArg (j.e k) ((j.e i).left_inv hi)
  let f := fun a w => e.coord a (u.val k w)
  have hf (a) : DifferentiableAt ℝ (f a) (g z) := by
    rw [hgz]
    exact (u.property.2.1 k _ ((j.e k).map_source hk) (e.coord a)).differentiableAt (by simp)
  apply e.repr.injective
  ext b
  let l := e.coord b
  let t := fun a w => l (J.g i k ((j.e i).symm w) (e a))
  have ht (a) : DifferentiableAt ℂ (t a) z := J.hol i k x hi hk (e a) l
  have he : (fun w => l (u.val i w)) =ᶠ[𝓝 z] fun w => ∑ a, (f a ∘ g) w * t a w := by
    have hmem : ∀ᶠ w in 𝓝 z, (j.e i).symm w ∈ (j.e k).source := by
      refine ((j.e i).continuousAt_symm hz) ((j.e k).open_source.mem_nhds ?_)
      rwa [show (j.e i).symm z = x from (j.e i).left_inv hi]
    filter_upwards [(j.e i).open_target.mem_nhds hz,hmem] with w hw hw'
    have h := u.property.2.2 i k _ ((j.e i).map_target hw) hw'
    rw [(j.e i).right_inv hw,one_smul] at h
    rw [h]
    have hsum := congrArg (fun a => l (J.g i k ((j.e i).symm w) a))
      (e.sum_repr (u.val k (g w)))
    simpa only [map_sum,map_smul,smul_eq_mul,f,t,Module.Basis.coord_apply,g,Function.comp_apply] using hsum.symm
  change l (sectionBar u i z) = l _
  rw [sectionBar_eval u i z hz l,dbar_congr he]
  rw [(dbar_sum Finset.univ (fun a w => (f a ∘ g) w * t a w) (z := z)
      (fun a => ((hf a).comp z (hg.restrictScalars ℝ)).mul ((ht a).restrictScalars ℝ))).2]
  change _ = l (star (j.jac i k x) • J.g i k x
    (∑ a, dbar (f a) (j.e k x) • e a))
  simp only [map_smul,map_sum,smul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [dbar_mul ((hf a).comp z (hg.restrictScalars ℝ)) ((ht a).restrictScalars ℝ),
    dbar_comp hg (hf a),dbar_hol (ht a),mul_zero,add_zero,hgz]
  unfold t
  rw [show (j.e i).symm z = x from (j.e i).left_inv hi,mul_assoc]
  rfl

/-- The Dolbeault derivative of any smooth section glues to a smooth (0,1)-form. -/
theorem dbarSection (u : Sec J) :
    ∃ b : Bar J, ∀ i z, z ∈ (j.e i).target → DbarAt (u.val i) z (b.val i z) := by
  classical
  let b : Table ι L := fun i => (j.e i).target.indicator (sectionBar u i)
  have hb (i : ι) (z : ℂ) (hz : z ∈ (j.e i).target) (l : L →ₗ[ℂ] ℂ) :
      l (b i z) = dbar (fun w => l (u.val i w)) z := by
    rw [show b i z = sectionBar u i z from Set.indicator_of_mem hz _,sectionBar_eval u i z hz l]
  refine ⟨⟨b,?_,?_,?_⟩,?_⟩
  · exact fun i z hz => Set.indicator_of_notMem hz _
  · intro i z hz l
    have hs : ContDiffAt ℝ ∞ (fderiv ℝ (fun w => l (u.val i w))) z :=
      (u.property.2.1 i z hz l).fderiv_right (by simp)
    have hd : ContDiffAt ℝ ∞ (dbar (fun w => l (u.val i w))) z :=
      (contDiffAt_const (c := (2:ℂ)⁻¹)).mul
        ((hs.clm_apply (contDiffAt_const (c := (1:ℂ)))).add
          ((contDiffAt_const (c := I)).mul (hs.clm_apply (contDiffAt_const (c := I)))))
    apply hd.congr_of_eventuallyEq
    filter_upwards [(j.e i).open_target.mem_nhds hz] with w hw
    exact hb i w hw l
  · intro i k x hi hk
    unfold b
    rw [Set.indicator_of_mem ((j.e i).map_source hi),
      Set.indicator_of_mem ((j.e k).map_source hk)]
    exact sectionBar_glue u i k x hi hk
  · intro i z hz l
    have hd := (u.property.2.1 i z hz l).differentiableAt (by simp)
    refine ⟨_,hd.hasFDerivAt,?_⟩
    change _ = I * (_ - 2 * l (b i z))
    rw [hb i z hz l]
    simp only [dbar,smul_eq_mul]
    ring_nf
    simp [I_sq]

/-- The Chern derivative of a smooth section in a holomorphic adjoint frame. -/
theorem chernSection (P : HiggsData J) (u : Sec J) :
    ∃ ψ : Hol J, ∀ i z, z ∈ (j.e i).target → ChernAt P i (u.val i) z (ψ.val i z) := by
  obtain ⟨b,hb⟩ := dbarSection (adjSec P u)
  refine ⟨holStar P b,fun i z hz => ?_⟩
  change DbarAt ((adjSec P u).val i) z (P.dag i z (P.dag i z (b.val i z)))
  rw [dag_square]
  exact hb i z hz

end ComplexFiberBundle.Geometry.HodgeVariation.LinearizedHodge
end
