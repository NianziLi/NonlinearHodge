import ComplexFiberBundle.Geometry.HodgeVariation.FlatMixed

noncomputable section
open Set Filter
open scoped Topology ComplexConjugate ContDiff
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift.HiggsData
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential

namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked.FramedAtlas

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

open Complex LieAlgebra
open ComplexFiberBundle.Geometry.HodgeVariation.LinearizedHodge
open private derivative_bracket from ComplexFiberBundle.Geometry.HodgeVariation.SemiharmonicBaseChange
open private barPair vectorBarExists from ComplexFiberBundle.Geometry.HodgeVariation.OppositeBaseHarmonicAverage

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
    {X ι : Type*} [TopologicalSpace X] {j : CurveAtlas X ι} {J : AdjointFrames j L}

private theorem adjoint_dz (P : HiggsData J) (i : ι) (z : ℂ) (hz : z ∈ (j.e i).target)
    (B : L) (hm : ∀ y, ChernAt P i (fun _ => y) z ⁅B,y⁆) :
    DzAt (adjointPart P i) z (-⁅B,adjointPart P i z⁆) := by
  have hq : DbarAt (higgsPart P i) z 0 := by
    intro l
    rw [map_zero]
    apply ScalarBar.ofHol
    simp only [higgsPart,map_smul,smul_eq_mul]
    exact (P.H.hol i z hz l).const_mul _
  intro l
  obtain ⟨u,rfl⟩ := P.reduction.pair.surjective l
  have hp (w : ℂ) (hw : w ∈ (j.e i).target) (x : L) :
      P.reduction.pair (P.dag i w x) (higgsPart P i w) =
      conj (P.reduction.pair x (adjointPart P i w)) := by
    have hh := fiberMetric_symm P i w hw x (higgsPart P i w)
    unfold fiberMetric at hh
    rw [P.reduction.symmetric (P.dag i w (higgsPart P i w)) x] at hh
    exact hh
  have hb := barPair P (hm u) hq
  have he : (fun w => conj (P.reduction.pair u (adjointPart P i w))) =ᶠ[𝓝 z]
      (fun w => P.reduction.pair (P.dag i w u) (higgsPart P i w)) := by
    filter_upwards [(j.e i).open_target.mem_nhds hz] with w hw
    exact (hp w hw u).symm
  have hrel : P.reduction.pair ⁅B,u⁆ (adjointPart P i z) =
      P.reduction.pair u (-⁅B,adjointPart P i z⁆) := by
    rw [map_neg,eq_neg_iff_add_eq_zero]
    exact P.reduction.adInvariant _ _ _
  rw [map_zero,add_zero,hp z hz,hrel] at hb
  obtain ⟨T,hT,hI⟩ := hb
  exact ⟨T,hT.congr_of_eventuallyEq he,hI⟩

omit [LieAlgebra ℂ L] [FiniteDimensional ℂ L] in
private theorem curvature_algebra (B q t u D : L)
    (he : ⁅D,u⁆ + ⁅B+q,-⁅t,u⁆⁆ = ⁅-⁅B,t⁆,u⁆ + ⁅t,-⁅B+q,u⁆⁆) :
    ⁅D,u⁆ = ⁅⁅q,t⁆,u⁆ := by
  rw [lie_neg,lie_neg,neg_lie,← sub_eq_add_neg,← sub_eq_add_neg] at he
  apply sub_eq_iff_eq_add.mp at he
  calc
    ⁅D,u⁆ = -⁅⁅B,t⁆,u⁆ + ⁅⁅B+q,t⁆,u⁆ := by
      rw [he,lie_lie (B+q) t u]
      abel
    _ = ⁅⁅q,t⁆,u⁆ := by rw [add_lie,add_lie]; abel

theorem flat_section_curvature (P : HiggsData J) (i : ι) (z : ℂ)
    (hz : z ∈ (j.e i).target) {B f : ℂ → L} {D : L} (hd : DbarAt B z D)
    (hm : ∀ y, ChernAt P i (fun _ => y) z ⁅B z,y⁆)
    (hs : ∀ᶠ w in 𝓝 z, PlaneParts f w (-⁅B w + higgsPart P i w,f w⁆)
      (-⁅adjointPart P i w,f w⁆)) :
    ⁅D,f z⁆ = ⁅⁅higgsPart P i z,adjointPart P i z⁆,f z⁆ := by
  have hq : DbarAt (higgsPart P i) z 0 := by
    intro l
    rw [map_zero]
    apply ScalarBar.ofHol
    simp only [higgsPart,map_smul,smul_eq_mul]
    exact (P.H.hol i z hz l).const_mul _
  have hh := derivative_bracket (hd.add hq) hs.self_of_nhds.bar
  rw [add_zero] at hh
  have hg := dz_bracket (adjoint_dz P i z hz (B z) hm) hs.self_of_nhds.dz
  have hneg {u : ℂ → L} {a : L} (hu : DzAt u z a) : DzAt (fun w => -u w) z (-a) := by
    intro l
    simpa only [map_neg,neg_mul,one_mul] using (hu l).scale (-1)
  have hn := hh.scale (-1)
  simp only [neg_one_smul] at hn
  exact curvature_algebra _ _ _ _ _ (neg_injective (mixed_parts hs hn (hneg hg)))

theorem curvature_of_parallel_sections [LieModule.IsFaithful ℂ L L]
    (P : HiggsData J) (i : ι) (z : ℂ) (hz : z ∈ (j.e i).target)
    {B : ℂ → L} (hb : ∀ l : L →ₗ[ℂ] ℂ, ContDiffAt ℝ ∞ (fun w => l (B w)) z)
    (hm : ∀ y, ChernAt P i (fun _ => y) z ⁅B z,y⁆)
    (hs : ∀ u, ∃ f : ℂ → L, f z = u ∧ ∀ᶠ w in 𝓝 z,
      PlaneParts f w (-⁅B w + higgsPart P i w,f w⁆) (-⁅adjointPart P i w,f w⁆)) :
    DbarAt B z ⁅higgsPart P i z,adjointPart P i z⁆ := by
  obtain ⟨D,hD⟩ := vectorBarExists hb
  have he : D - ⁅higgsPart P i z,adjointPart P i z⁆ = 0 := by
    apply (LieModule.isFaithful_iff' ℂ L L).mp inferInstance
    intro u
    obtain ⟨f,rfl,hf⟩ := hs u
    rw [sub_lie,flat_section_curvature P i z hz hD hm hf,sub_self]
  exact sub_eq_zero.mp he ▸ hD

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked.FramedAtlas
end