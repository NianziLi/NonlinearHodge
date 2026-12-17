import ComplexFiberBundle.Geometry.HodgeVariation.SemiharmonicBaseChange

noncomputable section
open Set Complex LieAlgebra Filter
open scoped ContDiff ComplexConjugate Topology
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open NzLean.VariationNonabelianHodgeStructure.HarmonicAdjointSwap
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift.HiggsData
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault

namespace ComplexFiberBundle.Geometry.HodgeVariation.LinearizedHodge
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {X ι : Type*} [TopologicalSpace X] {j : CurveAtlas X ι}
  {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
  {J : AdjointFrames j L} {P : HiggsData J}

private theorem smooth_of_hol {u : ℂ → ℂ} {z : ℂ}
    (h : ∀ᶠ y in 𝓝 z, DifferentiableAt ℂ u y) : ContDiffAt ℝ ∞ u z := by
  have hd : DifferentiableOn ℂ u {y | DifferentiableAt ℂ u y} :=
    fun _ hy => DifferentiableAt.differentiableWithinAt hy
  exact ((hd.analyticAt h).contDiffAt (n := ∞)).restrict_scalars ℝ

open scoped Classical in
private def test_table (J : AdjointFrames j L) (i : ι) (w : L) (φ : ℂ → ℂ)
    (k : ι) (z : ℂ) : L :=
  if z ∈ (j.e k).target ∧ (j.e k).symm z ∈ (j.e i).source then
    φ (j.e i ((j.e k).symm z)) • J.g k i ((j.e k).symm z) w else 0

variable [T2Space X]

omit [FiniteDimensional ℂ L] in
/-- Extend a scalar test times a constant frame vector to a global section.
Outside the projected support the section vanishes on a neighbourhood. -/
theorem test_section (J : AdjointFrames j L) (i : ι) (w : L) (φ : ℂ → ℂ)
    (hφ : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ) (ht : tsupport φ ⊆ (j.e i).target) :
    ∃ t : Sec J, (∀ z ∈ (j.e i).target, t.val i z = φ z • w) ∧
      ∀ k z, z ∈ (j.e k).target →
        (j.e k).symm z ∉ (j.e i).symm '' tsupport φ →
          ∀ᶠ y in 𝓝 z, t.val k y = 0 := by
  classical
  let b := test_table J i w φ
  have hv (k : ι) (z : ℂ) (hz : z ∈ (j.e k).target)
      (hn : (j.e k).symm z ∉ (j.e i).symm '' tsupport φ) :
      ∀ᶠ y in 𝓝 z, b k y = 0 := by
    have hc := (hs.image_of_continuousOn ((j.e i).continuousOn_symm.mono ht)).isClosed
    filter_upwards [((j.e k).symm.continuousAt hz).eventually
      (hc.isOpen_compl.eventually_mem hn)] with y hy
    unfold b test_table
    split
    · rename_i h
      have hu : j.e i ((j.e k).symm y) ∉ tsupport φ :=
        fun h' => hy ⟨_,h',(j.e i).left_inv h.2⟩
      rw [image_eq_zero_of_notMem_tsupport hu,zero_smul]
    · rfl
  have hm : b ∈ forms J (fun _ => 1) := by
    refine ⟨?_,?_,?_⟩
    · intro k z hz
      simp [b,test_table,hz]
    · intro k z hz ℓ
      by_cases hi : (j.e k).symm z ∈ (j.e i).source
      · have he : ∀ᶠ y in 𝓝 z, y ∈ (j.e k).target ∧ (j.e k).symm y ∈ (j.e i).source :=
          ((j.e k).open_target.eventually_mem hz).and (((j.e k).symm.continuousAt hz).eventually
            ((j.e i).open_source.eventually_mem hi))
        have h₁ : ContDiffAt ℝ ∞ (fun y => j.e i ((j.e k).symm y)) z := by
          apply smooth_of_hol
          filter_upwards [he] with y hy
          have h := j.compatible k i ((j.e k).symm y) ((j.e k).map_target hy.1) hy.2
          rwa [(j.e k).right_inv hy.1] at h
        have h₂ : ContDiffAt ℝ ∞ (fun y => ℓ (J.g k i ((j.e k).symm y) w)) z := by
          apply smooth_of_hol
          filter_upwards [he] with y hy
          have h := J.hol k i ((j.e k).symm y) ((j.e k).map_target hy.1) hy.2 w ℓ
          rwa [(j.e k).right_inv hy.1] at h
        apply ((hφ.contDiffAt.comp z h₁).mul h₂).congr_of_eventuallyEq
        filter_upwards [he] with y hy
        simp [b,test_table,hy.1,hy.2]
      · have hn : (j.e k).symm z ∉ (j.e i).symm '' tsupport φ := by
          rintro ⟨y,hy,he⟩
          exact hi (he ▸ (j.e i).map_target (ht hy))
        apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
        filter_upwards [hv k z hz hn] with y hy
        rw [hy,map_zero]
    · intro k m x hk hm
      have he (l : ι) (hl : x ∈ (j.e l).source) :
          b l (j.e l x) = if x ∈ (j.e i).source then φ (j.e i x) • J.g l i x w else 0 := by
        simp [b,test_table,(j.e l).map_source hl,(j.e l).left_inv hl]
      rw [he k hk,he m hm,one_smul]
      split
      · rename_i hx
        rw [map_smul,J.cocycle k m i x hk hm hx]
      · rw [map_zero]
  refine ⟨⟨b,hm⟩,?_,hv⟩
  intro z hz
  change b i z = _
  simp only [b,test_table,ite_eq_left (And.intro hz ((j.e i).map_target hz)),
    (j.e i).right_inv hz, J.unitLaw i _ ((j.e i).map_target hz)]

end ComplexFiberBundle.Geometry.HodgeVariation.LinearizedHodge
