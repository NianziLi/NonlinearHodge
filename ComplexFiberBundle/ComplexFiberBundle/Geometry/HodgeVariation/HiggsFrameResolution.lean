import ComplexFiberBundle.Geometry.Energy.CurvePartition
import ComplexFiberBundle.Geometry.Energy.HiggsCocycles
import Mathlib.Analysis.Complex.CauchyIntegral

noncomputable section
open Set Filter
open scoped Topology ContDiff Classical
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open ComplexFiberBundle.Geometry.Energy.HiggsJets
namespace ComplexFiberBundle.Geometry.HodgeVariation.HiggsFrameJets

set_option maxHeartbeats 2400000

variable {G L : Type*} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
  [LieRing L] [LieAlgebra ℂ L] {n : ℕ}
  {X ι Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  {j : CurveAtlas X ι} {C : GroupFrame G L n} {P : Principal C j Y}
  {H : FixedPair P}

/-- Čech first-order data in moving holomorphic frames. If the reference
sections obey s_k = s_i g_ik, r_ik is the right logarithmic derivative
of the changing transition, written in frame i. -/
structure FrameJet (H : FixedPair P) where
  ψ : Table ι L
  r : ι → ι → ℂ → L
  hol : ∀ x i, x ∈ (j.e i).source → ∀ l : L →ₗ[ℂ] ℂ,
    DifferentiableAt ℂ (fun w => l (ψ i w)) (j.e i x)
  holOverlap : ∀ x i k, x ∈ (j.e i).source → x ∈ (j.e k).source →
    ∀ l : L →ₗ[ℂ] ℂ, DifferentiableAt ℂ (fun w => l (r i k w)) (j.e i x)
  cocycle : ∀ x i k m, x ∈ (j.e i).source → x ∈ (j.e k).source →
    x ∈ (j.e m).source →
    r i m (j.e i x) = r i k (j.e i x) + P.adjoint.g i k x (r k m (j.e k x))
  glue : ∀ x i k, x ∈ (j.e i).source → x ∈ (j.e k).source →
    j.jac i k x • P.adjoint.g i k x (ψ k (j.e k x)) =
      ψ i (j.e i x) + ⁅H.phi i (j.e i x), r i k (j.e i x)⁆

/-- A smooth choice of infinitesimal frame corrections. -/
structure Resolution (J : FrameJet H) where
  a : Table ι L
  off : Off j a
  smooth : ∀ x i, x ∈ (j.e i).source → ∀ l : L →ₗ[ℂ] ℂ,
    ContDiffAt ℝ ∞ (fun w => l (a i w)) (j.e i x)
  split : ∀ x i k, x ∈ (j.e i).source → x ∈ (j.e k).source →
    a i (j.e i x) = J.r i k (j.e i x) + P.adjoint.g i k x (a k (j.e k x))

variable (J : FrameJet H)

theorem FrameJet.smoothψ (x : X) (i : ι) (hi : x ∈ (j.e i).source)
    (l : L →ₗ[ℂ] ℂ) :
    ContDiffAt ℝ ∞ (fun w => l (J.ψ i w)) (j.e i x) := by
  have hh : AnalyticAt ℂ (fun w => l (J.ψ i w)) (j.e i x) := by
    apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
    filter_upwards [(j.e i).open_target.mem_nhds ((j.e i).map_source hi)] with z hz
    have hd := J.hol _ i ((j.e i).map_target hz) l
    rwa [(j.e i).right_inv hz] at hd
  exact hh.contDiffAt.restrict_scalars ℝ

theorem FrameJet.smoothOverlap (x : X) (i k : ι) (hi : x ∈ (j.e i).source)
    (hk : x ∈ (j.e k).source) (l : L →ₗ[ℂ] ℂ) :
    ContDiffAt ℝ ∞ (fun w => l (J.r i k w)) (j.e i x) := by
  have hh : AnalyticAt ℂ (fun w => l (J.r i k w)) (j.e i x) := by
    apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
    filter_upwards [near_coords j i x hi ((j.e k).open_source.mem_nhds hk)] with z hz
    have hd := J.holOverlap _ i k ((j.e i).map_target hz.1) hz.2 l
    rwa [(j.e i).right_inv hz.1] at hd
  exact hh.contDiffAt.restrict_scalars ℝ

def FrameJet.weighted (k : X → ι) (W : Weights j (fun y => (j.e (k y)).source)) :
    Table ι L := fun i z =>
  if z ∈ (j.e i).target then ∑ y ∈ W.indices, W.val y ((j.e i).symm z) • J.r i (k y) z
  else 0

theorem FrameJet.weighted_at (k : X → ι) (W : Weights j (fun y => (j.e (k y)).source))
    (x : X) (i : ι) (hi : x ∈ (j.e i).source) :
    J.weighted k W i (j.e i x) = ∑ y ∈ W.indices, W.val y x • J.r i (k y) (j.e i x) := by
  simp only [FrameJet.weighted,ite_eq_left ((j.e i).map_source hi),(j.e i).left_inv hi]

theorem FrameJet.weighted_smooth (k : X → ι)
    (W : Weights j (fun y => (j.e (k y)).source)) (x : X) (i : ι)
    (hi : x ∈ (j.e i).source) (l : L →ₗ[ℂ] ℂ) :
    ContDiffAt ℝ ∞ (fun w => l (J.weighted k W i w)) (j.e i x) := by
  let t (y : X) (z : ℂ) := W.val y ((j.e i).symm z) * l (J.r i (k y) z)
  have ht (y : X) : ContDiffAt ℝ ∞ (t y) (j.e i x) := by
    by_cases hm : x ∈ (j.e (k y)).source
    · exact (W.smooth y x i hi).mul (J.smoothOverlap x i _ hi hm l)
    · have hz := W.small y x hm
      apply (show ContDiffAt ℝ ∞ (fun _ : ℂ => (0 : ℂ)) (j.e i x) from
        contDiffAt_const).congr_of_eventuallyEq
      filter_upwards [near_coords j i x hi hz] with z h
      exact (congrArg (· * l (J.r i (k y) z)) h.2).trans (zero_mul _)
  apply (smooth_sum t (j.e i x) ht W.indices).congr_of_eventuallyEq
  filter_upwards [(j.e i).open_target.mem_nhds ((j.e i).map_source hi)] with z hz
  simp only [FrameJet.weighted,ite_eq_left hz,map_sum,map_smul,smul_eq_mul,t]

def FrameJet.resolve (k : X → ι) (W : Weights j (fun y => (j.e (k y)).source)) :
    Resolution J where
  a := J.weighted k W
  off i z hz := by simp only [FrameJet.weighted,ite_eq_right hz]
  smooth := J.weighted_smooth k W
  split x i m hi hm := by
    rw [J.weighted_at k W x i hi,J.weighted_at k W x m hm,map_sum]
    calc
      _ = ∑ y ∈ W.indices, W.val y x •
          (J.r i m (j.e i x) + P.adjoint.g i m x (J.r m (k y) (j.e m x))) := by
        apply Finset.sum_congr rfl
        intro y _
        by_cases hk : x ∈ (j.e (k y)).source
        · rw [J.cocycle x i m _ hi hm hk]
        · rw [(W.small y x hk).self_of_nhds,zero_smul,zero_smul]
      _ = _ := by
        simp only [smul_add,Finset.sum_add_distrib,← Finset.sum_smul,
          W.total,one_smul,map_smul]

theorem FrameJet.has_resolution [T2Space X] [CompactSpace X] :
    Nonempty (Resolution J) := by
  choose k hk using j.cover
  obtain ⟨W⟩ := weights_exist j (fun y => (j.e (k y)).source)
    (fun y => (j.e (k y)).open_source.mem_nhds (hk y))
  exact ⟨J.resolve k W⟩

end ComplexFiberBundle.Geometry.HodgeVariation.HiggsFrameJets
end
