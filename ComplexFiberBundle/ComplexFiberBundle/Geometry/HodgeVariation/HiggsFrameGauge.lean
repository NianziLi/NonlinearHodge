import ComplexFiberBundle.Geometry.HodgeVariation.HiggsFrameCycle
import ComplexFiberBundle.Geometry.Energy.QuadraticInvariantFirstJet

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

open ComplexFiberBundle.Geometry.Energy.HiggsJets.QuadraticInvariant

/-- Change the moving frames by an infinitesimal holomorphic right
translation reducing to the identity on the special fiber. -/
structure Reframing (J K : FrameJet H) where
  b : Table ι L
  off : Off j b
  hol : ∀ x i, x ∈ (j.e i).source → ∀ l : L →ₗ[ℂ] ℂ,
    DifferentiableAt ℂ (fun w => l (b i w)) (j.e i x)
  field : ∀ x i, x ∈ (j.e i).source →
    K.ψ i (j.e i x) = J.ψ i (j.e i x) + ⁅H.phi i (j.e i x), b i (j.e i x)⁆
  change : ∀ x i k, x ∈ (j.e i).source → x ∈ (j.e k).source →
    b i (j.e i x) + K.r i k (j.e i x) =
      J.r i k (j.e i x) + P.adjoint.g i k x (b k (j.e k x))

namespace Reframing

variable {J K : FrameJet H} (T : Reframing J K) (A : Resolution J) (B : Resolution K)

def identity (J : FrameJet H) : Reframing J J where
  b := 0
  off _ _ _ := rfl
  hol _ _ _ _ := by
    simp only [Pi.zero_apply,map_zero]
    exact differentiableAt_const _
  field _ _ _ := by simp
  change _ _ _ _ _ := by simp

theorem smooth (x : X) (i : ι) (hi : x ∈ (j.e i).source)
    (l : L →ₗ[ℂ] ℂ) :
    ContDiffAt ℝ ∞ (fun w => l (T.b i w)) (j.e i x) := by
  have hh : AnalyticAt ℂ (fun w => l (T.b i w)) (j.e i x) := by
    apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
    filter_upwards [(j.e i).open_target.mem_nhds ((j.e i).map_source hi)] with z hz
    have hd := T.hol _ i ((j.e i).map_target hz) l
    rwa [(j.e i).right_inv hz] at hd
  exact hh.contDiffAt.restrict_scalars ℝ

def gauge : ZeroForm P := by
  refine ⟨T.b + B.a - A.a,⟨?_,?_⟩⟩
  · intro i z hz
    simp only [Pi.sub_apply,Pi.add_apply,T.off _ _ hz,B.off _ _ hz,A.off _ _ hz,
      add_zero,sub_zero]
  · intro x
    constructor
    · intro i hi l
      simp only [Pi.sub_apply,Pi.add_apply,map_sub,map_add]
      exact ((T.smooth x i hi l).add (B.smooth x i hi l)).sub (A.smooth x i hi l)
    · intro i k hi hk
      simp only [Pi.sub_apply,Pi.add_apply,weightZero,one_smul,map_sub,map_add]
      rw [A.split x i k hi hk,B.split x i k hi hk,← add_assoc,T.change x i k hi hk]
      abel

theorem move (x : X) : Move H A.cycle.val B.cycle.val (T.gauge A B).val x := by
  intro i hi
  have hz : DbarAt (T.b i) (j.e i x) 0 := by
    intro l
    rw [map_zero]
    exact ScalarBar.ofHol (T.hol x i hi l)
  constructor
  · have h := bar_add (bar_add hz (B.derivative x i hi)) (bar_neg (A.derivative x i hi))
    rw [zero_add] at h
    change DbarAt (fun z => T.b i z + B.a i z - A.a i z) (j.e i x)
      (dZero P B.a i (j.e i x) - dZero P A.a i (j.e i x))
    simp only [sub_eq_add_neg]
    exact h
  · change B.sectionVelocity i (j.e i x) - A.sectionVelocity i (j.e i x) =
      ⁅H.phi i (j.e i x), T.b i (j.e i x) + B.a i (j.e i x) - A.a i (j.e i x)⁆
    rw [B.velocity_at x i hi,A.velocity_at x i hi,T.field x i hi,lie_sub,lie_add]
    abel

include T in
theorem homologous : Homologous A.cycle B.cycle :=
  ⟨T.gauge A B,T.move A B⟩

include T in
theorem tangent_eq : tangentOf A.cycle = tangentOf B.cycle :=
  tangent_hom (T.homologous A B)

end Reframing

variable [T2Space X] [CompactSpace X]

def FrameJet.tangent (J : FrameJet H) : Vertical H :=
  tangentOf (Classical.choice J.has_resolution).cycle

theorem FrameJet.tangent_eq (J : FrameJet H) (A : Resolution J) :
    J.tangent = tangentOf A.cycle :=
  (Reframing.identity J).tangent_eq (Classical.choice J.has_resolution) A

theorem Reframing.independent {J K : FrameJet H} (T : Reframing J K) :
    J.tangent = K.tangent :=
  T.tangent_eq (Classical.choice J.has_resolution) (Classical.choice K.has_resolution)

end ComplexFiberBundle.Geometry.HodgeVariation.HiggsFrameJets
end
