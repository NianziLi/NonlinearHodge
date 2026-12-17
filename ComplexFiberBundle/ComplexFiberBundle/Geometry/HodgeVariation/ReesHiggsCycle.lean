import ComplexFiberBundle.Geometry.HodgeVariation.ReesTypeDerivative
import ComplexFiberBundle.Geometry.HodgeVariation.PairedLiftExactCorrection

noncomputable section
open Complex Filter
open scoped Topology ComplexConjugate

namespace ComplexFiberBundle.Geometry.HodgeVariation.SectionResidue

set_option maxHeartbeats 2400000

open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open ComplexFiberBundle.Geometry.HodgeVariation.HiggsHamiltonianDescent
open ComplexFiberBundle.Geometry.HodgeVariation.LinearizedHodge
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift.HiggsData
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault
open ComplexFiberBundle.Geometry.HodgeVariation.RotatedVerticalRepresentative

variable {X ι : Type*} [TopologicalSpace X] {j : CurveAtlas X ι}
  {L : Type*} [LieRing L] [LieAlgebra ℂ L]
  {J : AdjointFrames j L} {Φ : HiggsField J}

/-- In a marked frame u is j(t) evaluated on 1, η is the Higgs
coefficient in the section convention, a,b are the two connection
coefficients and κ is the coefficient at positive λ-degree.
No choice of topology on the Lie algebra is needed. -/
structure TypeData (Φ : HiggsField J) (m : BeltramiRep j) where
  u : ι → ℂ → ℝ → ℂ
  a : ι → ℂ → L
  b : ι → ℂ → L
  η : ι → ℂ → L
  κ : ι → ℂ → L
  central : ∀ i z, z ∈ (j.e i).target → u i z 0 = I
  velocity : ∀ i z, z ∈ (j.e i).target → HasDerivAt (u i z) (m.v i z) 0
  signed : ∀ i z, z ∈ (j.e i).target → Φ.a i z = (-(2:ℂ) * I) • η i z

variable {m : BeltramiRep j} (t : TypeData Φ m)

/-- A weak limit of the type derivatives in every frame. -/
def IsLimit (t : TypeData Φ m) (p : cycles Φ) : Prop :=
  ∀ i z, z ∈ (j.e i).target → ∀ l : L →ₗ[ℂ] ℂ,
    Tendsto (rees (t.u i z) (l (t.a i z)) (l (t.b i z)) (l (t.η i z)) (l (t.κ i z)))
      (𝓝[>] 0) (𝓝 (l (p.val.1 i z),l (p.val.2 i z)))

theorem theta_limit : IsLimit t (thetaCycle Φ m) := by
  intro i z hz l
  have he : l ((thetaCycle Φ m).val.1 i z) = -(l (t.η i z) * m.v i z) := by
    change l (higgsFactor • (m.v i z • Φ.a i z)) = _
    rw [t.signed i z hz,map_smul,map_smul,map_smul]
    simp only [higgsFactor,smul_eq_mul]
    field_simp
  have hf : l ((thetaCycle Φ m).val.2 i z) = 0 := map_zero l
  rw [he,hf]
  exact rees_limit (t.velocity i z hz) _ _ _ _

private theorem detects {x y : L} (h : ∀ l : L →ₗ[ℂ] ℂ, l x = l y) : x = y := by
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff ℂ (x - y)).mp
  intro l
  rw [map_sub,h l,sub_self]

theorem limit_unique {p : cycles Φ} (hp : IsLimit t p) : p = thetaCycle Φ m := by
  have he (i z) (hz : z ∈ (j.e i).target) (l : L →ₗ[ℂ] ℂ) :=
    tendsto_nhds_unique (hp i z hz l) (theta_limit t i z hz l)
  apply Subtype.ext
  apply Prod.ext
  · funext i z
    by_cases hz : z ∈ (j.e i).target
    · exact detects fun l => congrArg Prod.fst (he i z hz l)
    · exact (p.property.1.1 i z hz).trans ((thetaCycle Φ m).property.1.1 i z hz).symm
  · funext i z
    by_cases hz : z ∈ (j.e i).target
    · exact detects fun l => congrArg Prod.snd (he i z hz l)
    · exact (p.property.2.1.1 i z hz).trans ((thetaCycle Φ m).property.2.1.1 i z hz).symm

theorem limit_exists_unique : ∃! p, IsLimit t p :=
  ⟨_,theta_limit t,fun _ h => limit_unique t h⟩

/-- The weak type limit is an actual cocycle. Its class is independent
of all auxiliary connection coefficients and representatives of the
given Beltrami class. -/
theorem residue_class (P : HiggsData J) (t : TypeData P.H m)
    {p : cycles P.H} (hp : IsLimit t p) {ξ : RealTangent j} (hξ : classOf m = ξ) :
    (gauges P.H).mkQ p = thetaAt P ξ := by
  rw [limit_unique t hp,← hξ]
  rfl

end ComplexFiberBundle.Geometry.HodgeVariation.SectionResidue
end