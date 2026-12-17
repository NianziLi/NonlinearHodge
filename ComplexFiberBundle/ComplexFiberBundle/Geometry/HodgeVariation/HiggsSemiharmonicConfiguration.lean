import ComplexFiberBundle.Geometry.HodgeVariation.HiggsConfigurationVariation
import ComplexFiberBundle.Geometry.HodgeVariation.HiggsVerticalRepresentative
import ComplexFiberBundle.Geometry.HodgeVariation.HiggsCentralFrames

noncomputable section
open Set Filter
open scoped Topology ContDiff
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked

variable {P E S G ι κ η Z F : Type*}
  [TopologicalSpace P] [TopologicalSpace S] [Group G] [TopologicalSpace G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Z] [NormedSpace ℂ Z]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  {A : Atlas P E S G ι} {c : κ → OpenPartialHomeomorph S ℂ}
  {H : Charts G Z η} {e : η} {u v : FixedTensor ι E Z}
  {σ τ : ℂ → P} {z : ℂ} {a b : Z} {d : OpenPartialHomeomorph S ℂ}

variable {κ₀ : Type*} {D : Charts S (Fin 2 → ℝ) κ₀}
set_option maxHeartbeats 2400000

open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open ComplexFiberBundle.Geometry.Energy.HiggsJets.QuadraticIntegral
open Metric
open scoped Classical

variable {j : CurveAtlas S κ} {k : κ} {i : ι}

variable [IsTopologicalGroup G] [FiniteDimensional ℂ Z]
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {r : Y → Subtype (stablePair A j.e H e F)}
    {w : Y → Fiber F A j.e H e} {t : Y}

variable [T2Space S] [CompactSpace S] [ConnectedSpace S]

open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.HodgeVariation.HiggsHamiltonianDescent
open ComplexFiberBundle.Geometry.Energy.HiggsJets.QuadraticInvariant

variable {δ : Type*} {l : CurveAtlas S δ} {ρ : δ → κ} {n : ℕ}

/-- The Higgs slot of a tangent to the fixed smooth configuration. The
last term allows the change caused by an infinitesimal gauge, using the
same normalization as the semiharmonic deformation complex. -/
def RepresentsSpeed (H : Charts G Z η) (e : η) (s : Y → FixedTensor ι E Z)
    (t h : Y) (U : FramedAtlas A l H (s t)) (ψ : δ → ℂ → Z) : Prop :=
  ∀ i z, z ∈ (l.e i).target → ∃ b : ι, U.σ i z ∈ (A.c b).source ∧
    ∃ u : Z, ψ i z = fieldSpeed A s t h (U.σ i) b z +
      higgsFactor • tangentBracket H e (U.φ i z) u

omit [IsTopologicalGroup G] [FiniteDimensional ℂ Z] [T2Space S] [CompactSpace S]
    [ConnectedSpace S] in
theorem represents_of_exact (hc : ComplexSemisimple H e) (U : FramedAtlas A l H (r t).val) {h : Y} {ψ : δ → ℂ → Z}
    (he : ∀ i z, z ∈ (l.e i).target → ∀ b, U.σ i z ∈ (A.c b).source →
      ψ i z = fieldSpeed A (fun y => (r y).val) t h (U.σ i) b z) :
    RepresentsSpeed H e (fun y => (r y).val) t h U ψ := by
  intro i z hz
  obtain ⟨b,hb⟩ := A.cover (U.σ i z)
  refine ⟨b,hb,0,?_⟩
  rw [he i z hz b hb]
  have hzero : tangentBracket H e (U.φ i z) 0 = 0 := by
    let _ := hc.chartRing
    exact lie_zero (U.φ i z)
  rw [hzero,smul_zero,add_zero]

omit [T2Space S] [CompactSpace S] [ConnectedSpace S] [IsTopologicalGroup G]
    [FiniteDimensional ℂ Z] in
theorem speed_mixed (hc : ComplexSemisimple H e) (R : Refines j l ρ)
    (U : FramedAtlas A l H (r t).val) {h : Y} {q : quadratic j} {ψ : δ → ℂ → Z}
    (hq : FieldMixed j hc r t h q)
    (he : RepresentsSpeed H e (fun y => (r y).val) t h U ψ)
    (i : δ) (z : ℂ) (hz : z ∈ (l.e i).target) :
    hc.chartKilling (ψ i z) (U.table i z) = q.val (ρ i) z := by
  obtain ⟨b,hb,u,hu⟩ := he i z hz
  have hh := hq (ρ i) z (U.σ i) (U.φ i z) ((U.frame i z hz).original R) b hb
  rw [U.table_eq hz,hh,hu,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply]
  have hzero : hc.chartKilling (tangentBracket H e (U.φ i z) u) (U.φ i z) = 0 := by
    let _ := hc.chartRing
    let _ := hc.chartAlgebra
    exact killing_bracket (U.φ i z) u
  rw [hzero,smul_zero,add_zero]
  exact chartKilling_swap hc _ _

theorem semiharmonic_configuration (pr : Principal A D H) (hc : ComplexSemisimple H e)
    (hr : ∀ y, Quot.mk _ (r y) = (w y).val)
    (hd : fieldDiff A (fun y => (r y).val) t)
    (R : Refines j l ρ) (U : FramedAtlas A l H (r t).val)
    (B : Module.Basis (Fin n) ℂ Z) (h : Y) :
    letI := hc.chartRing
    letI := hc.chartAlgebra
    let H₀ := U.asPair pr hc (r t).property.1 B
    let J := (U.asPrincipal pr hc B).adjoint
    ∀ (K : CompactReduction J) (m : BeltramiRep l)
      (β : forms J star) (ψ : forms J id) (hm : ∀ i z, m.v i z = 0)
      (hs : Semiharmonic ⟨asField H₀,K⟩ m β ψ),
      RepresentsSpeed H e (fun y => (r y).val) t h U ψ.val →
      ∀ ξ : RealTangent j,
        omegaB H₀ (thetaClass H₀ (R.tangent ξ)) (verticalRepresentative H₀ K m β ψ hm hs) =
          fderiv ℝ (fun y => fiberHamiltonian pr hc ξ (w y)) t h := by
  let _ := hc.chartRing
  let _ := hc.chartAlgebra
  intro H₀ J K m β ψ hm hs he ξ
  obtain ⟨q,⟨hq,hφ⟩,_⟩ := (configuration_hamiltonian (j := j) (r := r) (w := w)
    pr hc hr hd).2 h
  obtain ⟨hω,hq'⟩ := vertical_pairing H₀ K m β ψ hm hs (R.tangent ξ)
  rw [hω,hφ ξ]
  apply congrArg ((1/2 : ℂ) * ·)
  apply R.integral
  intro i z hz
  exact (hq' i z).trans (speed_mixed (j := j) hc R U hq he i z hz)

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked
end
