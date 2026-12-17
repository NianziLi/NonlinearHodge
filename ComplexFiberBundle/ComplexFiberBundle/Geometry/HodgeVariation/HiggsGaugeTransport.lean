import ComplexFiberBundle.Geometry.HodgeVariation.PrincipalHiggsComparison
import ComplexFiberBundle.Geometry.HodgeVariation.HiggsHamiltonianDescent

/-! Push holomorphic frames along an actual principal gauge isomorphism.
The adjoint complex in the transported frames has unchanged coefficient
tables, even if the two coordinates at the group identity use different bases. -/
noncomputable section
open Set Filter
open scoped Topology ContDiff
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open ComplexFiberBundle.Geometry.Energy.HiggsJets (FixedPair GroupFrame)
open ComplexFiberBundle.Geometry.Energy.HiggsJets.QuadraticInvariant
open ComplexFiberBundle.Geometry.Energy.HiggsJets.QuadraticIntegral
open ComplexFiberBundle.Geometry.HodgeVariation.HiggsHamiltonianDescent
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts

namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked

variable {P S G κ Z : Type*} [TopologicalSpace P] [TopologicalSpace S]
    [Group G] [TopologicalSpace G] {j : CurveAtlas S κ}

section Deformations
variable [LieRing Z] [LieAlgebra ℂ Z] [IsTopologicalGroup G]
    {n m : ℕ} {C : GroupFrame G Z n} {C' : GroupFrame G Z m}
    {P₀ : ComplexFiberBundle.Geometry.Energy.HiggsJets.Principal C j P}
    {P₁ : ComplexFiberBundle.Geometry.Energy.HiggsJets.Principal C' j P}
    (H₀ : FixedPair P₀) (H₁ : FixedPair P₁)

private theorem sameForms {J J' : AdjointFrames j Z}
    (hg : ∀ i k x, x ∈ (j.e i).source → x ∈ (j.e k).source →
      ∀ a, J.g i k x a = J'.g i k x a) (r : ℂ → ℂ) :
    forms J r = forms J' r := by
  ext f
  constructor
  · rintro ⟨a,b,c⟩
    refine ⟨a,b,fun i k x hi hk => ?_⟩
    rw [← hg i k x hi hk]
    exact c i k x hi hk
  · rintro ⟨a,b,c⟩
    refine ⟨a,b,fun i k x hi hk => ?_⟩
    rw [hg i k x hi hk]
    exact c i k x hi hk

variable [T2Space S] [CompactSpace S]

/-- The quotient equivalence is specified on all smooth cocycles. -/
def SameVertical : Prop :=
  (∀ r, forms P₀.adjoint r = forms P₁.adjoint r) ∧
  cycles (asField H₀) = cycles (asField H₁) ∧
  (∀ (v : cycles (asField H₀)) (w : cycles (asField H₁)), v.val = w.val →
    (v ∈ gauges (asField H₀) ↔ w ∈ gauges (asField H₁))) ∧
  ∃ T : Vertical H₀ ≃ₗ[ℂ] Vertical H₁,
    (∀ (v : cycles (asField H₀)) (w : cycles (asField H₁)), v.val = w.val →
      T ((gauges (asField H₀)).mkQ v) = (gauges (asField H₁)).mkQ w) ∧
    (∀ ξ, T (thetaClass H₀ ξ) = thetaClass H₁ ξ) ∧
    (∀ u v, omegaB H₁ (T u) (T v) = omegaB H₀ u v) ∧
    ∀ ξ u, ComplexFiberBundle.Geometry.Energy.HiggsJets.QuadraticIntegral.differential ξ H₁ (T u) = ComplexFiberBundle.Geometry.Energy.HiggsJets.QuadraticIntegral.differential ξ H₀ u

theorem sameVertical_of_coefficients
    (hg : ∀ i k x, x ∈ (j.e i).source → x ∈ (j.e k).source →
      ∀ a, P₀.adjoint.g i k x a = P₁.adjoint.g i k x a)
    (hφ : H₀.phi = H₁.phi) : SameVertical H₀ H₁ := by
  have hf := sameForms hg
  have eq : (asField H₀).a = (asField H₁).a := hφ
  have hc : cycles (asField H₀) = cycles (asField H₁) := by
    apply Submodule.ext
    intro v
    change (v.1 ∈ forms P₀.adjoint star ∧ v.2 ∈ forms P₀.adjoint id ∧
      ∀ i z, z ∈ (j.e i).target →
      DbarAt (v.2 i) z (higgsFactor • ⁅(asField H₀).a i z, v.1 i z⁆)) ↔ _
    rw [hf,hf,eq]
    rfl
  have hq (v : cycles (asField H₀)) (w : cycles (asField H₁)) (hvw : v.val = w.val) :
      v ∈ gauges (asField H₀) ↔ w ∈ gauges (asField H₁) := by
    change (∃ a : κ → ℂ → Z, a ∈ forms P₀.adjoint (fun _ => 1) ∧
      (∀ i z, z ∈ (j.e i).target → DbarAt (a i) z (v.val.1 i z)) ∧
      ∀ i z, v.val.2 i z = higgsFactor • ⁅(asField H₀).a i z, a i z⁆) ↔ _
    rw [hf,eq,hvw]
    rfl
  let L : cycles (asField H₀) ≃ₗ[ℂ] cycles (asField H₁) :=
    { toFun := fun v => ⟨v.val,hc ▸ v.property⟩
      invFun := fun v => ⟨v.val,hc.symm ▸ v.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hm : (gauges (asField H₀)).map L.toLinearMap = gauges (asField H₁) := by
    apply Submodule.ext
    intro v
    constructor
    · rintro ⟨w,hw,rfl⟩
      exact (hq w (L w) rfl).mp hw
    intro hv
    exact ⟨L.symm v,(hq _ v rfl).mpr hv,rfl⟩
  let T : Vertical H₀ ≃ₗ[ℂ] Vertical H₁ := Submodule.Quotient.equiv _ _ L hm
  have mk (v : cycles (asField H₀)) (w : cycles (asField H₁)) (h : v.val = w.val) :
      T ((gauges (asField H₀)).mkQ v) = (gauges (asField H₁)).mkQ w := by
    exact congrArg (gauges (asField H₁)).mkQ (show L v = w from Subtype.ext h)
  have ht (ξ : RealTangent j) : T (thetaClass H₀ ξ) = thetaClass H₁ ξ := by
    refine Quot.inductionOn ξ ?_
    intro a
    apply mk (thetaCycle (asField H₀) a) (thetaCycle (asField H₁) a)
    simp only [thetaCycle,eq]
  have ho (u v : Vertical H₀) : omegaB H₁ (T u) (T v) = omegaB H₀ u v := by
    obtain ⟨a,rfl⟩ := (gauges (asField H₀)).mkQ_surjective u
    obtain ⟨b,rfl⟩ := (gauges (asField H₀)).mkQ_surjective v
    rw [mk a (L a) rfl,mk b (L b) rfl]
    rfl
  refine ⟨hf,hc,hq,T,mk,ht,ho,?_⟩
  intro ξ v
  rw [← (hamiltonianHiggsVectorField.{0,_,_,_,_,_} ξ H₁).1,
    ← (hamiltonianHiggsVectorField.{0,_,_,_,_,_} ξ H₀).1,← ht]
  exact ho _ _

end Deformations

variable {E ι η F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {A : Atlas P E S G ι} {H : Charts G Z η} {e : η} {u v : FixedTensor ι E Z}
    {κ₀ : Type*} {D : Charts S (Fin 2 → ℝ) κ₀}

namespace FramedAtlas
variable (U : FramedAtlas A j H u) (pr : Principal A D H)

/-- Transport a chosen atlas by the specified bundle isomorphism. -/
def pushGauge (f : P ≃ₜ P) (hp : ∀ p, A.π (f p) = A.π p)
    (he : ∀ p r, f (A.R r p) = A.R r (f p)) (hf : transportsTensor A u v f) :
    FramedAtlas A j H v where
  σ i := f ∘ U.σ i
  φ := U.φ
  frame i z hz := (U.frame i z hz).map hp hf
  hol := U.hol
  glue := by
    intro i k x hi hk
    obtain ⟨a,ha,heq⟩ := U.glue i k x hi hk
    refine ⟨a,ha,?_⟩
    filter_upwards [heq] with z hz
    exact (congrArg f hz).trans (he _ _)

theorem pushGauge_ratio (f : P ≃ₜ P) (hp : ∀ p, A.π (f p) = A.π p)
    (he : ∀ p r, f (A.R r p) = A.R r (f p)) (hf : transportsTensor A u v f)
    (i k : κ) (x : S) (hi : x ∈ (j.e i).source) (hk : x ∈ (j.e k).source) :
    let V := U.pushGauge f hp he hf
    V.ratio pr i (V.sectionAt k x) = U.ratio pr i (U.sectionAt k x) := by
  let V := U.pushGauge f hp he hf
  have hx : A.π (U.sectionAt k x) ∈ (j.e i).source := by
    rw [U.projects k x hk]
    exact hi
  have h := U.recover pr i _ hx
  rw [U.projects k x hk] at h
  apply V.ratio_eq pr hi
  exact (congrArg f h.symm).trans (he _ _)

variable [IsTopologicalGroup G] [FiniteDimensional ℂ Z] [T2Space S] [CompactSpace S]
    (hc : ComplexSemisimple H e) (hu : fixedPair A H e F u) (hv : fixedPair A H e F v)

theorem pushGauge_vertical (f : P ≃ₜ P) (hp : ∀ p, A.π (f p) = A.π p)
    (he : ∀ p r, f (A.R r p) = A.R r (f p)) (hf : transportsTensor A u v f)
    {n m : ℕ} (B : Module.Basis (Fin n) ℂ Z) (C : Module.Basis (Fin m) ℂ Z) :
    letI := hc.chartRing
    letI := hc.chartAlgebra
    SameVertical (U.asPair pr hc hu B) ((U.pushGauge f hp he hf).asPair pr hc hv C) := by
  let _ := hc.chartRing
  let _ := hc.chartAlgebra
  let V := U.pushGauge f hp he hf
  refine sameVertical_of_coefficients _ _ ?_ rfl
  intro i k x hi hk a
  change (hc.groupFrame B).Ad (U.ratio pr i (U.sectionAt k x)) a =
    (hc.groupFrame C).Ad (V.ratio pr i (V.sectionAt k x)) a
  have hr : V.ratio pr i (V.sectionAt k x) = U.ratio pr i (U.sectionAt k x) :=
    U.pushGauge_ratio pr f hp he hf i k x hi hk
  rw [hr,hc.groupFrame_adj,hc.groupFrame_adj]

/-- Every actual gauge identification transports the full vertical quotient
and its Hamiltonian identity, independently of the two choices of basis. -/
theorem gaugeTransport (hg : gaugeIso A u v) :
    letI := hc.chartRing
    letI := hc.chartAlgebra
    ∃ (f : P ≃ₜ P) (V : FramedAtlas A j H v),
      (∀ p, A.π (f p) = A.π p) ∧ (∀ p r, f (A.R r p) = A.R r (f p)) ∧
      transportsTensor A u v f ∧ transportsTensor A v u f.symm ∧
      (∀ i, V.σ i = f ∘ U.σ i) ∧ V.φ = U.φ ∧
      (∀ i k x, x ∈ (j.e i).source → x ∈ (j.e k).source →
        V.ratio pr i (V.sectionAt k x) = U.ratio pr i (U.sectionAt k x)) ∧
      ∀ (n m : ℕ) (B : Module.Basis (Fin n) ℂ Z) (C : Module.Basis (Fin m) ℂ Z),
        SameVertical (U.asPair pr hc hu B) (V.asPair pr hc hv C) := by
  obtain ⟨f,hp,he,hf,hf'⟩ := hg
  exact ⟨f,U.pushGauge f hp he hf,hp,he,hf,hf',fun _ => rfl,rfl,
    U.pushGauge_ratio pr f hp he hf,fun _ _ B C =>
      U.pushGauge_vertical pr hc hu hv f hp he hf B C⟩

end FramedAtlas

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked
end
