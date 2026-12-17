import ComplexFiberBundle.Geometry.HodgeVariation.CharacterEnergyMetric
import ComplexFiberBundle.Geometry.HodgeVariation.ProductFiberDerivative
import ComplexFiberBundle.Geometry.HodgeVariation.MarkedPotential


noncomputable section
open Complex LieAlgebra
open scoped Manifold ContDiff Topology ComplexConjugate
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open NzLean.VariationNonabelianHodgeStructure.HarmonicAdjointSwap
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift.HiggsData
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault
open ComplexFiberBundle.Geometry.HodgeVariation.RotatedVerticalRepresentative
open ComplexFiberBundle.Geometry.HodgeVariation.FiberRotationOnHarmonicClasses
open ComplexFiberBundle.Geometry.HodgeVariation.LinearizedHodge
open ComplexFiberBundle.Geometry.Energy.VerticalHarmonic

open ComplexFiberBundle.Geometry.HodgeVariation
open ComplexFiberBundle.Geometry.HodgeVariation.JointComparison

open NonlinearHodge.PaperGeometry
open NonlinearHodge.PaperGeometry.SemisimpleEnergy
open ComplexFiberBundle.Geometry.HodgeVariation.SectionResidue
open ComplexFiberBundle.Geometry.HodgeVariation.SignedFiber

open ComplexFiberBundle.Geometry.HodgeVariation.HiggsHamiltonianDescent
open ComplexFiberBundle.Geometry.HodgeVariation.RelativeJoint
open Set Filter
open scoped Topology ContDiff
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
namespace ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison

set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2400000

variable {X S G : Type*} [TopologicalSpace X] [TopologicalSpace S]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {d : ℕ} {e : OpenPartialHomeomorph G (Coord d)}
    {f : X → S} {A : SmoothProjectiveCurves f}
    {L : ComplexLieChart e}
    {D : Type*} {plots : Plots D} {U : Set S} {s : S}
open RelativeJoint.Coordinates
open ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation
open ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation.Connection.Product
open ComplexFiberBundle.Geometry.Energy.HiggsJets

variable {t : S} {B B' : QuotientChart L (curveCoordinates A)}
    {b : B.D.Pts} {b' : B'.D.Pts}
    {E : SmoothPart L (curveCoordinates A) → ℝ}

namespace ProductGerm

def EnergyReadout (E : SmoothPart L (curveCoordinates A) → ℝ) (g : FiberCoordinates B s b)
    (J : FiberSpace L (curveCoordinates A) s ≃ FiberSpace L (curveCoordinates A) t)
    (p : Coord g.n → ℝ) : Prop := ∀ᶠ z in 𝓝 0, E (J (g.point z)).val = p z

theorem EnergyReadout.germ {g : FiberCoordinates B s b}
    {J : FiberSpace L (curveCoordinates A) s ≃ FiberSpace L (curveCoordinates A) t}
    {p : Coord g.n → ℝ} (he : EnergyReadout E g J p)
    {F : Coord B.D.dim → Coord B'.D.dim} (ht : OverTransition J B B' b b' F) :
    p =ᶠ[𝓝 0] energyIn E B' ∘ F ∘ g.ψ := by
  have h : Tendsto g.ψ (𝓝 0) (𝓝 b.val) := g.center ▸ g.h.continuousAt.tendsto
  filter_upwards [he,g.image,h.eventually ht.2.2] with z hz hi hv
  obtain ⟨v,ev,eq⟩ := hv hi.choose hi.choose_spec.1.symm hi.choose_spec.2
  rw [Function.comp_apply,Function.comp_apply,← ev,energyIn_apply,← eq,← hz]
  simp only [FiberCoordinates.point,dite_eq_left hi]


private theorem polarize_levi {W V : Type*}
    [AddCommGroup V] [Module ℝ V] [NormedAddCommGroup W] [NormedSpace ℂ W]
    {e : W → ℝ} {x : W} (he : ContDiffAt ℝ 2 e x)
    (g : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (symm : ∀ v w, g v w = g w v)
    (L : V → W) (add : ∀ u v, L (u + v) = L u + L v)
    (diag : ∀ w, leviMetric e x (L w) (L w) = g w w)
    (u v : V) : leviMetric e x (L u) (L v) = g u v := by
  have aux := diag (u+v)
  have hx := diag u
  have hy := diag v
  rw [leviMetric_apply he,add] at aux
  rw [leviMetric_apply he] at hx hy
  simp only [smul_add,map_add,add_apply,LinearMap.add_apply] at aux
  have sym := he.isSymmSndFDerivAt (by norm_num)
  rw [sym.eq (L v) (L u),sym.eq (I • L v) (I • L u),symm v u] at aux
  rw [leviMetric_apply he]
  linarith only [hx,hy,aux]

variable {N : MarkedNeighborhood A s} {H : D ≃ Part L A U}
    {C : GeometricChart plots} {a : C.D.Pts} {r : S}
    {k : ProductGerm H (flatProduct N L).product C a B b r}

variable {X₀ ι : Type*} [TopologicalSpace X₀] {j : CurveAtlas X₀ ι}
    {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] [FiniteDimensional ℂ 𝔤]
    {G₀ Y₀ : Type*} [TopologicalSpace G₀] [Group G₀] [IsTopologicalGroup G₀]
    [TopologicalSpace Y₀] {n : ℕ} {g₀ : GroupFrame G₀ 𝔤 n} {Q : Principal g₀ j Y₀}
    {P : HiggsData Q.adjoint} {D₀ : PrincipalJet Q.adjoint}
    {M₀ : HitchinConnection P D₀}
    [T2Space X₀] [CompactSpace X₀]

namespace JointReading
variable (τ : JointReading k M₀)
    (c : FiberCoordinates B s b)
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    {y : Y} {θ : Y ≃ₗ[ℂ] SemiharmonicTangent M₀}
    {χ : Y → Coord c.n} {F₀ : Coord C.D.dim → Y}
    {ν : characterTangent (oppositeData P) ≃ₗ[ℂ] Coord c.n}
    {p : Coord c.n → ℝ}
    {J : FiberSpace L (curveCoordinates A) s ≃ FiberSpace L (curveCoordinates A) t}
    {F : Coord B.D.dim → Coord B'.D.dim}
    
theorem marked_signed_velocity
    (h₀ : χ y = 0) (hs : τ.Slice F₀ θ y χ c.ψ)
    (hν : SliceRates M₀ θ χ y ν) (v : V P) :
    (τ.coordinate v).val = fderiv ℂ c.ψ 0
      (ν (closedClass (signedRate P v) (signedRate_flat (Q := Q) (P := P) v))) := by
  obtain ⟨w,hw,hw'⟩ := signed_rate_velocity M₀ v
  rw [τ.coordinate_apply hs,h₀,← hw,slice_rates_derivative M₀ θ χ y ν hs.dh hν]
  refine congrArg (fderiv ℂ c.ψ 0) (congrArg ν (Subtype.ext ?_))
  exact congrArg (exactForms (oppositeData P)).mkQ hw'.symm

/-- Read the metric after transporting the marked fiber to the actual
one. The analytic germ F is needed on the central fiber only. -/
theorem character_metric
    (hE : SmoothEnergy E) (h₀ : χ y = 0) (hs : τ.Slice F₀ θ y χ c.ψ)
    (hν : SliceRates M₀ θ χ y ν)
    (hfixed : FixedHitchinPotential (Q := Q) P ν p)
    (he : EnergyReadout E c J p) (ht : OverTransition J B B' b b' F)
    (u v : V P) :
    characterMetric E B' b'.val (fderiv ℂ F b.val (τ.coordinate u).val)
      (fderiv ℂ F b.val (τ.coordinate v).val) = g P u v := by
  let A := fderiv ℂ F b.val
  let L := fun v : V P => A (τ.coordinate v).val
  have add (u v : V P) : L (u+v) = L u + L v := by
    simp only [L,map_add,Submodule.coe_add]
  have hψ : AnalyticAt ℂ F (c.ψ 0) := by rw [c.center]; exact ht.2.1
  have hu : AnalyticAt ℂ (F ∘ c.ψ) 0 := hψ.comp c.h
  have hu₀ : (F ∘ c.ψ) 0 = b'.val := by rw [Function.comp_apply,c.center,ht.1]
  have hd : ContDiffAt ℝ 2 (energyIn E B') b'.val := (hE B' b').of_le (by simp)
  have hdu : ContDiffAt ℝ 2 (energyIn E B') ((F ∘ c.ψ) 0) := by rw [hu₀]; exact hd
  have hp : ContDiffAt ℝ 2 p 0 :=
    (hdu.comp 0 ((hu.contDiffAt (n := 2)).restrict_scalars ℝ)).congr_of_eventuallyEq (he.germ ht)
  have diag (w : V P) : leviMetric (energyIn E B') b'.val (L w) (L w) = g P w w := by
    let z := ν (closedClass (signedRate P w) (signedRate_flat (Q := Q) (P := P) w))
    have hv : fderiv ℂ (F ∘ c.ψ) 0 z = L w := by
      rw [fderiv_comp 0 hψ.differentiableAt c.h.differentiableAt,
        ContinuousLinearMap.comp_apply,c.center]
      exact congrArg A (τ.marked_signed_velocity c h₀ hs hν w).symm
    have h := leviMetric_change hu hdu (he.germ ht) z z
    have hw : fderiv ℝ (fderiv ℝ p) 0 z z + fderiv ℝ (fderiv ℝ p) 0 (I • z) (I • z) =
        2 * g P w w := hfixed w
    rw [hu₀,hv,leviMetric_apply hp,hw] at h
    exact h.symm.trans (by ring)
  exact polarize_levi hd (g P) (g_symm P M₀) L add diag u v

end JointReading
end ProductGerm

/-- Transfer regularity of the joint energy on a local comparison to
the given de Rham quotient chart. -/
theorem smooth_energy_at {H : D ≃ Part L A U}
    (hs : SmoothInCharts H plots) (C : GeometricChart plots) (a : C.D.Pts)
    {G₀ : Coord C.D.dim → ℝ} (hg : ContDiffAt ℝ ∞ G₀ a.val)
    (he : ∀ᶠ z in 𝓝 a, G₀ z.val = E (H (C.c z)).val)
    (hb : chartPoint B b = (H (C.c a)).val) :
    ContDiffAt ℝ ∞ (energyIn E B) b.val := by
  obtain ⟨_,g,_,hc,_,hd,_,_,hr⟩ := hs C a B b hb
  have ht : Tendsto g (𝓝 b.val) (𝓝 a.val) := hc ▸ hd.continuousAt.tendsto
  have hp : ContDiffAt ℝ ∞ G₀ (g b.val) := by rw [hc]; exact hg
  apply (hp.comp _ hd).congr_of_eventuallyEq
  have hm := C.openD.isOpenEmbedding_subtypeVal.isOpenMap.image_mem_nhds he
  filter_upwards [hr,ht.eventually hm] with z hz h
  obtain ⟨v,u,hv,hu,hp⟩ := hz
  obtain ⟨u',hu',ee⟩ := h
  have eq : u' = u := Subtype.ext (ee.trans hu.symm)
  subst u'
  rw [← hv,energyIn_apply,← hp,← hu',Function.comp_apply,hu,hv]


end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison
end
