import ComplexFiberBundle.Geometry.HodgeVariation.IsomonodromyClass
import ComplexFiberBundle.Geometry.HodgeVariation.HiggsScalarHomeomorphism

noncomputable section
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


/-- At every source point, in the product of any chosen marking, the
Gauss-Manin projection comes from an exact germ of a section. Its
flat class is fixed in all markings through the point. -/
def Isomonodromy (H : D ≃ Part L A U) (plots : Plots D) (p : D → S) : Prop :=
  ∀ (s : S) (N : MarkedNeighborhood A s) (x : D) (_ : p x ∈ N.domain),
    let r := p x
    ∃ (C : GeometricChart plots) (a : C.D.Pts) (B : QuotientChart L (curveCoordinates A))
      (b : B.D.Pts) (k : ProductGerm H (flatProduct N L).product C a B b r)
      (R : Coord C.D.dim → Coord C.D.dim),
      C.c a = x ∧ k.Retracts R ∧
      (∀ v, k.E (fderiv ℝ R a.val v) = ((k.E v).1,0)) ∧
      (∀ μ : Coord (A.baseDimension r),
        ∃! v, (k.E v).1 = μ ∧ (k.E v).2 = 0 ∧ fderiv ℝ R a.val v = v) ∧
      ∀ (t : S) (M : MarkedNeighborhood A t) (hx : (H x).val.val.1 ∈ M.domain),
        ∀ᶠ z in 𝓝 a.val, ∃ (u v : C.D.Pts)
          (hv : (H (C.c v)).val.val.1 ∈ M.domain),
          u.val = z ∧ v.val = R z ∧ p (C.c v) = p (C.c u) ∧
          markedClass M (H (C.c v)).val hv = markedClass M (H x).val hx

theorem has_isomonodromy [T2Space G] [ConnectedSpace G]
    (H : D ≃ Part L A U) (plots : Plots D) (p : D → S)
    (genus : ∀ r, ∃ g : ℕ, 2 ≤ g ∧ HasGenus (CurveFiber f r) g)
    (ho : ∀ x, (H x).val.val.1 = p x) (hs : SmoothInCharts H plots)
    (hd : Universal.ProductDerivative H plots p) : Isomonodromy H plots p := by
  intro s N x hx r
  obtain ⟨C,a,B,b,h,ha,hb,hv,Z,E,hz,dz,ez,hr⟩ := hd s (flatProduct N L).product x hx
  subst x
  let k : ProductGerm H (flatProduct N L).product C a B b r :=
    ⟨h,hb.symm,hv,Z,E,hz,dz,ez,hr⟩
  obtain ⟨R,hR⟩ := k.retracts hs
  refine ⟨C,a,B,b,k,R,rfl,hR,k.retract_derivative hR,k.horizontal hR,?_⟩
  intro t M hm
  filter_upwards [k.retracts_fixed M hR hs genus hm] with z hz
  obtain ⟨u,v,hv,hu,hr,hp,he⟩ := hz
  exact ⟨u,v,hv,hu,hr,(ho _).symm.trans (hp.trans (ho _)),he⟩

end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison
end


noncomputable section
open Set Filter
open scoped Topology ContDiff
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential

namespace ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.Universal

set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2700000

open SurfaceMarking MarkedAtlas RadialMark DiskParametrix.Projective
open OrbitDefect OrbitDefect.BundleTypes
universe u v w l

variable {X : Type u} {S : Type v} {G : Type} [TopologicalSpace X] [TopologicalSpace S]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {d : ℕ} {e : OpenPartialHomeomorph G (Coord d)} {f : X → S}
    [T2Space G] [ConnectedSpace G]
    {A : SmoothProjectiveCurves f}
    {genus : ∀ r, ∃ g : ℕ, 2 ≤ g ∧ HasGenus (CurveFiber f r) g}
    {L : ComplexLieChart e}

open SmoothModel Isom
namespace Relative


variable (A : SmoothProjectiveCurves f)
    (genus : ∀ r, ∃ g : ℕ, 2 ≤ g ∧ HasGenus (CurveFiber f r) g)
    (L : ComplexLieChart e)


/-- The true signed relative homeomorphism, equipped with the
isomonodromy germs on the original Dolbeault quotient and the formula
for the pulled-back Gauss-Manin connection. -/
theorem normalized_gauss_manin (ss : SemisimpleGroup G) :
    let R := chosen A genus L
    let c := coordinates A genus L
    let legal := compatible A genus L
    ∀ (H : ∀ s, Center ss R s ≃ FiberSpace L (curveCoordinates A) s)
      {Y : ∀ s, bundleLabels A genus L s ss → Type l}
      (χ : ∀ s (δ : bundleLabels A genus L s ss) b,
        Marked.GoodFiber (ℂ × Coord (LieCharts.ofComplex e L).dim) (rep δ).A (c s b)
          (hodgeGroup L) 1 ≃ Y s δ)
      (K : Subgroup G) (σ : Cartan L K),
    FixedHodge ss R H K σ →
    FixedInjective ss R K σ →
    CharacterValues ss R c χ σ.adjoint K →
    Background ss R c χ K σ →
    ∃ m : Identified ss R,
      let _ := naturalTopology ss R m
      ∃ F : Total ss R ≃ₜ DifferentialModuli.SmoothPart L (curveCoordinates A),
        (∀ x, (F x).val.1 = x.1) ∧ ScalarReadout ss R σ (neg_ne_zero.mpr factor_nonzero) F ∧
        ∀ s,
          let J := (scalePatch ss R (neg_ne_zero.mpr factor_nonzero) s).trans
            ((legal s).originalMap ss (χ s) (H s))
          let _ := familyTopology ((R s).actualPlots ss)
          Topology.IsOpenEmbedding (put ss R m s) ∧
          (∀ z, F (put ss R m s z) = (J z).val) ∧
          Isomonodromy J ((R s).actualPlots ss) ((R s).projection ss) := by
  intro R c legal H Y χ K σ hh hi hv bg
  obtain ⟨m,F,_,ho,hs,_,_⟩ := normalized_marked_comparisons A genus L ss H χ K σ hh hi hv bg
  let _ := naturalTopology ss R m
  have ha := neg_ne_zero.mpr factor_nonzero
  refine ⟨m,(scaleHomeomorph ss R ha m).trans F,(hs ha).1,(hs ha).2.1,?_⟩
  intro s J _
  refine ⟨ho s,(hs ha).2.2 s,?_⟩
  have hsm := smooth_in_original ss R c legal H χ K σ hh hv bg s
  have hx := smooth_precompose A L _ _ (scaled_patch_iff ss R ha s) _ hsm
  apply has_isomonodromy J ((R s).actualPlots ss) ((R s).projection ss) genus
    (fun z => onOriginal_base ss R c (changesOf R c legal) H χ s (scalePatch ss R ha s z)) hx
  exact hasProductDerivative J ((R s).actualPlots ss) ((R s).projection ss) genus ss
    (fun z => onOriginal_base ss R c (changesOf R c legal) H χ s (scalePatch ss R ha s z))
    hx (bg s).2.2.2.2

end Relative
end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.Universal
end
